"""Wave 8 tests: matrix synthesis, LeafMatrix ROBDD roundtrip, quotient sharing, reverse lookup, and CLI."""

from __future__ import annotations

import json
import random
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import blind_tipl as ba
from blind_tipl.oracle import oracle_evaluate

REPO_ROOT = Path(__file__).resolve().parents[1]


def _blind_exe_path() -> Path:
    name = "blind.exe" if sys.platform == "win32" else "blind"
    return REPO_ROOT / "target" / "release" / name


def _mat_mul_vec(mat: list[list[int]], vec: list[int]) -> list[int]:
    return [sum(row[c] * vec[c] for c in range(len(vec))) for row in mat]


def _build_matrix_corpus() -> list[tuple[list[list[int]], bool]]:
    rng = random.Random(2026120508)
    cases: list[tuple[list[list[int]], bool]] = []

    # Adversarial 1x1..6x6: zero, identity, zero rows, permutations, Fibonacci, large >1000
    for n in range(1, 7):
        cases.append(([[0] * n for _ in range(n)], False))
        cases.append(([[1 if r == c else 0 for c in range(n)] for r in range(n)], False))
        if n >= 2:
            # Cyclic shift permutation + reversed permutation
            cases.append(
                ([[1 if c == (r + 1) % n else 0 for c in range(n)] for r in range(n)], False)
            )
            cases.append(
                ([[1 if c == (n - 1 - r) else 0 for c in range(n)] for r in range(n)], False)
            )
            # Zero-row matrix
            zr = [[1 if r == 0 else (2 if r == c else 0) for c in range(n)] for r in range(n)]
            zr[-1] = [0] * n
            cases.append((zr, False))

    cases.extend(
        [
            ([[2048]], False),
            ([[0, 1], [1, 1]], False),
            ([[1, 1_000_000], [0, 1]], False),
            ([[1025, 4099], [8193, 2049]], False),
            ([[1_000_000_007, 1], [0, 65537]], False),
            (
                [
                    [7, 13, 0, 255],
                    [7, 0, 9, 127],
                    [7, 5, 3, 63],
                    [7, 1, 1, 31],
                ],
                False,
            ),
        ]
    )

    # Shortest-word 2x2 and 3x3 targets: known 0-aux solvable + fallback cases
    shortest_solvable = [
        [[0, 0], [0, 0]],
        [[0, 1], [0, 0]],
        [[1, 1], [0, 0]],
        [[0, 1, 0], [1, 1, 1], [0, 0, 0]],
        [[0, 1, 0], [1, 0, 0], [0, 0, 0]],
        [[0, 0, 0], [1, 1, 0], [0, 0, 1]],
    ]
    for m in shortest_solvable:
        cases.append((m, True))
    for m in [[[0, 1], [1, 1]], [[2, 1], [0, 0]], [[1, 2, 0], [0, 1, 1], [0, 0, 0]]]:
        cases.append((m, True))
    for _ in range(18):
        n = rng.choice((2, 3))
        z_row = rng.randrange(n)
        mat = [
            [0] * n if r == z_row else [rng.randint(0, 3) for _ in range(n)] for r in range(n)
        ]
        cases.append((mat, True))

    # Deterministic random 1x1..6x6 matrices (including large coefficients > 1000)
    for idx in range(185):
        n = (idx % 6) + 1
        if idx % 5 == 0:
            mat = [
                [0 if rng.random() < 0.35 else rng.randint(1001, 50_000) for _ in range(n)]
                for _ in range(n)
            ]
        elif idx % 3 == 0:
            mat = [[0 if rng.random() < 0.65 else rng.randint(1, 7) for _ in range(n)] for _ in range(n)]
        else:
            mat = [[rng.randint(0, 12) for _ in range(n)] for _ in range(n)]
        if n >= 2 and idx % 7 == 0:
            mat[rng.randrange(n)] = [0] * n
        cases.append((mat, False))

    return cases


def _build_guarded_d0_pids(target_count: int) -> list[int]:
    rng = random.Random(2026120518)
    d0 = ba.Limits(max_deltas=0)
    seen: set[int] = set()
    pids: list[int] = []

    seed_trees = [
        (((1,), (0,), (2,)), ((2,), (0,), (1,)), ((3,), (), ())),
        (((0,), (1,), (2,)), ((1,), (2,), (0,)), ((2,), (0, 1), (3,))),
        (((0,), (1, 2), (3,)), ((1,), (0,), (2,)), ((2,), (1,), (0, 3))),
        (((0,), (1,), (2, 3)), ((1,), (0,), ()), ((2,), (3,), (0,)), ((3,), (), (1,))),
    ]
    for tr in seed_trees:
        pid, _ = ba.encode(tr, limits=d0)
        if pid not in seen:
            seen.add(pid)
            pids.append(pid)

    while len(pids) < target_count:
        w = rng.randint(3, 5)
        n_rows = rng.randint(2, 6)
        rows = []
        has_guard = False
        for row_idx in range(n_rows):
            src = row_idx if row_idx < w else rng.randrange(w)
            n_g = 1 if (not has_guard and row_idx == n_rows - 1) else rng.choice((0, 1, 1, 2))
            guard_pool = [v for v in range(w) if v != src]
            guards = tuple(sorted(rng.sample(guard_pool, min(n_g, len(guard_pool)))))
            if guards:
                has_guard = True
            target_pool = [v for v in range(w) if v != src and v not in guards]
            n_t = rng.choice((0, 1, 1, 2))
            targets = tuple(sorted(rng.sample(target_pool, min(n_t, len(target_pool)))))
            rows.append(((src,), guards, targets))
        pid, _ = ba.encode(tuple(rows), limits=d0)
        if pid not in seen:
            seen.add(pid)
            pids.append(pid)
    return pids


class SynthesisAndLeafTests(unittest.TestCase):
    def test_synthesize_matrix_200_plus_and_shortest(self) -> None:
        cases = _build_matrix_corpus()
        self.assertGreaterEqual(len(cases), 210)
        rng = random.Random(771133)
        d0 = ba.Limits(max_deltas=0)

        with ba.Pool() as pool:
            for idx, (mat, use_shortest) in enumerate(cases):
                n = len(mat)
                res = ba.synthesize_matrix(mat, shortest=use_shortest)
                pid = res["pid"]
                width = res["width"]
                aux = res["auxiliaries"]
                indexmap = res["indexmap"]

                self.assertEqual(width, n + aux)
                self.assertEqual(len(indexmap), n)
                self.assertEqual(len(set(indexmap)), n)
                if use_shortest and idx < 6 + len(
                    [c for c in cases[:idx] if c[1]]
                ) and res["shortest"]:
                    self.assertEqual(aux, 0)

                tree = ba.decode(pid, limits=d0)
                self.assertGreaterEqual(len(tree), 1)
                prog = pool.analyze(pid, limits=d0)
                self.assertEqual(prog.width, width)

                for rep in range(2):
                    if rep == 0 and idx % 4 == 0:
                        x = [0] * n
                    else:
                        x = [rng.randint(0, 9) for _ in range(n)]
                    state = [0] * width
                    for k, val in enumerate(x):
                        state[indexmap[k]] = val
                    out = prog.evaluate(state, steps=1)
                    expected = _mat_mul_vec(mat, x)
                    got = [out.values[indexmap[k]] for k in range(n)]
                    self.assertEqual(got, expected, f"matrix mismatch idx={idx} mat={mat} x={x}")
                    for v_idx, val in enumerate(out.values):
                        if v_idx not in indexmap:
                            self.assertEqual(val, 0, f"non-zero aux {v_idx}={val} idx={idx}")
                    if idx < 30 and rep == 0:
                        o_vals, o_steps, _, o_term = oracle_evaluate(tree, tuple(state), steps=1)
                        self.assertEqual(out.values, o_vals)
                        self.assertEqual(out.steps, o_steps)
                        self.assertEqual(out.terminated, o_term)

    def test_leaf_matrix_100_plus_guarded_d0_roundtrip_and_multistep(self) -> None:
        pids = _build_guarded_d0_pids(110)
        self.assertGreaterEqual(len(pids), 110)
        rng = random.Random(559911)
        d0 = ba.Limits(max_deltas=0)

        with ba.Pool() as pool:
            for idx, orig_pid in enumerate(pids):
                lm = ba.leaf_matrix(orig_pid, limits=d0, resynth=True)
                self.assertIn("synthesis", lm)
                leaf_text = lm["formatted"]
                syn_from_text = ba.synthesize_leaf_matrix(leaf_text)

                syn = lm["synthesis"]
                self.assertEqual(syn_from_text["hash_hex"], lm["hash_hex"])
                self.assertEqual(syn_from_text["pid"], syn["pid"])
                self.assertEqual(syn_from_text["formatted"], leaf_text)

                syn_pid = syn["pid"]
                syn_width = syn["width"]
                indexmap = syn["indexmap"]
                self.assertEqual(syn_width, lm["width"] + syn["auxiliaries"])
                self.assertGreaterEqual(len(ba.decode(syn_pid, limits=d0)), 1)

                orig_prog = pool.analyze(orig_pid, limits=d0)
                syn_prog = pool.analyze(syn_pid, limits=d0)
                w = orig_prog.width
                self.assertEqual(w, lm["width"])
                self.assertEqual(syn_prog.width, syn_width)

                x0 = tuple(0 if rng.random() < 0.35 else rng.randint(1, 4) for _ in range(w))
                syn_x0 = [0] * syn_width
                for k, val in enumerate(x0):
                    syn_x0[indexmap[k]] = val

                for steps in (1, 5, 20):
                    sv = None if (idx + steps) % 3 != 0 else ((idx + steps) % w)
                    syn_sv = None if sv is None else indexmap[sv]
                    orig_res = orig_prog.evaluate(x0, steps=steps, stop_variable=sv)
                    syn_res = syn_prog.evaluate(syn_x0, steps=steps, stop_variable=syn_sv)

                    got_prin = tuple(syn_res.values[indexmap[k]] for k in range(w))
                    self.assertEqual(
                        got_prin,
                        orig_res.values,
                        f"leaf mismatch pid={orig_pid} T={steps} sv={sv} x0={x0}",
                    )
                    for v_idx, val in enumerate(syn_res.values):
                        if v_idx not in indexmap:
                            self.assertEqual(val, 0, f"leaf aux {v_idx}={val} nonzero")
                    self.assertEqual(syn_res.steps, orig_res.steps)
                    self.assertEqual(syn_res.terminated, orig_res.terminated)
                    self.assertEqual(syn_res.first_zero, orig_res.first_zero)

    def test_robdd_quotient_sharing_and_reverse_pid_sqlite_wal(self) -> None:
        tree_small = (((1,), (0,), (2,)), ((2,), (0,), (1,)), ((3,), (), ()))
        tree_big = (
            ((1,), (0,), (2,)),
            ((1,), (0, 3), (2,)),
            ((2,), (0,), (1,)),
            ((3,), (), ()),
        )
        pid_small, _ = ba.encode(tree_small)
        pid_big, _ = ba.encode(tree_big)
        self.assertLess(pid_small, pid_big)

        lm_small = ba.leaf_matrix(pid_small)
        lm_big = ba.leaf_matrix(pid_big)
        self.assertEqual(lm_small["hash_hex"], lm_big["hash_hex"])
        lm_hash = lm_small["hash_hex"]

        mat_pid_small, _ = ba.encode((((0,), (), (1,)), ((1,), (), (0,))))
        mat_pid_big, _ = ba.encode((((0,), (), (1,)), ((0,), (), (1,)), ((1,), (), (0,))))
        self.assertLess(mat_pid_small, mat_pid_big)
        mhash = ba.synthesize_matrix([[1, 1], [0, 0]])["matrix_hash"]

        # 1. ROBDD quotient sharing in RAM: GuardFlowPlan reused across distinct ir_hash
        with ba.Pool() as pool:
            ir_big = pool.analyze(pid_big)
            ir_small = pool.analyze(pid_small)
            self.assertNotEqual(ir_big.ir_hash, ir_small.ir_hash)

            init = (5, 7, 0, 9)
            res_big = ir_big.evaluate(init, steps=25, stop_variable=0)
            st_after_big = pool.stats()
            self.assertEqual(st_after_big["guard_face_misses"], 1)

            res_small = ir_small.evaluate(init, steps=25, stop_variable=0)
            st_after_small = pool.stats()
            self.assertEqual(res_small, res_big)
            self.assertEqual(st_after_small["guard_face_misses"], 1)
            self.assertEqual(st_after_small["guard_face_hits"], st_after_big["guard_face_hits"] + 1)
            self.assertEqual(pool.lookup_leaf_matrix_pid(lm_hash), pid_small)
            self.assertIsNone(pool.lookup_matrix_pid("0" * 32))

        # 2. Reverse PID lookup across RAM + SQLite WAL v3 cold reload keeping minimum PID
        with tempfile.TemporaryDirectory() as tmp:
            db_path = Path(tmp) / "reverse_pids_v3.sqlite"
            with ba.Pool() as p1:
                p1.analyze(pid_big)
                p1.analyze(mat_pid_big)
                self.assertEqual(p1.lookup_leaf_matrix_pid(lm_hash), pid_big)
                self.assertEqual(p1.lookup_matrix_pid(mhash), mat_pid_big)
                p1.save(db_path)

            with ba.Pool() as p2:
                p2.load(db_path)
                self.assertEqual(p2.lookup_leaf_matrix_pid(lm_hash), pid_big)
                self.assertEqual(p2.lookup_matrix_pid(mhash), mat_pid_big)
                p2.analyze(pid_small)
                p2.analyze(mat_pid_small)
                self.assertEqual(p2.lookup_leaf_matrix_pid(lm_hash), pid_small)
                self.assertEqual(p2.lookup_matrix_pid(mhash), mat_pid_small)
                p2.save(db_path)

            with ba.Pool() as p_over:
                p_over.analyze(pid_big)
                p_over.analyze(mat_pid_big)
                p_over.save(db_path)

            with ba.Pool() as p3:
                p3.load(db_path)
                self.assertEqual(p3.lookup_leaf_matrix_pid(lm_hash), pid_small)
                self.assertEqual(p3.lookup_matrix_pid(mhash), mat_pid_small)

    def test_cli_synth_matrix_and_leaf_matrix_json(self) -> None:
        exe = _blind_exe_path()
        self.assertTrue(exe.is_file(), f"Missing release binary at {exe}")

        proc_m = subprocess.run(
            [str(exe), "synth-matrix", "--matrix", "[[0,1,0],[1,1,1],[0,0,0]]", "--shortest", "--json"],
            capture_output=True,
            text=True,
            check=True,
        )
        dm = json.loads(proc_m.stdout)
        self.assertEqual(dm["width"], 3)
        self.assertEqual(dm["auxiliaries"], 0)
        self.assertEqual(len(dm["ops"]), 3)
        self.assertEqual(len(dm["matrix_hash"]), 32)

        d0 = ba.Limits(max_deltas=0)
        pid_g, _ = ba.encode((((1,), (0,), (2,)), ((2,), (0,), (1,)), ((3,), (), ())), limits=d0)
        proc_l = subprocess.run(
            [str(exe), "leaf-matrix", str(pid_g), "--d0", "--resynth", "--json"],
            capture_output=True,
            text=True,
            check=True,
        )
        dl = json.loads(proc_l.stdout)
        self.assertEqual(dl["width"], 4)
        self.assertEqual(len(dl["hash_hex"]), 32)
        self.assertGreaterEqual(dl["node_count"], 1)
        self.assertIn("synthesis", dl)
        syn_pid = int(dl["synthesis"]["pid"])
        self.assertEqual(ba.synthesize_leaf_matrix(dl["formatted"])["pid"], syn_pid)

    def test_synthesize_signed_matrix_and_canonical_guard_directly(self) -> None:
        d0 = ba.Limits(max_depth=0)
        syn_sig = ba.synthesize_signed_matrix([[1, -1], [-1, 1]], canonical=True)
        self.assertTrue(syn_sig["signed"])
        self.assertTrue(syn_sig["canonical"])
        self.assertTrue(syn_sig["proved"])
        self.assertEqual(syn_sig["limits"], "l0")
        with ba.Pool() as pool:
            ap = pool.analyze(syn_sig["pid"], limits=d0)
            for a, b in ((0, 0), (5, 2), (2, 5), (7, 7)):
                self.assertEqual(ap.apply([a, b], steps=1), (max(0, a - b), max(0, b - a)))

        syn_can = ba.synthesize_matrix([[0, 1], [1, 1]], canonical=True)
        self.assertTrue(syn_can["canonical"])
        self.assertEqual(syn_can["width"], 2 + syn_can["auxiliaries"])
        with ba.Pool() as pool:
            ap = pool.analyze(syn_can["pid"], limits=ba.Limits(max_deltas=0))
            imap = syn_can["indexmap"]
            for a, b in ((0, 0), (1, 1), (2, 5)):
                state = [0] * syn_can["width"]
                state[imap[0]] = a
                state[imap[1]] = b
                out = ap.evaluate(state, steps=1)
                self.assertEqual([out.values[imap[0]], out.values[imap[1]]], [b, a + b])


if __name__ == "__main__":
    unittest.main()
