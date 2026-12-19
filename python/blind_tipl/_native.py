"""Low-level ctypes loader for the Rust `blind_ffi` shared library."""

from __future__ import annotations

import ctypes
import json
import os
import sys
from pathlib import Path


def _library_names() -> tuple[str, ...]:
    if sys.platform == "win32":
        return ("blind_ffi.dll",)
    if sys.platform == "darwin":
        return ("libblind_ffi.dylib",)
    return ("libblind_ffi.so",)


def find_library() -> Path:
    env_path = os.environ.get("BLIND_LIB")
    if env_path:
        p = Path(env_path)
        if p.is_file():
            return p

    names = _library_names()
    here = Path(__file__).resolve()
    repo_root = here.parents[2]
    bundled = here.parent / names[0]
    if bundled.is_file():
        return bundled

    release_cands = [
        repo_root / "target" / "release" / names[0],
        repo_root / "target" / "release-fast" / names[0],
    ]
    existing_rel = [c for c in release_cands if c.is_file()]
    if existing_rel:
        return max(existing_rel, key=lambda p: p.stat().st_mtime_ns)

    dbg = repo_root / "target" / "debug" / names[0]
    if dbg.is_file():
        return dbg
    raise FileNotFoundError(
        f"Cannot find {names[0]}. Build with `cargo build --release` "
        f"(or `--profile release-fast`) or set BLIND_LIB."
    )


class BlindLimitsC(ctypes.Structure):
    _fields_ = [
        ("max_depth", ctypes.c_int64),
        ("max_deltas", ctypes.c_int64),
        ("max_variables", ctypes.c_int64),
        ("max_children", ctypes.c_int64),
    ]


class BlindProgramMetaC(ctypes.Structure):
    _fields_ = [
        ("program_id", ctypes.c_uint64),
        ("ir_hash_lo", ctypes.c_uint64),
        ("ir_hash_hi", ctypes.c_uint64),
        ("width", ctypes.c_uint32),
        ("depth", ctypes.c_uint32),
        ("flags", ctypes.c_uint32),
    ]


class NativeLib:
    def __init__(self, path: Path | None = None) -> None:
        self.path = find_library() if path is None else Path(path)
        lib = ctypes.CDLL(str(self.path))
        self.lib = lib

        c_char_p = ctypes.c_char_p
        c_void_p = ctypes.c_void_p
        c_u64 = ctypes.c_uint64
        c_u32 = ctypes.c_uint32
        c_i64 = ctypes.c_int64
        c_i32 = ctypes.c_int32
        c_int = ctypes.c_int
        c_usize = ctypes.c_size_t
        c_u64_p = ctypes.POINTER(c_u64)
        c_i64_p = ctypes.POINTER(c_i64)
        c_i32_p = ctypes.POINTER(c_i32)
        c_usize_p = ctypes.POINTER(c_usize)
        c_void_p_p = ctypes.POINTER(c_void_p)
        c_u8 = ctypes.c_uint8

        # Memory freeing returns raw pointer via c_void_p so ctypes does not auto-convert to bytes.
        lib.blind_free_cstr.argtypes = [c_void_p]
        lib.blind_free_cstr.restype = None

        lib.blind_free_bytes.argtypes = [c_void_p, c_usize]
        lib.blind_free_bytes.restype = None

        lib.blind_pool_new.argtypes = [c_u64, c_u64]
        lib.blind_pool_new.restype = c_void_p
        self.new_pool = getattr(lib, "blind_pool_new_managed", lib.blind_pool_new)
        self.new_pool.argtypes = lib.blind_pool_new.argtypes
        self.new_pool.restype = c_void_p

        lib.blind_pool_free.argtypes = [c_void_p]
        lib.blind_pool_free.restype = None

        lib.blind_decode_json.argtypes = [c_char_p, c_char_p, c_i64]
        lib.blind_decode_json.restype = c_void_p

        lib.blind_encode_json.argtypes = [c_char_p, c_char_p]
        lib.blind_encode_json.restype = c_void_p

        lib.blind_translate_decimal.argtypes = [c_char_p, c_char_p, c_char_p]
        lib.blind_translate_decimal.restype = c_void_p

        if hasattr(lib, "blind_orbit_new_json"):
            lib.blind_orbit_new_json.argtypes = [c_char_p]
            lib.blind_orbit_new_json.restype = c_void_p
            lib.blind_pool_orbit_push.argtypes = [c_void_p, c_void_p, c_u64_p, c_usize]
            lib.blind_pool_orbit_push.restype = c_int
            lib.blind_orbit_finish_json.argtypes = [c_void_p, c_int]
            lib.blind_orbit_finish_json.restype = c_void_p

        lib.blind_pool_analyze.argtypes = [c_void_p, c_char_p, c_char_p, c_i64]
        lib.blind_pool_analyze.restype = c_void_p

        lib.blind_pool_analyze_u64.argtypes = [
            c_void_p,
            c_u64,
            c_i64,
            c_i64,
            c_i64,
            c_i64,
            c_i64,
            ctypes.POINTER(BlindProgramMetaC),
        ]
        lib.blind_pool_analyze_u64.restype = c_i32

        lib.blind_pool_evaluate_json.argtypes = [c_void_p, c_u64, c_char_p, c_char_p, c_i64]
        lib.blind_pool_evaluate_json.restype = c_void_p

        lib.blind_pool_evaluate_u64.argtypes = [
            c_void_p,
            c_u64,
            c_u64_p,
            c_usize,
            c_u64,
            c_i64,
            c_u64_p,
            c_u64_p,
            c_i32_p,
            c_u64_p,
        ]
        lib.blind_pool_evaluate_u64.restype = c_i32

        lib.blind_pool_evaluate_bin.argtypes = [
            c_void_p,
            c_u64,
            c_char_p,
            c_usize,
            c_i64,
            c_usize_p,
        ]
        lib.blind_pool_evaluate_bin.restype = c_void_p

        lib.blind_pool_first_zero_bin.argtypes = [
            c_void_p,
            c_u64,
            c_char_p,
            c_usize,
            c_i64,
            c_i32_p,
            c_u64_p,
            c_usize_p,
        ]
        lib.blind_pool_first_zero_bin.restype = c_void_p

        lib.blind_pool_evaluate_batch_u64.argtypes = [
            c_void_p,
            c_u64,
            c_usize,
            c_u64_p,
            c_usize,
            c_u64_p,
            c_i64_p,
            c_u64_p,
            c_u64_p,
            c_i32_p,
            c_u64_p,
        ]
        lib.blind_pool_evaluate_batch_u64.restype = c_i32

        lib.blind_pool_stats_json.argtypes = [c_void_p]
        lib.blind_pool_stats_json.restype = c_void_p

        if hasattr(lib, "blind_pool_shrink_to_fit"):
            lib.blind_pool_shrink_to_fit.argtypes = [c_void_p]
            lib.blind_pool_shrink_to_fit.restype = c_int
        if hasattr(lib, "blind_pool_acquire_program"):
            lib.blind_pool_acquire_program.argtypes = [c_void_p, c_u64]
            lib.blind_pool_acquire_program.restype = None
        if hasattr(lib, "blind_pool_release_program"):
            lib.blind_pool_release_program.argtypes = [c_void_p, c_u64]
            lib.blind_pool_release_program.restype = None
        self.acquire_program = getattr(lib, "blind_pool_acquire_program", None)
        self.release_program = getattr(lib, "blind_pool_release_program", None)
        # Older libraries need an explicit acquisition after each analysis.
        self.acquire_on_analyze = self.acquire_program if self.new_pool is lib.blind_pool_new else None

        lib.blind_pool_save_disk.argtypes = [c_void_p, c_char_p]
        lib.blind_pool_save_disk.restype = c_void_p

        lib.blind_pool_save_disk_ex.argtypes = [c_void_p, c_char_p, c_int]
        lib.blind_pool_save_disk_ex.restype = c_void_p

        lib.blind_pool_load_disk.argtypes = [c_void_p, c_char_p]
        lib.blind_pool_load_disk.restype = c_void_p

        lib.blind_pool_load_selected_disk.argtypes = [c_void_p, c_char_p, c_char_p]
        lib.blind_pool_load_selected_disk.restype = c_void_p

        lib.blind_pool_attach_disk.argtypes = [c_void_p, c_char_p, c_u64_p]
        lib.blind_pool_attach_disk.restype = c_int

        lib.blind_pool_flush_disk.argtypes = [c_void_p, c_u64_p]
        lib.blind_pool_flush_disk.restype = c_int

        lib.blind_pool_prune_disk.argtypes = [c_char_p, c_u64]
        lib.blind_pool_prune_disk.restype = c_void_p

        lib.blind_census_json.argtypes = [c_char_p, c_u64, c_char_p, c_u32]
        lib.blind_census_json.restype = c_void_p

        lib.blind_census_json_ext.argtypes = [
            c_char_p,
            c_u64,
            c_char_p,
            c_u32,
            c_u32,
            ctypes.c_uint8,
        ]
        lib.blind_census_json_ext.restype = c_void_p

        lib.blind_synth_matrix_json.argtypes = [c_char_p, c_u8, c_void_p_p]
        lib.blind_synth_matrix_json.restype = c_int

        lib.blind_synthesize_matrix.argtypes = [c_char_p, c_u8, c_void_p_p]
        lib.blind_synthesize_matrix.restype = c_int

        lib.blind_synthesize_signed_matrix.argtypes = [c_char_p, c_u8, c_void_p_p]
        lib.blind_synthesize_signed_matrix.restype = c_int

        lib.blind_leaf_matrix_json.argtypes = [
            c_char_p,
            ctypes.POINTER(BlindLimitsC),
            c_u8,
            c_void_p_p,
        ]
        lib.blind_leaf_matrix_json.restype = c_int

        lib.blind_synth_leaf_matrix_json.argtypes = [c_char_p, c_void_p_p]
        lib.blind_synth_leaf_matrix_json.restype = c_int

        lib.blind_pool_lookup_reverse_pid.argtypes = [c_void_p, c_u8, c_char_p, c_void_p_p]
        lib.blind_pool_lookup_reverse_pid.restype = c_int

        lib.blind_pool_inspect_json.argtypes = [c_void_p, c_char_p, c_char_p, c_i64]
        lib.blind_pool_inspect_json.restype = c_void_p

        lib.blind_pool_inspect_program_json.argtypes = [c_void_p, c_u64, c_i64]
        lib.blind_pool_inspect_program_json.restype = c_void_p

        lib.blind_prove_never_json.argtypes = [c_char_p, c_char_p, c_u64, c_char_p, c_u8]
        lib.blind_prove_never_json.restype = c_void_p

        lib.blind_synthesize_sequence_json.argtypes = [c_char_p, c_u32, c_i64]
        lib.blind_synthesize_sequence_json.restype = c_void_p

        # Earlier 1.9.1 libraries still support the scalar API.
        if hasattr(lib, "blind_synthesize_sequences_json"):
            lib.blind_synthesize_sequences_json.argtypes = [c_char_p, c_u32, c_i64, c_usize]
            lib.blind_synthesize_sequences_json.restype = c_void_p

        lib.blind_cone_densities_json.argtypes = [c_char_p, c_i64, c_char_p]
        lib.blind_cone_densities_json.restype = c_void_p

        lib.blind_simd_census_l0_json.argtypes = [c_u64, c_u64, c_u32, c_u8]
        lib.blind_simd_census_l0_json.restype = c_void_p

        for sym in (
            "blind_prime_decompose_query_json",
            "blind_inverse_search_hier_json",
            "blind_reduce_l1_to_l0_json",
            "blind_past_age_json",
            "blind_hier_backward_basin_prove_json",
            "blind_build_phase_atlas_json",
            "blind_phase_atlas_classify_json",
            "blind_save_prime_atlas_disk_json",
            "blind_load_prime_atlas_disk_json",
            "blind_save_phase_atlas_disk_json",
            "blind_load_phase_atlas_disk_json",
            "blind_save_quotient_disk_json",
            "blind_lookup_quotient_disk_json",
            "blind_render_macro_pyramid_json",
            "blind_query_programs_json",
            "blind_trace_genealogy_json",
            "blind_build_universal_bct_l0_json",
            "blind_eval_universal_bct_l0_json",
            "blind_build_universal_cts_l0_json",
            "blind_eval_universal_cts_l0_json",
            "blind_build_universal_rc2cm_json",
            "blind_eval_universal_rc2cm_json",
            "blind_export_universal_rc2cm_lean4_json",
            "blind_champion_catalog_json",
            "blind_export_l1h1_d0_decidable_lean4_json",
            "blind_export_two_op_decidable_lean4_json",
            "blind_compile_tipl_source_json",
        ):
            if hasattr(lib, sym):
                fn = getattr(lib, sym)
                fn.argtypes = [c_char_p]
                fn.restype = c_void_p

    def take_cstr(self, ptr: int) -> str:
        if not ptr:
            raise RuntimeError("native FFI returned null pointer")
        try:
            raw = ctypes.cast(ptr, ctypes.c_char_p).value
            return raw.decode("utf-8")
        finally:
            self.lib.blind_free_cstr(ptr)

    def take_bytes(self, ptr: int, length: int) -> bytes:
        if not ptr:
            raise RuntimeError("native FFI returned null byte buffer")
        try:
            return ctypes.string_at(ptr, length)
        finally:
            self.lib.blind_free_bytes(ptr, length)

    def take_json(self, ptr: int) -> dict:
        data = json.loads(self.take_cstr(ptr))
        if not data.get("ok"):
            raise ValueError(data.get("error", "unknown native error"))
        return data


_DEFAULT_LIB: NativeLib | None = None


def get_native() -> NativeLib:
    global _DEFAULT_LIB
    if _DEFAULT_LIB is None:
        _DEFAULT_LIB = NativeLib()
    return _DEFAULT_LIB
