# `.xd` Textual Language (`XD_LANGUAGE.md`)

The `.xd` language is the human-readable frontend for `pid-tree-v1` (canonical unlimited space).

## 1. Tree Syntax
- Ordinary instruction: `(sources|guards|targets)` with 1–2 sources, 0–2 guards, 0–2 targets; trailing empty roles may be omitted.
  - `(x)` consumes `x`.
  - `(x|g)` consumes `x` if `g > 0`.
  - `(x||y)` transfers `x` to `y`.
  - `(x,y|g|z)` transfers `min(x,y)` from `x` and `y` to `z` if `g > 0`.
- `CALL` instruction: `[timer|guard|counter body...]` with optional guard and counter; trailing empty roles omitted.
- Comments begin with `#` to end of line.
- Identifier alphabet: `0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ$abcdefghijklmnopqrstuvwxyz_`. Names are assigned 0-based coordinates by first appearance (`header` before `body`).

## 2. Named Programs, Expressions & Direct PID Interpretation
```text
program $add(x, y) {
    0=[r]
    (x||r)
    (y||r)
}
```
- Program and global names start with `$` plus at least one alphabet character.
- `0=[...]` declares ordered outputs (must appear before constants if present).
- `<decimal>=[a, b]` initializes constants for variables in the tree.
- Scripts support `import "relative/path.xd"` strictly sandboxed to the importing file's directory (no `..`, no symlinks escaping directory, no reserved Windows device names).
- **Direct PID-backed interpretation (`run_script`, `evaluate_expression`, `evaluate_parsed_expression`)**:
  - In `python/blind_tipl/compiler/expressions.py` and `script.py`, expressions such as `$add($dup(7).1, 9)` and global references (`$var.1`) parse into an RPN action tuple (`read_expression`) and execute directly on a value stack by invoking `Program.evaluate(pool, args)` (**one root pass**, `T = 1`) for each constituent `Program` PID.
  - `Program._analyzed` (`programs.py`) caches native `AnalyzedProgram` handles per `(Pool, pid, max_instructions)` in a `WeakKeyDictionary`, keeping per-program `RegionIr` entries hot in `Pool` without inlining nested calls into monolithic expression PIDs.
- **Explicit monolithic compilation (`compile_expression`, `compile_parsed_expression`)**:
  - When a single standalone PID representing an entire closed expression is explicitly needed, `compile_expression` / `compile_parsed_expression` inline the expression into one `Program` (optionally running `optimize.minimize`).
