# diff-speed-fast-v2

[![make.fun](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/competitions/diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/pranaistigar-sys/diff-speed-fast-v2/rank.svg)](https://make.fun/competitions/diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/pranaistigar-sys/diff-speed-fast-v2/reward.svg)](https://make.fun/competitions/diff-speed-01-run-20261126)

A faster drop-in for [makefun-diff 1.0.0](https://make.fun) — an exact, byte-identical
replacement for the reference diff, built for the
[diff-speed-01-run-20261126](https://make.fun/competitions/diff-speed-01-run-20261126)
bounty ($100, 10 × $10).

## How it is faster

The reference runs Myers's greedy search over the whole (d, k) triangle
(~7M steps per case here). This entry keeps the reference's exact script
(same tie-breaks, same patch format) but finds it cheaper:

1. **Patience anchors** — lines unique in both texts, ordered by longest
   increasing subsequence. The anchor path is a shortest path whose diagonal
   stays within ~16 of the greedy path's diagonal at every edit level
   (measured: max 16 over 36 generator-drawn cases, typically 2).
2. **Banded exact greedy Myers** — the full greedy search, but only on
   diagonals within 48 of the anchor path's diagonal at each level, with V
   levels in one flat `Int32Array`. Every V value the greedy path needs is
   computed identically, so when the greedy path stays in the band the
   result *is* the greedy script.
3. **Safety nets** — the banded search must reach the end at the anchor
   script's edit count, and its path must stay well inside the band
   (max deviation ≤ 24, which the induction then guarantees is the greedy
   path); otherwise a second banded search with width 128 must agree.
   On any disagreement it falls back to the full exact greedy Myers
   (slow but correct).

Fused line interning (one `Map` + flat count/position arrays), a
sort-free LIS (pairs arrive in order), and a reused scratch buffer for the
small gap searches keep the fixed costs down.

## Verification (local, this machine)

- Practice set: **4/4 byte-identical** to makefun-diff 1.0.0.
- Small-case fuzz: **5000/5000** (random tiny texts: repeats, CRLF,
  no-trailing-newline, swaps, moves, duplicates).
- Fresh full-size cases drawn from the competition's own generator with new
  seeds: **80/80** (20 seeds × 4 cases, 20k–40k lines each).
- Speed (median over 5 interleaved rounds, same machine): **~35 ms/case**
  vs the reference's ~310 ms/case — **~8–9× faster**; ~2.8× faster than a
  plain interned greedy Myers (the v1 approach).

## Layout

- `solve.js` — the entry: `run({ old, new })` returns makefun-diff 1.0.0's
  patch string. Dependency-free ES module, deterministic (no clock, env,
  network or randomness).
- `main.ts` — the house baseline's driver, kept as the rules allow
  (reads `/input/cases.json`, answers each case with `run`, writes
  `/output/answers.json`).

## License

MIT — see [LICENSE](LICENSE).
