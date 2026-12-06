# Code for *Who Picks the ε?*

Epsilon-Delta Proofs in Lean

All the code from *Who Picks the ε?* by Cole Ducade (Time & Compound Lab).

## Get the code

- Click the green **Code** button, then **Download ZIP**.
- Or with git: `git clone https://github.com/time-compound-lab/who-picks-epsilon-lean-en.git`

## Run it

Requirements: Lean 4 (install with elan; the version, 4.34.1, is set by lean-toolchain) and Mathlib v4.34.1 (fetched by lake exe cache get below). Appendix B shows how to install them.

Example:

```
lake exe cache get
lake build
```

## Layout

Each chapter is one file: `EpsilonEn/Ch01.lean` is Chapter 1, `EpsilonEn/Ch15.lean` is Chapter 15 (`Ch00.lean` is the Introduction). The code appears in the same order as in the book. If `lake build` succeeds, Lean has accepted the code of every chapter. To check one chapter, type `lake build EpsilonEn.Ch05`. Code the book shows on purpose to produce an error is left out.

## License

MIT. Copy it, change it, use it.
