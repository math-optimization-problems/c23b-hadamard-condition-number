# Approximate Hadamard Condition Number Decay Exponent ($1/4 \le C_{23b} \le 1/2$)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization of the bounds $5/23 < 1/4 \le C_{23b} \le 1/2$ on the optimal condition-number decay exponent $C_{23b}$ for $n \times n$ matrices with entries in $\{\pm 1\}$ ([`teorth/optimizationproblems` constant `23b`](https://teorth.github.io/optimizationproblems/constants/23b.html), maintained by Damek Davis, Paata Ivanisvili, and Terence Tao).

## Contents

| Directory | Bound | Main Theorems | Comparator Config |
| :--- | :--- | :--- | :--- |
| [`lower-bound-lean/`](lower-bound-lean/) | $5/23 < 1/4 \le C_{23b} \le 1/2$ | `Constant23b.c23b_lower_bound`, `Constant23b.c23b_gt_5_div_23`, `Constant23b.c23b_upper_bound` | `lower-bound-lean/comparator.json` |

This improves the prior unstarred lower bound $5/23 \approx 0.21739$ (`[Lin2026]`, and independently `[DoC2026]` by DreamingOfClouds in the catalog entry `constants/23b.html#DoC2026`) to $1/4 = 0.25$ and matches the starred catalog lower bounds of $1/4^*$ (`[Mar2026]`, `[Kol2026]`, `[Tir2026-23b-v2]`, marked `*` for limited independent verification under the catalog convention). It also formalizes the odd-order upper bound $C_{23b} \le 1/2$ (`[Pat2026]`). Bracketed keys correspond to the entries in `lower-bound-lean/formalization.yaml` (`sources`). The present formalization is `unreviewed`.

## Verification & Checksums

- `lower-bound-lean/Solution.lean` and its imported `HadamardCond` modules contain zero `sorry`, `native_decide`, or `set_option`, and use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `lower-bound-lean/Challenge.lean` retains three intentional `sorry` placeholders for Comparator matching, and `lower-bound-lean/comparator.json` supplies the Comparator configuration.
- `SHA256SUMS.txt` lists SHA-256 digests (LF bytes) for tracked files at the repository root and under `lower-bound-lean/`.

## Building

```bash
cd lower-bound-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This repository is licensed under the [MIT License](LICENSE).
