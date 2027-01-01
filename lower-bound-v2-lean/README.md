# Approximate Hadamard Condition-Number Decay: Lower Bound `Câ‚‚â‚ƒb â‰?1/4`

A Lean `v4.36.0` / Mathlib `v4.36.0` formalization proving that the optimal decay
exponent $C_{23b}$ for the minimal condition number $\kappa(n)$ of $n \times n$
$\{\pm 1\}$-matrices satisfies

$$C_{23b} \ge \frac{1}{4}.$$

This improves the unstarred lower bound $5/23 \approx 0.21739$ (`[Lin2026]`) and independently proves the
starred bound $1/4\text{*}$ (also obtained via different Hadamard-gap arguments in
`[Mar2026]`, `[Kol2026]`, and `[Tir2026-23b-v2]`) recorded in
`teorth/optimizationproblems` (`constants/23b.md`).

## Method

- `ApproxHadamard/GolayHadamard.lean`: length-2 and length-10 Golay pairs with
  Turyn's product rule (showing every $2^a 10^b$ is a Golay length), paired with
  an explicit Cliffordâ€“Golay construction producing an integer Hadamard matrix of
  order $2^{4w + 3} q$ from any sum $q = g_1 + \dots + g_w$ of $w$ Golay lengths.
- `ApproxHadamard/HadamardGaps.lean`: irrationality of $\log_2 5$, Kronecker
  pigeonhole density, and greedy subtraction of $2^a 10^b$ yielding subpolynomial
  Hadamard-order gaps $m - n \le n^\varepsilon$ for every $\varepsilon > 0$.
- `ApproxHadamard/Orthogonalize.lean`: block orthogonalization
  $M = D + C (I - A)^{-1} B$ of $(k + n) \times (k + n)$ Hadamard matrices into
  $n \times n$ orthogonal matrices with uniform entry bound $(1 + \delta)/\sqrt{n}$.
- `ApproxHadamard/RandomRound.lean`: finite product-distribution rounding and
  power-of-two closed-walk trace moments via first-appearance leaf peeling and
  iterated Cauchyâ€“Schwarz.
- `ApproxHadamard/Main.lean`: condition-number perturbation bound, elementary
  odd-dimension upper bound ($\alpha \le 1$, proving boundedness above of
  admissible exponents), and assembly of $1/4 \le C_{23b}$.

## Main Theorem (`Challenge.lean` / `Solution.lean`)

- `ApproxHadamard.lower_bound`: `(1 : â„? / 4 â‰?C23b`.

## References

- `[AJM2025]` B. Alexeev, J. Jasper, and D. G. Mixon, *Asymptotically optimal approximate Hadamard matrices*, `arXiv:2511.14653` (2025).
- `[Lin2026]` J. Linge, *Condition-number decay lower bound for constant 23b*, GitHub (2026). <https://github.com/Jacklinge12/c23b-condition-number-decay-lower-bound>
- `[Mar2026]` J. Mark, *Sparse multi-base representations and asymptotic existence of Hadamard matrices*, `aiXiv:2611.00465` (2026).
- `[Kol2026]` A. Kolpakov, *Hadamard orders in short intervals*, `hexagon:2612.00445` (2026).
- `[Tir2026-23b-v2]` N. Tiruviluamala, *Exact rational/integer certificate for $C_{23b}$*, GitHub (2026). <https://github.com/theslyprofessor/opt-certs-2026-12/tree/8ec6c94fb57106e6fe25f2309fe52d63da0a9ab6/C_23b_v2>

## Build & Verification

```bash
lake exe cache get
lake build Solution
```

`Challenge.lean` states the problem with zero local imports and a single `sorry`
placeholder for Comparator. `Solution.lean` proves `ApproxHadamard.lower_bound`
with zero `sorry`. `comparator.json` configures the Challenge/Solution pairing.

## AI Assistance

Prepared with AI assistance.

## License

Copyright (c) 2026 G. Du. Released under the MIT License (`../LICENSE`).
