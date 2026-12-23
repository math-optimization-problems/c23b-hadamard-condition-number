# Approximate Hadamard Condition Number Decay Exponent ($1/4 \le C_{23b} \le 1/2$)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization of the bounds

$$\frac{5}{23} < \frac{1}{4} \le C_{23b} \le \frac{1}{2}$$

for `teorth/optimizationproblems` constant `23b` ([constants/23b.html](https://teorth.github.io/optimizationproblems/constants/23b.html)), where $\kappa(n) := \min_{A \in \{\pm 1\}^{n \times n}} \sigma_{\max}(A) / \sigma_{\min}(A)$ (singular matrices have condition number $+\infty$) and $C_{23b}$ is the supremum of all $\alpha \in \mathbb{R}$ such that $\kappa(n) = 1 + f(n) / n^\alpha$ for all $n \ge 1$ for some subpolynomial function $f : \mathbb{N} \to \mathbb{R}$ ($|f(n)| \le n^\delta$ eventually for every $\delta > 0$).

The lower bound $1/4 = 0.25$ strictly improves the prior unstarred bound $5/23 \approx 0.21739$ (`[Lin2026]`, and independently `[DoC2026]` by DreamingOfClouds in `constants/23b.html#DoC2026`) and matches the starred catalog entries $1/4^*$ (`[Mar2026]`, `[Kol2026]`, `[Tir2026-23b-v2]`, marked `*` for limited independent verification under the catalog convention). The upper bound $C_{23b} \le 1/2$ formalizes the odd-order Bhatia-Davis argument (`[Pat2026]`). Bracketed keys correspond to the entries in `formalization.yaml` (`sources`). The present formalization is `unreviewed`.

## Main Statements

The target specification in `Challenge.lean` and the proved theorems in `Solution.lean` match three declarations in namespace `Constant23b`:

- `Constant23b.c23b_lower_bound : (1 : ℝ) / 4 ≤ Constant23b.C23b`
- `Constant23b.c23b_gt_5_div_23 : (5 : ℝ) / 23 < Constant23b.C23b`
- `Constant23b.c23b_upper_bound : Constant23b.C23b ≤ 1 / 2`

`Solution.lean` and all imported `HadamardCond` modules contain zero `sorry`, `native_decide`, or `set_option`, and depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. `Challenge.lean` intentionally keeps three `sorry` placeholders for Comparator signature matching (external checking via Comparator is configured in `comparator.json` and is not executed by `lake build`).

## Proof Architecture

1. **`HadamardCond/Statement.lean`**: Defines `Constant23b.sigmaMax`, `Constant23b.sigmaMin`, `Constant23b.condNumber`, `Constant23b.isSignMatrix`, `Constant23b.kappa`, `Constant23b.IsSubpolynomial`, and `Constant23b.C23b` matching `Challenge.lean`.
2. **`HadamardCond/SpectralProps.lean`**: Connects singular values to Rayleigh quotients and Gram-matrix traces ($\sigma_{\max}(A)^{2p} \le \mathrm{Tr}((A^{\mathsf{T}} A)^p)$), proves $\kappa(n) \ge 1$, and establishes the odd-order Bhatia-Davis lower bound (`HadamardCond.condNumber_odd_lower`) yielding `HadamardCond.C23b_bddAbove` and $C_{23b} \le 1/2$.
3. **`HadamardCond/GolayClifford.lean`**: Constructs Golay complementary pairs of lengths $2^a 10^b$, $4 \times 4$ disjoint signed-permutation blocks paired with palindromic/anti-palindromic circulants on $\mathbb{Z}/(2p)\mathbb{Z}$, and dense anti-amicable Clifford-Sylvester Hadamard families, proving `HadamardCond.hasHadamard_of_golay_sum` (any sum $p = \sum_{r=1}^t g_r$ of $t$ Golay lengths lifts to a Hadamard matrix of order $2^{4t+3} p$).
4. **`HadamardCond/HadamardGap.lean`**: Uses parity ($2^a \ne 5^b$ for $b \ge 1$) and Dirichlet pigeonhole on $\{b \log_2 5\}$ to greedily decompose every $p \ge 1$ into $t \le \log p / \log M + C_M$ positive terms of the form $2^a 10^b$, yielding subpolynomial Hadamard gaps `HadamardCond.hadamard_gap`: for every $\varepsilon > 0$, eventually there exists a Hadamard order $m \in [n, n + n^\varepsilon]$.
5. **`HadamardCond/Orthogonalize.lean`**: Formalizes the block orthogonalization $M = D + C(I - A)^{-1} B$ (`HadamardCond.orthogonal_from_hadamard`, adapting `[AJM2025]` Lemmas 3 and 4) for $n \ge 1$, $k < \sqrt{n}$, and any Hadamard matrix of order $n + k$, using a Frobenius-norm invertibility bound for $I - A$, giving $M^{\mathsf{T}} M = M M^{\mathsf{T}} = I_n$ and $|M_{ij}| \le (1 + \delta) / \sqrt{n}$ for $\delta = k / (\sqrt{n}(1 - k / \sqrt{n}))$.
6. **`HadamardCond/TraceRounding.lean`**: Proves `HadamardCond.exists_signMatrix_trace_rounding` by expanding $\mathbb{E}[\mathrm{Tr}((E^{\mathsf{T}} E)^p)]$ over the finite product space $\{\pm 1\}^{n \times n}$ into closed bipartite walks of length $2p$ and peeling a spanning discovery tree for every non-vanishing walk pattern: for $p \ge 1$, $|P_{ij}| \le 1$, and $v \ge 1$ bounding every row and column sum $\sum_j (1 - P_{ij}^2) \le v$ and $\sum_i (1 - P_{ij}^2) \le v$, there exists $X \in \{\pm 1\}^{n \times n}$ with $\sigma_{\max}(X - P) \le 2p \cdot n^{1/(2p)} \sqrt{v}$.
7. **`HadamardCond/Main.lean`**: Combines subpolynomial Hadamard gaps, block orthogonalization, and $2p$-th moment trace rounding with fixed $p = \lceil 2/\gamma_0 \rceil + 1$ and $\varepsilon = \gamma_0 / 2$ to prove `HadamardCond.kappa_eventually_le_quarter`, `HadamardCond.C23b_ge_quarter`, `HadamardCond.C23b_gt_5_div_23`, and `HadamardCond.C23b_le_half`.

## Scope & Limitations

- The present orthogonalization and trace-moment estimates yield exponent $1/4$. The gap to the upper bound $1/2$ remains open.
- The greedy $2^a 10^b$ covering achieves Hadamard gaps $O(n^\varepsilon)$ for every fixed $\varepsilon > 0$ using elementary pigeonhole approximation.

## Building

```bash
lake exe cache get
lake build
```

`SHA256SUMS.txt` records SHA-256 digests (LF line endings) for all tracked files in this directory other than `SHA256SUMS.txt` itself.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. This package is released under the root [MIT License](../LICENSE).
