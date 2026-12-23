module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Tao Optimization Constant `23b` (`1 / 4 ≤ Constant23b.C23b ≤ 1 / 2`)

This Mathlib-only Challenge file defines the condition number decay exponent `C23b`
for `±1` approximate Hadamard matrices matching `teorth/optimizationproblems` constant `23b`
(maintained by Damek Davis, Paata Ivanisvili, and Terence Tao:
https://teorth.github.io/optimizationproblems/constants/23b.html).

For an `n × n` real matrix `A` (`n ≥ 1`), its largest and smallest singular values are
`σ_max(A) = √(max_i λ_i(Aᴴ A))` and `σ_min(A) = √(min_i λ_i(Aᴴ A))`, and its condition number is
`κ(A) = σ_max(A) / σ_min(A)` (with `κ(A) = ∞` if `σ_min(A) = 0`).
Setting `κ(n) = min_{A ∈ {±1}^{n × n}} κ(A)`, the constant `C23b` is the supremum of all `α ∈ ℝ`
such that `κ(n) = 1 + f(n) / n^α` for all `n ≥ 1` for some subpolynomial function `f : ℕ → ℝ`
(`∀ δ > 0, ∃ N, ∀ n ≥ N, |f n| ≤ n ^ δ`).

This file states `1 / 4 ≤ Constant23b.C23b`, `5 / 23 < Constant23b.C23b`, and
`Constant23b.C23b ≤ 1 / 2`.
-/

namespace Constant23b

/-- Largest singular value `σ_max(A) = √(max_i λ_i(Aᴴ A))` of a real `n × n` matrix (`n ≥ 1`). -/
noncomputable def sigmaMax (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (Finset.univ.sup'
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues)

/-- Smallest singular value `σ_min(A) = √(min_i λ_i(Aᴴ A))` of a real `n × n` matrix (`n ≥ 1`). -/
noncomputable def sigmaMin (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (Finset.univ.inf'
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues)

/-- Condition number `κ(A) ∈ [1, ∞]` of a real `n × n` matrix (`n ≥ 1`), with `κ(A) = ∞` when
`σ_min(A) = 0`. -/
noncomputable def condNumber (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) : ENNReal :=
  if sigmaMin n hn A = 0 then ⊤
  else ENNReal.ofReal (sigmaMax n hn A / sigmaMin n hn A)

/-- Predicate asserting that every entry of `A` lies in `{-1, 1}`. -/
def isSignMatrix (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, A i j = 1 ∨ A i j = -1

/-- Minimum condition number `κ(n) = min_{A ∈ {±1}^{n × n}} κ(A)` for `n ≥ 1` (and `1` for `n = 0`). -/
noncomputable def kappa (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then
    (sInf {r : ENNReal | ∃ A : Matrix (Fin n) (Fin n) ℝ,
      isSignMatrix n A ∧ r = condNumber n hn A}).toReal
  else 1

/-- Subpolynomial growth predicate: `|f(n)| ≤ n^δ` eventually for every `δ > 0`. -/
def IsSubpolynomial (f : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |f n| ≤ (n : ℝ) ^ δ

/-- **Tao Optimization Constant 23b**: largest exponent `α` such that `κ(n) = 1 + f(n) / n^α`
for all `n ≥ 1` with some subpolynomial `f`. -/
noncomputable def C23b : ℝ :=
  sSup {α : ℝ | ∃ f : ℕ → ℝ, IsSubpolynomial f ∧
    ∀ n : ℕ, 1 ≤ n → kappa n = 1 + f n / (n : ℝ) ^ α}

/-- Main lower bound: `1 / 4 ≤ C23b`. -/
theorem c23b_lower_bound : (1 : ℝ) / 4 ≤ C23b := by
  sorry

/-- Strict improvement over `5 / 23`: `5 / 23 < C23b`. -/
theorem c23b_gt_5_div_23 : (5 : ℝ) / 23 < C23b := by
  sorry

/-- Upper bound: `C23b ≤ 1 / 2`. -/
theorem c23b_upper_bound : C23b ≤ 1 / 2 := by
  sorry

end Constant23b
