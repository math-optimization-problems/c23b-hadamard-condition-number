module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Challenge: Lower Bound on Approximate Hadamard Condition-Number Decay ($C_{23b}$)

For a real $n \times n$ matrix $A$, the extreme singular values are
$\sigma_{\max}(A) = \sup_{\|x\|_2 = 1} \|A x\|_2$ and
$\sigma_{\min}(A) = \inf_{\|x\|_2 = 1} \|A x\|_2$, and the condition number is
$\kappa(A) = \sigma_{\max}(A) / \sigma_{\min}(A)$ (equal to $\infty$ when $\sigma_{\min}(A) = 0$).

Let $\kappa(n) = \min_{A \in \{\pm 1\}^{n \times n}} \kappa(A)$. The constant $C_{23b}$ is
the supremum of all real $\alpha$ such that $\kappa(n) \le 1 + n^{-\alpha + \varepsilon}$
eventually for every $\varepsilon > 0$ (equivalently $\kappa(n) = 1 + f(n)/n^\alpha$ with
subpolynomial $f$).

This challenge asks for a proof that $C_{23b} \ge 1/4$.
-/

@[expose] public section

namespace ApproxHadamard

open Filter
open scoped Matrix

/-- A real `n × n` matrix has all entries in `{-1, 1}`. -/
def IsSignMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, A i j = 1 ∨ A i j = -1

/-- Squared Euclidean norm of a vector in `ℝ^n`. -/
def vecNormSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * x i

/-- Largest singular value `σ_max(A) = sup_{‖x‖₂ = 1} ‖A x‖₂`. -/
noncomputable def sigmaMax {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin n → ℝ, vecNormSq x = 1 ∧ r = Real.sqrt (vecNormSq (A *ᵥ x))}

/-- Smallest singular value `σ_min(A) = inf_{‖x‖₂ = 1} ‖A x‖₂`. -/
noncomputable def sigmaMin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : Fin n → ℝ, vecNormSq x = 1 ∧ r = Real.sqrt (vecNormSq (A *ᵥ x))}

/-- Condition number `κ(A) ∈ [0, ∞]`, equal to `⊤` when `σ_min(A) = 0`. -/
noncomputable def condNum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ENNReal :=
  if sigmaMin A = 0 then ⊤ else ENNReal.ofReal (sigmaMax A / sigmaMin A)

/-- Minimum condition number `κ(n)` over all `n × n` sign matrices. -/
noncomputable def kappa (n : ℕ) : ENNReal :=
  ⨅ (A : Matrix (Fin n) (Fin n) ℝ) (_ : IsSignMatrix A), condNum A

/-- An exponent `α` is admissible if `κ(n) ≤ 1 + n^{-α + ε}` eventually for every `ε > 0`. -/
def AdmissibleExponent (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    kappa n ≤ ENNReal.ofReal (1 + (n : ℝ) ^ (-α + ε))

/-- Optimal decay exponent `C_23b` for `κ(n) - 1`. -/
noncomputable def C23b : ℝ :=
  sSup {α : ℝ | AdmissibleExponent α}

/-- Certified lower bound `C_23b ≥ 1 / 4`. -/
theorem lower_bound : (1 : ℝ) / 4 ≤ C23b := by
  sorry

end ApproxHadamard
