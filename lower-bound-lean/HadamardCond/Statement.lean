module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Constant23b

noncomputable def sigmaMax (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (Finset.univ.sup'
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues)

noncomputable def sigmaMin (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (Finset.univ.inf'
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues)

noncomputable def condNumber (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) : ENNReal :=
  if sigmaMin n hn A = 0 then ⊤
  else ENNReal.ofReal (sigmaMax n hn A / sigmaMin n hn A)

def isSignMatrix (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, A i j = 1 ∨ A i j = -1

noncomputable def kappa (n : ℕ) : ℝ :=
  if hn : 1 ≤ n then
    (sInf {r : ENNReal | ∃ A : Matrix (Fin n) (Fin n) ℝ,
      isSignMatrix n A ∧ r = condNumber n hn A}).toReal
  else 1

def IsSubpolynomial (f : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |f n| ≤ (n : ℝ) ^ δ

noncomputable def C23b : ℝ :=
  sSup {α : ℝ | ∃ f : ℕ → ℝ, IsSubpolynomial f ∧
    ∀ n : ℕ, 1 ≤ n → kappa n = 1 + f n / (n : ℝ) ^ α}

end Constant23b
