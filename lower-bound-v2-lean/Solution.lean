module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.AtTopBot.Basic

import ApproxHadamard.Main

@[expose] public section

namespace ApproxHadamard

open Filter
open scoped Matrix

def IsSignMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, A i j = 1 ∨ A i j = -1

def vecNormSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * x i

noncomputable def sigmaMax {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin n → ℝ, vecNormSq x = 1 ∧ r = Real.sqrt (vecNormSq (A *ᵥ x))}

noncomputable def sigmaMin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : Fin n → ℝ, vecNormSq x = 1 ∧ r = Real.sqrt (vecNormSq (A *ᵥ x))}

noncomputable def condNum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ENNReal :=
  if sigmaMin A = 0 then ⊤ else ENNReal.ofReal (sigmaMax A / sigmaMin A)

noncomputable def kappa (n : ℕ) : ENNReal :=
  ⨅ (A : Matrix (Fin n) (Fin n) ℝ) (_ : IsSignMatrix A), condNum A

def AdmissibleExponent (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    kappa n ≤ ENNReal.ofReal (1 + (n : ℝ) ^ (-α + ε))

noncomputable def C23b : ℝ :=
  sSup {α : ℝ | AdmissibleExponent α}

theorem lower_bound : (1 : ℝ) / 4 ≤ C23b := by
  have hv : ∀ {n : ℕ} (x : Fin n → ℝ), vecNormSq x = ApproxHadamard.Main.vecNormSqM x :=
    fun x => (ApproxHadamard.Main.vecNormSqM_def x).symm
  have hmax : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
      sigmaMax A = ApproxHadamard.Main.sigmaMaxM A := fun A => by
    rw [ApproxHadamard.Main.sigmaMaxM_def]; simp [sigmaMax, hv]
  have hmin : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
      sigmaMin A = ApproxHadamard.Main.sigmaMinM A := fun A => by
    rw [ApproxHadamard.Main.sigmaMinM_def]; simp [sigmaMin, hv]
  have hcond : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
      condNum A = ApproxHadamard.Main.condNumM A := fun A => by
    rw [ApproxHadamard.Main.condNumM_def]; simp [condNum, hmax, hmin]
  have hkap : ∀ n : ℕ, kappa n = ApproxHadamard.Main.kappaM n := fun n => by
    rw [ApproxHadamard.Main.kappaM_def]; simp [kappa, IsSignMatrix, hcond]
  have hadm : ∀ α : ℝ, AdmissibleExponent α ↔ ApproxHadamard.Main.AdmissibleExponentM α := fun α => by
    rw [ApproxHadamard.Main.AdmissibleExponentM_def]; simp [AdmissibleExponent, hkap]
  have hC : C23b = ApproxHadamard.Main.C23bM := by
    rw [ApproxHadamard.Main.C23bM_def]; simp [C23b, hadm]
  rw [hC]
  exact ApproxHadamard.Main.lower_bound_main

end ApproxHadamard
