module

public import ApproxHadamard.HadamardGaps
public import ApproxHadamard.Orthogonalize
public import ApproxHadamard.RandomRound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring


namespace ApproxHadamard.Main

open Filter
open scoped Matrix
open ApproxHadamard.GolayHadamard ApproxHadamard.HadamardGaps
  ApproxHadamard.Orthogonalize ApproxHadamard.RandomRound


public abbrev IsSignMatrixM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, A i j = 1 ∨ A i j = -1

public def vecNormSqM {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * x i

public theorem vecNormSqM_def {n : ℕ} (x : Fin n → ℝ) :
    vecNormSqM x = ∑ i : Fin n, x i * x i := by rfl

public noncomputable def sigmaMaxM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin n → ℝ, vecNormSqM x = 1 ∧ r = Real.sqrt (vecNormSqM (A *ᵥ x))}

public theorem sigmaMaxM_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    sigmaMaxM A = sSup {r : ℝ | ∃ x : Fin n → ℝ, vecNormSqM x = 1 ∧ r = Real.sqrt (vecNormSqM (A *ᵥ x))} := by
  rfl

public noncomputable def sigmaMinM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : Fin n → ℝ, vecNormSqM x = 1 ∧ r = Real.sqrt (vecNormSqM (A *ᵥ x))}

public theorem sigmaMinM_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    sigmaMinM A = sInf {r : ℝ | ∃ x : Fin n → ℝ, vecNormSqM x = 1 ∧ r = Real.sqrt (vecNormSqM (A *ᵥ x))} := by
  rfl

public noncomputable def condNumM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ENNReal :=
  if sigmaMinM A = 0 then ⊤ else ENNReal.ofReal (sigmaMaxM A / sigmaMinM A)

public theorem condNumM_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    condNumM A = if sigmaMinM A = 0 then ⊤ else ENNReal.ofReal (sigmaMaxM A / sigmaMinM A) := by
  rfl

public noncomputable def kappaM (n : ℕ) : ENNReal :=
  ⨅ (A : Matrix (Fin n) (Fin n) ℝ) (_ : IsSignMatrixM A), condNumM A

public theorem kappaM_def (n : ℕ) :
    kappaM n = ⨅ (A : Matrix (Fin n) (Fin n) ℝ) (_ : IsSignMatrixM A), condNumM A := by rfl

public def AdmissibleExponentM (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    kappaM n ≤ ENNReal.ofReal (1 + (n : ℝ) ^ (-α + ε))

public theorem AdmissibleExponentM_def (α : ℝ) :
    AdmissibleExponentM α ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        kappaM n ≤ ENNReal.ofReal (1 + (n : ℝ) ^ (-α + ε)) := by rfl

public noncomputable def C23bM : ℝ :=
  sSup {α : ℝ | AdmissibleExponentM α}

public theorem C23bM_def : C23bM = sSup {α : ℝ | AdmissibleExponentM α} := by rfl

private theorem vecNormSqM_eq_vNormSq {n : ℕ} (x : Fin n → ℝ) : vecNormSqM x = vNormSq x := by
  rw [vecNormSqM_def, vNormSq_def]

private theorem unit_sphere_nonempty {n : ℕ} (hn : 0 < n) :
    ∃ x : Fin n → ℝ, vecNormSqM x = 1 := by
  let e0 : Fin n → ℝ := fun i => if i = ⟨0, hn⟩ then 1 else 0
  refine ⟨e0, ?_⟩
  rw [vecNormSqM_def]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp [e0]
  · intro i _ hi; simp [e0, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem sign_matrix_sv_bddAbove {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsSignMatrixM A) :
    BddAbove {r : ℝ | ∃ x : Fin n → ℝ, vecNormSqM x = 1 ∧ r = Real.sqrt (vecNormSqM (A *ᵥ x))} := by
  refine ⟨(n : ℝ), ?_⟩
  rintro r ⟨x, hx, rfl⟩
  rw [vecNormSqM_eq_vNormSq] at hx ⊢
  have hrow : ∀ i : Fin n, ((A *ᵥ x) i) ^ 2 ≤ (n : ℝ) := by
    intro i
    have hcs := abs_dot_le_sqrt_mul_sqrt (fun j => A i j) x
    have hAn : vNormSq (fun j => A i j) = (n : ℝ) := by
      rw [vNormSq_def]
      have h1 : ∀ j : Fin n, A i j * A i j = 1 := fun j => by
        rcases hA i j with h | h <;> simp [h]
      simp [h1]
    have hax : (A *ᵥ x) i = ∑ j : Fin n, A i j * x j := rfl
    rw [hax, ← sq_abs]
    calc |∑ j : Fin n, A i j * x j| ^ 2
        ≤ (Real.sqrt (vNormSq (fun j => A i j)) * Real.sqrt (vNormSq x)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = (n : ℝ) := by rw [hAn, hx, Real.sqrt_one, mul_one, Real.sq_sqrt (by positivity)]
  have hsum : vNormSq (A *ᵥ x) ≤ (n : ℝ) ^ 2 := by
    rw [vNormSq_def]
    calc ∑ i : Fin n, (A *ᵥ x) i * (A *ᵥ x) i
        = ∑ i : Fin n, ((A *ᵥ x) i) ^ 2 := by simp [sq]
      _ ≤ ∑ _i : Fin n, (n : ℝ) := Finset.sum_le_sum fun i _ => hrow i
      _ = (n : ℝ) ^ 2 := by simp [sq]
  calc Real.sqrt (vNormSq (A *ᵥ x))
      ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = (n : ℝ) := Real.sqrt_sq (by positivity)


private theorem condNumM_le_of_close_orth {n : ℕ} (hn : 0 < n)
    (M X : Matrix (Fin n) (Fin n) ℝ) (hM2 : Mᵀ * M = 1)
    {w η : ℝ} (hw : 0 < w) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hclose : ∀ x : Fin n → ℝ,
      Real.sqrt (vNormSq ((X - (1 / w) • M) *ᵥ x)) ≤ (η / w) * Real.sqrt (vNormSq x)) :
    condNumM X ≤ ENNReal.ofReal ((1 + η) / (1 - η)) := by
  have hM_iso : ∀ x : Fin n → ℝ, vNormSq (M *ᵥ x) = vNormSq x := by
    intro x
    rw [vNormSq_def, vNormSq_def]
    calc ∑ i : Fin n, (M *ᵥ x) i * (M *ᵥ x) i
        = ∑ i : Fin n, (∑ j : Fin n, M i j * x j) * (∑ k : Fin n, M i k * x k) := rfl
      _ = ∑ j : Fin n, ∑ k : Fin n, x j * x k * (Mᵀ * M) j k := by
          have h1 : ∀ i : Fin n,
              (∑ j : Fin n, M i j * x j) * (∑ k : Fin n, M i k * x k) =
              ∑ j : Fin n, ∑ k : Fin n, x j * x k * (M i j * M i k) := by
            intro i; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      _ = ∑ j : Fin n, x j * x j := by
          rw [hM2]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [hk.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
  have hscale : ∀ x : Fin n → ℝ,
      Real.sqrt (vNormSq (((1 / w) • M) *ᵥ x)) = (1 / w) * Real.sqrt (vNormSq x) := by
    intro x
    have h1 : vNormSq (((1 / w) • M) *ᵥ x) = (1 / w) ^ 2 * vNormSq (M *ᵥ x) := by
      rw [vNormSq_def, vNormSq_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, hM_iso x, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hub : ∀ x : Fin n → ℝ, vecNormSqM x = 1 →
      Real.sqrt (vecNormSqM (X *ᵥ x)) ≤ (1 + η) / w := by
    intro x hx
    rw [vecNormSqM_eq_vNormSq] at hx ⊢
    have hsplit : X *ᵥ x = ((1 / w) • M) *ᵥ x + (X - (1 / w) • M) *ᵥ x := by
      rw [Matrix.sub_mulVec]; abel
    have htri := sqrt_vNormSq_add_le (((1 / w) • M) *ᵥ x) ((X - (1 / w) • M) *ᵥ x)
    rw [← hsplit, hscale x, hx, Real.sqrt_one, mul_one] at htri
    have hcl := hclose x
    rw [hx, Real.sqrt_one, mul_one] at hcl
    have : (1 + η) / w = 1 / w + η / w := by ring
    linarith
  have hlb : ∀ x : Fin n → ℝ, vecNormSqM x = 1 →
      (1 - η) / w ≤ Real.sqrt (vecNormSqM (X *ᵥ x)) := by
    intro x hx
    rw [vecNormSqM_eq_vNormSq] at hx ⊢
    have hsplit : ((1 / w) • M) *ᵥ x = X *ᵥ x + (-((X - (1 / w) • M) *ᵥ x)) := by
      rw [Matrix.sub_mulVec]; abel
    have hneg : vNormSq (-((X - (1 / w) • M) *ᵥ x)) = vNormSq ((X - (1 / w) • M) *ᵥ x) := by
      simp [vNormSq_def]
    have htri := sqrt_vNormSq_add_le (X *ᵥ x) (-((X - (1 / w) • M) *ᵥ x))
    rw [← hsplit, hscale x, hneg, hx, Real.sqrt_one, mul_one] at htri
    have hcl := hclose x
    rw [hx, Real.sqrt_one, mul_one] at hcl
    have : (1 - η) / w = 1 / w - η / w := by ring
    linarith
  rcases unit_sphere_nonempty hn with ⟨x₀, hx₀⟩
  let S : Set ℝ := {r : ℝ | ∃ x : Fin n → ℝ, vecNormSqM x = 1 ∧ r = Real.sqrt (vecNormSqM (X *ᵥ x))}
  have hS_ne : S.Nonempty := ⟨Real.sqrt (vecNormSqM (X *ᵥ x₀)), ⟨x₀, hx₀, rfl⟩⟩
  have hmax : sigmaMaxM X ≤ (1 + η) / w := by
    rw [sigmaMaxM_def]
    exact csSup_le hS_ne (by rintro r ⟨x, hx, rfl⟩; exact hub x hx)
  have hmin : (1 - η) / w ≤ sigmaMinM X := by
    rw [sigmaMinM_def]
    exact le_csInf hS_ne (by rintro r ⟨x, hx, rfl⟩; exact hlb x hx)
  have hmin_pos : 0 < sigmaMinM X := lt_of_lt_of_le (by positivity) hmin
  rw [condNumM_def, ite_eq_right_iff.mpr (fun h => absurd h (ne_of_gt hmin_pos))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hratio : sigmaMaxM X / sigmaMinM X ≤ ((1 + η) / w) / ((1 - η) / w) :=
    div_le_div₀ (by positivity) hmax (by positivity) hmin
  have hcancel : ((1 + η) / w) / ((1 - η) / w) = (1 + η) / (1 - η) := by
    field_simp [ne_of_gt hw, show 1 - η ≠ 0 by linarith]
  rwa [hcancel] at hratio


private theorem condNumM_odd_lower {k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) (hA : IsSignMatrixM A) :
    ENNReal.ofReal (1 + 1 / (2 * (2 * k + 1 : ℝ))) ≤ condNumM A := by
  let n : ℕ := 2 * k + 1
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [condNumM_def]
  by_cases h0 : sigmaMinM A = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    let gInt : ℤ := ∑ r : Fin n, (if A r i0 = 1 then (1 : ℤ) else -1) *
      (if A r i1 = 1 then (1 : ℤ) else -1)
    have hm1 : (-1 : ℝ) ≠ 1 := by norm_num
    have hg_cast : (gInt : ℝ) = ∑ r : Fin n, A r i0 * A r i1 := by
      simp only [gInt, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rcases hA r i0 with h1 | h1 <;> rcases hA r i1 with h2 | h2 <;> simp [h1, h2, hm1]
    have hg_odd : gInt % 2 = 1 := by
      have hmod : ∀ S : Finset (Fin n),
          (∑ r ∈ S, (if A r i0 = 1 then (1 : ℤ) else -1) *
            (if A r i1 = 1 then (1 : ℤ) else -1)) % 2 = (S.card : ℤ) % 2 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.card_cons, Int.add_emod, ih]
          push_cast
          have hterm : ((if A a i0 = 1 then (1 : ℤ) else -1) *
              (if A a i1 = 1 then (1 : ℤ) else -1)) % 2 = 1 := by
            rcases hA a i0 with h1 | h1 <;> rcases hA a i1 with h2 | h2 <;>
              simp [h1, h2, hm1]
          rw [hterm]
          omega
      have h := hmod Finset.univ
      simp only [Finset.card_univ, Fintype.card_fin] at h
      rw [h]; omega
    have hg_abs : (1 : ℝ) ≤ |(gInt : ℝ)| := by
      have hne : gInt ≠ 0 := by omega
      have h1 : (1 : ℤ) ≤ |gInt| := by
        rcases lt_or_gt_of_ne hne with h | h
        · rw [abs_of_neg h]; omega
        · rw [abs_of_pos h]; omega
      exact_mod_cast h1
    let s2 : ℝ := Real.sqrt 2
    have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_sq : s2 * s2 = 2 := Real.mul_self_sqrt (by norm_num)
    let up : Fin n → ℝ := fun j => if j = i0 then 1 / s2 else if j = i1 then 1 / s2 else 0
    let um : Fin n → ℝ := fun j => if j = i0 then 1 / s2 else if j = i1 then -(1 / s2) else 0
    have hup_norm : vecNormSqM up = 1 := by
      rw [vecNormSqM_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, up x * up x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have h1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
        have h0' : x ≠ i0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
        simp [up, h0', h1]
      rw [hrest, add_zero]
      simp only [up, ↓reduceIte, hi01.symm]
      field_simp [ne_of_gt hs2_pos]; linarith
    have hum_norm : vecNormSqM um = 1 := by
      rw [vecNormSqM_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, um x * um x = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have h1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
        have h0' : x ≠ i0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
        simp [um, h0', h1]
      rw [hrest, add_zero]
      simp only [um, ↓reduceIte, hi01.symm]
      field_simp [ne_of_gt hs2_pos]; linarith
    have hAup : vecNormSqM (A *ᵥ up) = (n : ℝ) + (gInt : ℝ) := by
      rw [vecNormSqM_def, hg_cast]
      have hrow : ∀ r : Fin n, (A *ᵥ up) r = (A r i0 + A r i1) / s2 := by
        intro r
        change ∑ j : Fin n, A r j * up j = _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, A r x * up x = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have h1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
          have h0' : x ≠ i0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
          simp [up, h0', h1]
        rw [hrest, add_zero]
        simp only [up, ↓reduceIte, hi01.symm]; ring
      have hpt : ∀ r : Fin n, (A *ᵥ up) r * (A *ᵥ up) r = 1 + A r i0 * A r i1 := by
        intro r
        rw [hrow r]
        have hsq0 : A r i0 * A r i0 = 1 := by rcases hA r i0 with h | h <;> simp [h]
        have hsq1 : A r i1 * A r i1 = 1 := by rcases hA r i1 with h | h <;> simp [h]
        field_simp [ne_of_gt hs2_pos]
        linear_combination hsq0 + hsq1 - (1 + A r i0 * A r i1) * hs2_sq
      simp_rw [hpt, Finset.sum_add_distrib]
      simp [n]
    have hAum : vecNormSqM (A *ᵥ um) = (n : ℝ) - (gInt : ℝ) := by
      rw [vecNormSqM_def, hg_cast]
      have hrow : ∀ r : Fin n, (A *ᵥ um) r = (A r i0 - A r i1) / s2 := by
        intro r
        change ∑ j : Fin n, A r j * um j = _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, A r x * um x = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have h1 : x ≠ i1 := (Finset.mem_erase.mp hx).1
          have h0' : x ≠ i0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
          simp [um, h0', h1]
        rw [hrest, add_zero]
        simp only [um, ↓reduceIte, hi01.symm]; ring
      have hpt : ∀ r : Fin n, (A *ᵥ um) r * (A *ᵥ um) r = 1 - A r i0 * A r i1 := by
        intro r
        rw [hrow r]
        have hsq0 : A r i0 * A r i0 = 1 := by rcases hA r i0 with h | h <;> simp [h]
        have hsq1 : A r i1 * A r i1 = 1 := by rcases hA r i1 with h | h <;> simp [h]
        field_simp [ne_of_gt hs2_pos]
        linear_combination hsq0 + hsq1 - (1 - A r i0 * A r i1) * hs2_sq
      simp_rw [hpt, Finset.sum_sub_distrib]
      simp [n]
    have hbdd_up := sign_matrix_sv_bddAbove A hA
    have hbdd_lo : BddBelow {r : ℝ | ∃ x : Fin n → ℝ, vecNormSqM x = 1 ∧ r = Real.sqrt (vecNormSqM (A *ᵥ x))} :=
      ⟨0, by rintro r ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _⟩
    have hmin_nn : 0 ≤ sigmaMinM A := by
      rw [sigmaMinM_def]
      exact le_csInf ⟨Real.sqrt (vecNormSqM (A *ᵥ up)), up, hup_norm, rfl⟩
        (by rintro r ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)
    have hmin_pos : 0 < sigmaMinM A := lt_of_le_of_ne hmin_nn (Ne.symm h0)
    have hmax_p : Real.sqrt ((n : ℝ) + (gInt : ℝ)) ≤ sigmaMaxM A := by
      rw [sigmaMaxM_def, ← hAup]
      exact le_csSup hbdd_up ⟨up, hup_norm, rfl⟩
    have hmax_m : Real.sqrt ((n : ℝ) - (gInt : ℝ)) ≤ sigmaMaxM A := by
      rw [sigmaMaxM_def, ← hAum]
      exact le_csSup hbdd_up ⟨um, hum_norm, rfl⟩
    have hmin_p : sigmaMinM A ≤ Real.sqrt ((n : ℝ) + (gInt : ℝ)) := by
      rw [sigmaMinM_def, ← hAup]
      exact csInf_le hbdd_lo ⟨up, hup_norm, rfl⟩
    have hmin_m : sigmaMinM A ≤ Real.sqrt ((n : ℝ) - (gInt : ℝ)) := by
      rw [sigmaMinM_def, ← hAum]
      exact csInf_le hbdd_lo ⟨um, hum_norm, rfl⟩
    have hmax_ge : Real.sqrt ((n : ℝ) + 1) ≤ sigmaMaxM A := by
      rcases le_or_gt (0 : ℝ) (gInt : ℝ) with hg0 | hg0
      · rw [abs_of_nonneg hg0] at hg_abs
        exact le_trans (Real.sqrt_le_sqrt (by linarith)) hmax_p
      · rw [abs_of_neg hg0] at hg_abs
        exact le_trans (Real.sqrt_le_sqrt (by linarith)) hmax_m
    have hmin_le : sigmaMinM A ≤ Real.sqrt ((n : ℝ) - 1) := by
      rcases le_or_gt (0 : ℝ) (gInt : ℝ) with hg0 | hg0
      · rw [abs_of_nonneg hg0] at hg_abs
        exact le_trans hmin_m (Real.sqrt_le_sqrt (by linarith))
      · rw [abs_of_neg hg0] at hg_abs
        exact le_trans hmin_p (Real.sqrt_le_sqrt (by linarith))
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    refine ENNReal.ofReal_le_ofReal ?_
    have hratio : Real.sqrt ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) - 1) ≤ sigmaMaxM A / sigmaMinM A :=
      div_le_div₀ (le_trans (Real.sqrt_nonneg _) hmax_ge) hmax_ge hmin_pos hmin_le
    have hsq_le : (1 + 1 / (2 * (n : ℝ))) ^ 2 ≤ ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
      rw [le_div_iff₀ hnm1_pos]
      have h1 : (1 + 1 / (2 * (n : ℝ))) ^ 2 * ((n : ℝ) - 1) =
          ((n : ℝ) + 1) - (4 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1) / (4 * (n : ℝ) ^ 2) := by
        field_simp [ne_of_gt hn_pos]; ring
      have hpos_rem : 0 ≤ (4 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1) / (4 * (n : ℝ) ^ 2) := by positivity
      linarith
    have hsqrt_le : 1 + 1 / (2 * (n : ℝ)) ≤ Real.sqrt ((n : ℝ) + 1) / Real.sqrt ((n : ℝ) - 1) := by
      rw [← Real.sqrt_div (by positivity)]
      calc 1 + 1 / (2 * (n : ℝ))
          = Real.sqrt ((1 + 1 / (2 * (n : ℝ))) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (((n : ℝ) + 1) / ((n : ℝ) - 1)) := Real.sqrt_le_sqrt hsq_le
    have hn_cast : (n : ℝ) = 2 * (k : ℝ) + 1 := by simp [n]
    simpa [hn_cast] using le_trans hsqrt_le hratio

private theorem bddAbove_admissible : BddAbove {α : ℝ | AdmissibleExponentM α} := by
  refine ⟨1, fun α hα => ?_⟩
  by_contra hgt
  push Not at hgt
  let ε : ℝ := (α - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hev1 := (AdmissibleExponentM_def α).mp hα ε hε
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (-ε)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
  have hev2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-ε) < 1 / 4 :=
    htend.eventually (gt_mem_nhds (by norm_num))
  rcases Filter.eventually_atTop.mp (hev1.and hev2) with ⟨N, hN⟩
  let k : ℕ := max 1 N
  let n : ℕ := 2 * k + 1
  have hn_ge : N ≤ n := by omega
  have ⟨hkap, hlt⟩ := hN n hn_ge
  have hlo : ENNReal.ofReal (1 + 1 / (2 * (n : ℝ))) ≤ kappaM n := by
    rw [kappaM_def]
    have hn_cast : (n : ℝ) = 2 * (k : ℝ) + 1 := by simp [n]
    rw [hn_cast]
    refine le_iInf fun A => le_iInf fun hA => condNumM_odd_lower (le_max_left 1 N) A hA
  have hcomb := le_trans hlo hkap
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow_eq : (n : ℝ) ^ (-α + ε) = (n : ℝ) ^ (-ε) / (n : ℝ) := by
    have hexp : -α + ε = -ε + (-1 : ℝ) := by simp only [ε]; ring
    rw [hexp, Real.rpow_add hn_pos, Real.rpow_neg_one, div_eq_mul_inv]
  have hstrict : 1 + (n : ℝ) ^ (-α + ε) < 1 + 1 / (2 * (n : ℝ)) := by
    rw [hpow_eq]
    have : (n : ℝ) ^ (-ε) / (n : ℝ) < (1 / 4) / (n : ℝ) :=
      div_lt_div_of_pos_right hlt hn_pos
    have : (1 / 4 : ℝ) / (n : ℝ) < 1 / (2 * (n : ℝ)) := by
      have : (1 / 4 : ℝ) / (n : ℝ) = 1 / (4 * (n : ℝ)) := by ring
      rw [this]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  linarith


private theorem admissible_quarter : AdmissibleExponentM ((1 : ℝ) / 4) := by
  rw [AdmissibleExponentM_def]
  intro ε hε
  let ε' : ℝ := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_q : ε' ≤ 1 / 4 := min_le_right _ _
  let γ : ℝ := ε' / 2
  have hγ_pos : 0 < γ := by positivity
  have hγ_le : γ ≤ 1 / 8 := by dsimp only [γ]; linarith
  let r : ℕ := ⌈2 / ε'⌉.toNat + 1
  let p : ℕ := 2 ^ r
  have hp_pos : 0 < p := Nat.pow_pos (by omega : 0 < 2)
  have h12p_lt : 1 / (2 * (p : ℝ)) < ε' / 4 := by
    have hr_le_p : r ≤ p := le_of_lt (Nat.lt_two_pow_self (n := r))
    have hp_gt : 2 / ε' < (p : ℝ) := by
      have hnn : 0 ≤ ⌈2 / ε'⌉ := Int.ceil_nonneg (by positivity)
      have hcast : ((⌈2 / ε'⌉.toNat : ℕ) : ℝ) = (⌈2 / ε'⌉ : ℝ) := by
        have : ((⌈2 / ε'⌉.toNat : ℕ) : ℤ) = ⌈2 / ε'⌉ := Int.toNat_of_nonneg hnn
        exact_mod_cast this
      have hle : 2 / ε' ≤ (⌈2 / ε'⌉ : ℝ) := Int.le_ceil _
      have hrp : (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast hr_le_p
      have hr_cast : (r : ℝ) = ((⌈2 / ε'⌉.toNat : ℕ) : ℝ) + 1 := by simp [r]
      linarith
    have hp_rpos : (0 : ℝ) < (p : ℝ) := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    have := (div_lt_iff₀ hε'_pos).mp hp_gt
    linarith
  let gapExp : ℝ := ε' - (γ / 2 + 1 / (2 * (p : ℝ)))
  have hgapExp_pos : 0 < gapExp := by
    simp only [gapExp, γ]; linarith
  have hC_pos : (0 : ℝ) < 64 * (p : ℝ) := by positivity
  have hev_had := hadamard_gap_subpoly hγ_pos
  have hev_n1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 4 : ℝ)) < 1 / 4 :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num))
  have hev_eta : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-gapExp) < 1 / (64 * (p : ℝ)) :=
    ((tendsto_rpow_neg_atTop hgapExp_pos).comp
      tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by positivity))
  have hev_half : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 16 : ℝ)) < 1 / (64 * (p : ℝ)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
      tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop 4, hev_had, hev_n1, hev_eta, hev_half] with
      n hn hhad hn1 heta hhalf
  rcases hhad with ⟨m, hnm, hgap_le, hHad_m⟩
  let k : ℕ := m - n
  have hm_eq : k + n = m := Nat.sub_add_cancel hnm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk_real : (k : ℝ) ≤ (n : ℝ) ^ γ := hgap_le
  have hkn_le : (k : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 4 := by
    have h1 : (n : ℝ) ^ γ / Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have h2 : (k : ℝ) / Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ γ / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_right hk_real (le_of_lt hsn_pos)
    linarith
  have hkk : k * k < n := by
    have hsq : ((k : ℝ)) ^ 2 < (n : ℝ) := by
      have hk1 : (k : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt (n : ℝ) := by
        rwa [div_le_iff₀ hsn_pos] at hkn_le
      have hsq1 := pow_le_pow_left₀ (by positivity) hk1 2
      rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)] at hsq1
      nlinarith
    exact_mod_cast (show ((k * k : ℕ) : ℝ) < (n : ℝ) by push_cast; rwa [← sq])
  have hHad_kn : ExistsHadamard (k + n) := hm_eq.symm ▸ hHad_m
  rcases exists_flat_orthogonal (show 0 < n by omega) hkk hHad_kn with ⟨M, hM1, hM2, hM_bound⟩
  let δ : ℝ := (k : ℝ) / (Real.sqrt (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)))
  have h1m_ge : (1 / 2 : ℝ) ≤ 1 - (k : ℝ) / Real.sqrt (n : ℝ) := by linarith
  have hδ_nn : 0 ≤ δ := by
    have : 0 < Real.sqrt (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)) := by nlinarith
    exact div_nonneg (by positivity) (le_of_lt this)
  have hδ_le : δ ≤ 2 * (n : ℝ) ^ (γ - 1 / 2) := by
    have hden_pos : 0 < Real.sqrt (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)) := by nlinarith
    have hden_ge : Real.sqrt (n : ℝ) / 2 ≤ Real.sqrt (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)) := by
      nlinarith
    calc δ ≤ (n : ℝ) ^ γ / (Real.sqrt (n : ℝ) / 2) :=
          div_le_div₀ (by positivity) hk_real (by positivity) hden_ge
      _ = 2 * ((n : ℝ) ^ γ / (n : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow]; ring
      _ = 2 * (n : ℝ) ^ (γ - 1 / 2) := by rw [← Real.rpow_sub hn_pos]
  have hδ_le1 : δ ≤ 1 := by
    have : (n : ℝ) ^ (γ - 1 / 2) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    linarith
  let w : ℝ := (1 + δ) / Real.sqrt (n : ℝ)
  have hw_pos : 0 < w := by positivity
  rcases exists_sign_matrix_close (r := r) (show 0 < n by omega) M hM1 hM2 hw_pos hδ_nn
      hM_bound (le_refl w) with ⟨X, hX_sign, hX_close⟩
  let V : ℝ := max 1 (2 * (n : ℝ) * δ)
  let η : ℝ := w * ((4 * p : ℕ) : ℝ) * (n : ℝ) ^ (1 / (2 * p : ℝ)) * Real.sqrt V
  have hη_nn : 0 ≤ η := by positivity
  have hV_le : V ≤ 4 * (n : ℝ) ^ (1 / 2 + γ) := by
    refine max_le ?_ ?_
    · have : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 + γ) := Real.one_le_rpow hn_ge1 (by positivity)
      linarith
    · calc 2 * (n : ℝ) * δ ≤ 2 * (n : ℝ) * (2 * (n : ℝ) ^ (γ - 1 / 2)) :=
            mul_le_mul_of_nonneg_left hδ_le (by positivity)
        _ = 4 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (γ - 1 / 2)) := by rw [Real.rpow_one]; ring
        _ = 4 * (n : ℝ) ^ (1 / 2 + γ) := by
            rw [← Real.rpow_add hn_pos]; congr 2; ring
  have hη_bound : η ≤ 16 * (p : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ) + γ / 2 + 1 / (2 * (p : ℝ))) := by
    have hw_le2 : w ≤ 2 / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hsn_pos)
    have hsqrtV : Real.sqrt V ≤ 2 * (n : ℝ) ^ ((1 / 2 + γ) / 2) := by
      calc Real.sqrt V ≤ Real.sqrt (4 * (n : ℝ) ^ (1 / 2 + γ)) := Real.sqrt_le_sqrt hV_le
        _ = Real.sqrt 4 * Real.sqrt ((n : ℝ) ^ (1 / 2 + γ)) := Real.sqrt_mul (by norm_num) _
        _ = 2 * (n : ℝ) ^ ((1 / 2 + γ) / 2) := by
            have hs4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [hs4, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn_pos)]
            congr 2; ring
    have hprod_pow : (1 / Real.sqrt (n : ℝ)) * (n : ℝ) ^ (1 / (2 * (p : ℝ))) *
        (n : ℝ) ^ ((1 / 2 + γ) / 2) = (n : ℝ) ^ (-(1 / 4 : ℝ) + γ / 2 + 1 / (2 * (p : ℝ))) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (le_of_lt hn_pos),
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1; ring
    calc η = w * (4 * (p : ℝ)) * (n : ℝ) ^ (1 / (2 * (p : ℝ))) * Real.sqrt V := by
          simp only [η]; push_cast; ring
      _ ≤ (2 / Real.sqrt (n : ℝ)) * (4 * (p : ℝ)) * (n : ℝ) ^ (1 / (2 * (p : ℝ))) *
          (2 * (n : ℝ) ^ ((1 / 2 + γ) / 2)) := by
          have h1 : w * (4 * (p : ℝ)) * (n : ℝ) ^ (1 / (2 * (p : ℝ))) ≤
              (2 / Real.sqrt (n : ℝ)) * (4 * (p : ℝ)) * (n : ℝ) ^ (1 / (2 * (p : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hw_le2 (by positivity)) (by positivity)
          exact mul_le_mul h1 hsqrtV (Real.sqrt_nonneg _) (by positivity)
      _ = 16 * (p : ℝ) * ((1 / Real.sqrt (n : ℝ)) * (n : ℝ) ^ (1 / (2 * (p : ℝ))) *
          (n : ℝ) ^ ((1 / 2 + γ) / 2)) := by ring
      _ = 16 * (p : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ) + γ / 2 + 1 / (2 * (p : ℝ))) := by
          rw [hprod_pow]
  have hη_lt_half : η < 1 / 2 := by
    have hexp_le : -(1 / 4 : ℝ) + γ / 2 + 1 / (2 * (p : ℝ)) ≤ -(1 / 16 : ℝ) := by
      linarith
    have hpow_le : (n : ℝ) ^ (-(1 / 4 : ℝ) + γ / 2 + 1 / (2 * (p : ℝ))) ≤ (n : ℝ) ^ (-(1 / 16 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
    have h1 : 16 * (p : ℝ) * (n : ℝ) ^ (-(1 / 16 : ℝ)) < 1 / 4 := by
      have hmul := mul_lt_mul_of_pos_left hhalf (show (0 : ℝ) < 16 * (p : ℝ) by positivity)
      have hsimp : 16 * (p : ℝ) * (1 / (64 * (p : ℝ))) = 1 / 4 := by
        field_simp [show (p : ℝ) ≠ 0 by positivity]; ring
      linarith
    linarith [mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ 16 * (p : ℝ) by positivity)]
  have h4η_le : 4 * η ≤ (n : ℝ) ^ (-(1 / 4 : ℝ) + ε) := by
    have h1 : 64 * (p : ℝ) * (n : ℝ) ^ (-gapExp) < 1 := by
      have := mul_lt_mul_of_pos_left heta hC_pos
      rwa [mul_one_div_cancel (ne_of_gt hC_pos)] at this
    have h2 : 4 * η ≤ (64 * (p : ℝ) * (n : ℝ) ^ (-gapExp)) * (n : ℝ) ^ (-(1 / 4 : ℝ) + ε') := by
      have hpow_split : (n : ℝ) ^ (-gapExp) * (n : ℝ) ^ (-(1 / 4 : ℝ) + ε') =
          (n : ℝ) ^ (-(1 / 4 : ℝ) + γ / 2 + 1 / (2 * (p : ℝ))) := by
        rw [← Real.rpow_add hn_pos]; congr 1; simp only [gapExp]; ring
      rw [mul_assoc, hpow_split]
      linarith
    have h3 : (64 * (p : ℝ) * (n : ℝ) ^ (-gapExp)) * (n : ℝ) ^ (-(1 / 4 : ℝ) + ε') ≤
        (n : ℝ) ^ (-(1 / 4 : ℝ) + ε') := by
      have := mul_le_mul_of_nonneg_right (le_of_lt h1)
        (Real.rpow_nonneg (le_of_lt hn_pos) (-(1 / 4 : ℝ) + ε'))
      rwa [one_mul] at this
    have h4 : (n : ℝ) ^ (-(1 / 4 : ℝ) + ε') ≤ (n : ℝ) ^ (-(1 / 4 : ℝ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    exact le_trans h2 (le_trans h3 h4)
  have hcond : condNumM X ≤ ENNReal.ofReal ((1 + η) / (1 - η)) := by
    apply condNumM_le_of_close_orth (show 0 < n by omega) M X hM2 hw_pos hη_nn (by linarith)
    intro x
    have hcl := hX_close x
    have hcoeff : η / w = ((4 * p : ℕ) : ℝ) * (n : ℝ) ^ (1 / (2 * p : ℝ)) * Real.sqrt V := by
      simp only [η]; field_simp [ne_of_gt hw_pos]
    rwa [hcoeff]
  have hratio_le : (1 + η) / (1 - η) ≤ 1 + (n : ℝ) ^ (-(1 / 4 : ℝ) + ε) := by
    have h1m : (1 / 2 : ℝ) < 1 - η := by linarith
    have hstep : (1 + η) / (1 - η) ≤ 1 + 4 * η := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hkap_le : kappaM n ≤ condNumM X := by
    rw [kappaM_def]
    exact iInf₂_le X hX_sign
  exact le_trans hkap_le (le_trans hcond (ENNReal.ofReal_le_ofReal hratio_le))

public theorem lower_bound_main : (1 : ℝ) / 4 ≤ C23bM := by
  rw [C23bM_def]
  exact le_csSup bddAbove_admissible admissible_quarter

end ApproxHadamard.Main
