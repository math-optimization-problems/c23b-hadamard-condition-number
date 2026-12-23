module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import HadamardCond.GolayClifford
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HadamardCond

open Matrix Constant23b

lemma fin_cauchy_schwarz {k : ℕ} (x y : Fin k → ℝ) :
    (∑ i : Fin k, x i * y i) ^ 2 ≤ (∑ i : Fin k, (x i) ^ 2) * (∑ i : Fin k, (y i) ^ 2) := by
  have h0 : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, (x i * y j - x j * y i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hid : (∑ i : Fin k, ∑ j : Fin k, (x i * y j - x j * y i) ^ 2) =
      2 * ((∑ i : Fin k, (x i) ^ 2) * (∑ j : Fin k, (y j) ^ 2) - (∑ i : Fin k, x i * y i) ^ 2) := by
    have hexp : ∀ i j : Fin k, (x i * y j - x j * y i) ^ 2 =
        (x i) ^ 2 * (y j) ^ 2 + (x j) ^ 2 * (y i) ^ 2 - 2 * (x i * y i) * (x j * y j) := by
      intro i j; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h0a : (∑ i : Fin k, ∑ j : Fin k, (x i) ^ 2 * (y j) ^ 2) =
        (∑ i : Fin k, (x i) ^ 2) * (∑ j : Fin k, (y j) ^ 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h0b : (∑ i : Fin k, ∑ j : Fin k, (x j) ^ 2 * (y i) ^ 2) =
        (∑ i : Fin k, (x i) ^ 2) * (∑ j : Fin k, (y j) ^ 2) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h0c : (∑ i : Fin k, ∑ j : Fin k, 2 * (x i * y i) * (x j * y j)) =
        2 * (∑ i : Fin k, x i * y i) ^ 2 := by
      have : ∀ i : Fin k, (∑ j : Fin k, 2 * (x i * y i) * (x j * y j)) =
          (2 * (x i * y i)) * (∑ j : Fin k, x j * y j) := fun i => by
        rw [← Finset.mul_sum]
      simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum, sq]
      ring
    rw [h0a, h0b, h0c]
    ring
  linarith

lemma fin_l2_triangle {k : ℕ} (x y : Fin k → ℝ) :
    Real.sqrt (∑ i : Fin k, (x i + y i) ^ 2) ≤
      Real.sqrt (∑ i : Fin k, (x i) ^ 2) + Real.sqrt (∑ i : Fin k, (y i) ^ 2) := by
  have hx : 0 ≤ ∑ i : Fin k, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hy : 0 ≤ ∑ i : Fin k, (y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hxy : 0 ≤ ∑ i : Fin k, (x i + y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : ∑ i : Fin k, x i * y i ≤
      Real.sqrt (∑ i : Fin k, (x i) ^ 2) * Real.sqrt (∑ i : Fin k, (y i) ^ 2) := by
    have h1 := fin_cauchy_schwarz x y
    have h2 : (Real.sqrt (∑ i : Fin k, (x i) ^ 2) * Real.sqrt (∑ i : Fin k, (y i) ^ 2)) ^ 2 =
        (∑ i : Fin k, (x i) ^ 2) * (∑ i : Fin k, (y i) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
    have hS_nn : 0 ≤ Real.sqrt (∑ i : Fin k, (x i) ^ 2) * Real.sqrt (∑ i : Fin k, (y i) ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hexp : ∑ i : Fin k, (x i + y i) ^ 2 =
      (∑ i : Fin k, (x i) ^ 2) + 2 * (∑ i : Fin k, x i * y i) + (∑ i : Fin k, (y i) ^ 2) := by
    have hrew : ∀ i : Fin k, (x i + y i) ^ 2 = (x i) ^ 2 + 2 * (x i * y i) + (y i) ^ 2 := fun i => by ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : (Real.sqrt (∑ i : Fin k, (x i + y i) ^ 2)) ^ 2 ≤
      (Real.sqrt (∑ i : Fin k, (x i) ^ 2) + Real.sqrt (∑ i : Fin k, (y i) ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hxy, add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy, hexp]
    linarith
  nlinarith [Real.sqrt_nonneg (∑ i : Fin k, (x i + y i) ^ 2),
    Real.sqrt_nonneg (∑ i : Fin k, (x i) ^ 2), Real.sqrt_nonneg (∑ i : Fin k, (y i) ^ 2)]

lemma mulVec_normSq_le_frobenius {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) :
    ∑ i : Fin k, (A *ᵥ u) i ^ 2 ≤
      (∑ i : Fin k, ∑ j : Fin k, (A i j) ^ 2) * (∑ j : Fin k, (u j) ^ 2) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [Matrix.mulVec, dotProduct] using fin_cauchy_schwarz (fun j => A i j) u

theorem orthogonal_from_hadamard {n k : ℕ} (hn : 1 ≤ n)
    (hk_lt : (k : ℝ) < Real.sqrt (n : ℝ)) (hH : HasHadamard (n + k)) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ,
      Mᵀ * M = 1 ∧ M * Mᵀ = 1 ∧
      ∀ i j : Fin n, |M i j| ≤
        (1 + (k : ℝ) / (Real.sqrt (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)))) / Real.sqrt (n : ℝ) := by
  set m : ℕ := n + k
  obtain ⟨H, hHsign, hHorth⟩ := hH
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsrt_n_le_m : Real.sqrt (n : ℝ) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show n ≤ m by omega))
  let iL : Fin k → Fin m := fun i => ⟨i.1, by omega⟩
  let iR : Fin n → Fin m := fun j => ⟨k + j.1, by omega⟩
  let s : ℝ := 1 / Real.sqrt (m : ℝ)
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => s * H (iL i) (iL j)
  let B : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun i j => s * H (iL i) (iR j)
  let C : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j => s * H (iR i) (iL j)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => s * H (iR i) (iR j)
  have hHorth_left : Hᵀ * H = (m : ℝ) • 1 := by
    have hinv : ((1 / (m : ℝ)) • H) * Hᵀ = 1 := by
      rw [Matrix.smul_mul, hHorth, smul_smul, one_div_mul_cancel (ne_of_gt hm_pos), one_smul]
    have hcomm := (Matrix.mul_eq_one_comm_of_equiv (e := Equiv.refl (Fin m))).mp hinv
    rw [Matrix.mul_smul] at hcomm
    have := congrArg (fun M => (m : ℝ) • M) hcomm
    simpa [smul_smul, mul_inv_cancel₀ (ne_of_gt hm_pos)] using this
  have hsum_split : ∀ f : Fin m → ℝ, ∑ t : Fin m, f t = (∑ i : Fin k, f (iL i)) + ∑ j : Fin n, f (iR j) := by
    intro f
    let e : Fin k ⊕ Fin n ≃ Fin m :=
      { toFun := Sum.elim iL iR
        invFun := fun t => if h : t.1 < k then Sum.inl ⟨t.1, h⟩ else Sum.inr ⟨t.1 - k, by omega⟩
        left_inv := fun x => by
          cases x with
          | inl i => simp [iL, i.2]
          | inr j =>
            have hnot : ¬ k + j.1 < k := by omega
            simp [iR, hnot]
        right_inv := fun t => by
          by_cases h : t.1 < k
          · simp [h, iL]
          · simp [h, iR]; ext; dsimp; omega }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type]
    rfl
  have hs_sq : s * s * (m : ℝ) = 1 := by
    simp only [s]
    field_simp [ne_of_gt hsrt_m_pos]
    exact (Real.sq_sqrt (le_of_lt hm_pos)).symm
  have hcol_dot : ∀ u v : Fin m,
      (∑ i : Fin k, (s * H (iL i) u) * (s * H (iL i) v)) +
      (∑ j : Fin n, (s * H (iR j) u) * (s * H (iR j) v)) = if u = v then 1 else 0 := by
    intro u v
    rw [← hsum_split (fun t => (s * H t u) * (s * H t v))]
    have hfac : ∑ t : Fin m, (s * H t u) * (s * H t v) = (s * s) * (Hᵀ * H) u v := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hfac, hHorth_left]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> [simpa [mul_assoc] using hs_sq; ring]
  have hAA_CC : Aᵀ * A + Cᵀ * C = 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      A, C, Matrix.of_apply]
    have h := hcol_dot (iL i) (iL j)
    have hiff : iL i = iL j ↔ i = j :=
      ⟨fun h => Fin.ext (congrArg (fun x : Fin m => x.1) h), fun h => by subst h; rfl⟩
    simpa [hiff] using h
  have hAB_CD : Aᵀ * B + Cᵀ * D = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      A, B, C, D, Matrix.of_apply]
    have h := hcol_dot (iL i) (iR j)
    have hne : iL i ≠ iR j := by intro hc; have := congrArg Fin.val hc; dsimp [iL, iR] at this; omega
    simpa [hne] using h
  have hBB_DD : Bᵀ * B + Dᵀ * D = 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      B, D, Matrix.of_apply]
    have h := hcol_dot (iR i) (iR j)
    have hiff : iR i = iR j ↔ i = j := by
      constructor
      · intro hc; have := congrArg Fin.val hc; dsimp [iR] at this; exact Fin.ext (by omega)
      · rintro rfl; rfl
    simpa [hiff] using h
  have hAfrob : ∑ i : Fin k, ∑ j : Fin k, (A i j) ^ 2 = (k : ℝ) ^ 2 / (m : ℝ) := by
    have hsq : ∀ i j : Fin k, (A i j) ^ 2 = 1 / (m : ℝ) := by
      intro i j
      simp only [A, Matrix.of_apply, s]
      have hH2 : (H (iL i) (iL j)) ^ 2 = 1 := by
        rcases hHsign (iL i) (iL j) with h | h <;> simp [h]
      rw [mul_pow, hH2, mul_one, _root_.one_div_pow, Real.sq_sqrt (le_of_lt hm_pos)]
    simp [hsq, sq]; ring
  have hk_div_lt : (k : ℝ) / Real.sqrt (m : ℝ) < 1 := by
    rw [div_lt_one hsrt_m_pos]
    exact lt_of_lt_of_le hk_lt hsrt_n_le_m
  have hAu_bound : ∀ u : Fin k → ℝ,
      Real.sqrt (∑ i : Fin k, (A *ᵥ u) i ^ 2) ≤ ((k : ℝ) / Real.sqrt (m : ℝ)) * Real.sqrt (∑ i : Fin k, (u i) ^ 2) := by
    intro u
    have h1 := mulVec_normSq_le_frobenius A u
    rw [hAfrob] at h1
    have hsq_rhs : (((k : ℝ) / Real.sqrt (m : ℝ)) * Real.sqrt (∑ i : Fin k, (u i) ^ 2)) ^ 2 =
        ((k : ℝ) ^ 2 / (m : ℝ)) * (∑ i : Fin k, (u i) ^ 2) := by
      rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hm_pos),
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    have hnnL : 0 ≤ Real.sqrt (∑ i : Fin k, (A *ᵥ u) i ^ 2) := Real.sqrt_nonneg _
    have hnnR : 0 ≤ ((k : ℝ) / Real.sqrt (m : ℝ)) * Real.sqrt (∑ i : Fin k, (u i) ^ 2) := by positivity
    have hsq_lhs : (Real.sqrt (∑ i : Fin k, (A *ᵥ u) i ^ 2)) ^ 2 = ∑ i : Fin k, (A *ᵥ u) i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    nlinarith
  have hIA_lower : ∀ u : Fin k → ℝ,
      (1 - (k : ℝ) / Real.sqrt (m : ℝ)) * Real.sqrt (∑ i : Fin k, (u i) ^ 2) ≤
        Real.sqrt (∑ i : Fin k, (((1 : Matrix (Fin k) (Fin k) ℝ) - A) *ᵥ u) i ^ 2) := by
    intro u
    have hdecomp : u = ((1 - A) *ᵥ u) + (A *ᵥ u) := by
      ext i; simp [Matrix.sub_mulVec, Matrix.one_mulVec]
    have htri := fin_l2_triangle ((1 - A) *ᵥ u) (A *ᵥ u)
    have hsum_eq : (fun i => ((1 - A) *ᵥ u) i + (A *ᵥ u) i) = u := by
      ext i; simp [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [show (∑ i : Fin k, (((1 - A) *ᵥ u) i + (A *ᵥ u) i) ^ 2) = ∑ i : Fin k, (u i) ^ 2 by
      refine Finset.sum_congr rfl fun i _ => ?_
      have := congrFun hsum_eq i; simp [this]] at htri
    linarith [hAu_bound u]
  have hdet_ne : ((1 : Matrix (Fin k) (Fin k) ℝ) - A).det ≠ 0 := by
    intro hdet0
    obtain ⟨u, hu_ne, hu_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hlow := hIA_lower u
    rw [hu_zero] at hlow
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Real.sqrt_zero] at hlow
    have hfac : 0 < 1 - (k : ℝ) / Real.sqrt (m : ℝ) := by linarith
    have hnorm0 : Real.sqrt (∑ i : Fin k, (u i) ^ 2) ≤ 0 := by nlinarith
    have hsum0 : ∑ i : Fin k, (u i) ^ 2 = 0 := by
      have hnn := Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin k => (u i) ^ 2) (fun i _ => sq_nonneg _)
      have : Real.sqrt (∑ i : Fin k, (u i) ^ 2) = 0 := le_antisymm hnorm0 (Real.sqrt_nonneg _)
      have hsq := congrArg (· ^ 2) this
      simpa [Real.sq_sqrt hnn] using hsq
    have hu0 : u = 0 := by
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (u j))).mp hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    exact hu_ne hu0
  have hunit : IsUnit ((1 : Matrix (Fin k) (Fin k) ℝ) - A).det := isUnit_iff_ne_zero.mpr hdet_ne
  set R : Matrix (Fin k) (Fin k) ℝ := (1 - A)⁻¹
  have hR_mul : (1 - A) * R = 1 := Matrix.mul_nonsing_inv (1 - A) hunit
  have hmul_R : R * (1 - A) = 1 := Matrix.nonsing_inv_mul (1 - A) hunit
  let M : Matrix (Fin n) (Fin n) ℝ := D + C * R * B
  have hMTM : Mᵀ * M = 1 := by
    have hCD : Cᵀ * D = -(Aᵀ * B) := eq_neg_of_add_eq_zero_right hAB_CD
    have hDC : Dᵀ * C = -(Bᵀ * A) := by
      have := congrArg Matrix.transpose hCD
      simpa [Matrix.transpose_mul, Matrix.transpose_neg] using this
    have hCC : Cᵀ * C = 1 - Aᵀ * A := by rw [← hAA_CC]; abel
    have hR_trans : Rᵀ * (1 - Aᵀ) = 1 := by
      have := congrArg Matrix.transpose hR_mul
      simpa [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one] using this
    have hmid : -(1 - Aᵀ) * A - Aᵀ * (1 - A) + (1 - Aᵀ * A) = (1 - Aᵀ) * (1 - A) := by
      noncomm_ring
    calc Mᵀ * M
        = (Dᵀ + Bᵀ * Rᵀ * Cᵀ) * (D + C * R * B) := by
          simp only [M, Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Dᵀ * D + Dᵀ * (C * R * B) + Bᵀ * Rᵀ * Cᵀ * D + Bᵀ * Rᵀ * Cᵀ * (C * R * B) := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = Dᵀ * D + (Dᵀ * C) * R * B + Bᵀ * Rᵀ * (Cᵀ * D) + Bᵀ * Rᵀ * (Cᵀ * C) * R * B := by
          simp only [Matrix.mul_assoc]
      _ = Dᵀ * D + (-(Bᵀ * A)) * R * B + Bᵀ * Rᵀ * (-(Aᵀ * B)) + Bᵀ * Rᵀ * (1 - Aᵀ * A) * R * B := by
          rw [hDC, hCD, hCC]
      _ = Dᵀ * D + Bᵀ * Rᵀ * (-(1 - Aᵀ) * A - Aᵀ * (1 - A) + (1 - Aᵀ * A)) * R * B := by
          have h1 : (-(Bᵀ * A)) * R * B = Bᵀ * Rᵀ * (-(1 - Aᵀ) * A) * R * B := by
            calc (-(Bᵀ * A)) * R * B
                = -(Bᵀ * (1 : Matrix (Fin k) (Fin k) ℝ) * A * R * B) := by
                    rw [Matrix.mul_one]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
              _ = -(Bᵀ * (Rᵀ * (1 - Aᵀ)) * A * R * B) := by rw [hR_trans]
              _ = Bᵀ * Rᵀ * (-(1 - Aᵀ) * A) * R * B := by
                  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
          have h2 : Bᵀ * Rᵀ * (-(Aᵀ * B)) = Bᵀ * Rᵀ * (-(Aᵀ * (1 - A))) * R * B := by
            calc Bᵀ * Rᵀ * (-(Aᵀ * B))
                = -(Bᵀ * Rᵀ * Aᵀ * ((1 : Matrix (Fin k) (Fin k) ℝ) * B)) := by
                    rw [Matrix.one_mul]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
              _ = -(Bᵀ * Rᵀ * Aᵀ * (((1 - A) * R) * B)) := by rw [hR_mul]
              _ = Bᵀ * Rᵀ * (-(Aᵀ * (1 - A))) * R * B := by
                  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
          rw [h1, h2]
          simp only [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul]
          abel
      _ = Dᵀ * D + Bᵀ * Rᵀ * ((1 - Aᵀ) * (1 - A)) * R * B := by rw [hmid]
      _ = Dᵀ * D + Bᵀ * ((Rᵀ * (1 - Aᵀ)) * ((1 - A) * R)) * B := by simp only [Matrix.mul_assoc]
      _ = Dᵀ * D + Bᵀ * B := by rw [hR_trans, hR_mul, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := by rw [add_comm]; exact hBB_DD
  have hMMT : M * Mᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (e := Equiv.refl (Fin n))).mp hMTM
  refine ⟨M, hMTM, hMMT, ?_⟩
  intro i j
  have hD_abs : |D i j| = 1 / Real.sqrt (m : ℝ) := by
    simp only [D, Matrix.of_apply, s, abs_mul]
    have h1 : |H (iR i) (iR j)| = 1 := by rcases hHsign (iR i) (iR j) with h | h <;> simp [h]
    rw [h1, mul_one, abs_of_pos (by positivity)]
  have hCRB_eq : (C * R * B) i j = ∑ t : Fin k, C i t * (R *ᵥ fun r => B r j) t := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hC_norm : ∑ t : Fin k, (C i t) ^ 2 = (k : ℝ) / (m : ℝ) := by
    have hsq : ∀ t : Fin k, (C i t) ^ 2 = 1 / (m : ℝ) := by
      intro t
      simp only [C, Matrix.of_apply, s]
      have hH2 : (H (iR i) (iL t)) ^ 2 = 1 := by rcases hHsign (iR i) (iL t) with h | h <;> simp [h]
      rw [mul_pow, hH2, mul_one, _root_.one_div_pow, Real.sq_sqrt (le_of_lt hm_pos)]
    simp [hsq]; ring
  have hB_norm : ∑ r : Fin k, (B r j) ^ 2 = (k : ℝ) / (m : ℝ) := by
    have hsq : ∀ r : Fin k, (B r j) ^ 2 = 1 / (m : ℝ) := by
      intro r
      simp only [B, Matrix.of_apply, s]
      have hH2 : (H (iL r) (iR j)) ^ 2 = 1 := by rcases hHsign (iL r) (iR j) with h | h <;> simp [h]
      rw [mul_pow, hH2, mul_one, _root_.one_div_pow, Real.sq_sqrt (le_of_lt hm_pos)]
    simp [hsq]; ring
  set w : Fin k → ℝ := fun r => B r j
  set u : Fin k → ℝ := R *ᵥ w
  have hu_eq : (1 - A) *ᵥ u = w := by
    simp only [u, Matrix.mulVec_mulVec, hR_mul, Matrix.one_mulVec]
  have hu_norm : Real.sqrt (∑ t : Fin k, (u t) ^ 2) ≤
      Real.sqrt ((k : ℝ) / (m : ℝ)) / (1 - (k : ℝ) / Real.sqrt (m : ℝ)) := by
    have hlow := hIA_lower u
    rw [hu_eq, hB_norm] at hlow
    have hfac : 0 < 1 - (k : ℝ) / Real.sqrt (m : ℝ) := by linarith
    rwa [le_div_iff₀ hfac, mul_comm]
  have hCRB_abs : |(C * R * B) i j| ≤ ((k : ℝ) / (m : ℝ)) / (1 - (k : ℝ) / Real.sqrt (m : ℝ)) := by
    rw [hCRB_eq]
    have hcs := fin_cauchy_schwarz (fun t => C i t) u
    rw [hC_norm] at hcs
    have hprod_bound : Real.sqrt ((k : ℝ) / (m : ℝ)) * Real.sqrt (∑ t : Fin k, (u t) ^ 2) ≤
        ((k : ℝ) / (m : ℝ)) / (1 - (k : ℝ) / Real.sqrt (m : ℝ)) := by
      calc Real.sqrt ((k : ℝ) / (m : ℝ)) * Real.sqrt (∑ t : Fin k, (u t) ^ 2)
          ≤ Real.sqrt ((k : ℝ) / (m : ℝ)) * (Real.sqrt ((k : ℝ) / (m : ℝ)) / (1 - (k : ℝ) / Real.sqrt (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hu_norm (Real.sqrt_nonneg _)
        _ = (Real.sqrt ((k : ℝ) / (m : ℝ))) ^ 2 / (1 - (k : ℝ) / Real.sqrt (m : ℝ)) := by ring
        _ = ((k : ℝ) / (m : ℝ)) / (1 - (k : ℝ) / Real.sqrt (m : ℝ)) := by
            rw [Real.sq_sqrt (by positivity)]
    have hsq_abs : |∑ t : Fin k, C i t * u t| ^ 2 ≤
        (Real.sqrt ((k : ℝ) / (m : ℝ)) * Real.sqrt (∑ t : Fin k, (u t) ^ 2)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (Finset.sum_nonneg fun t _ => sq_nonneg _)]
      exact hcs
    have hnn1 : 0 ≤ |∑ t : Fin k, C i t * u t| := abs_nonneg _
    have hnn2 : 0 ≤ Real.sqrt ((k : ℝ) / (m : ℝ)) * Real.sqrt (∑ t : Fin k, (u t) ^ 2) := by positivity
    nlinarith
  have hM_tri : |M i j| ≤ 1 / Real.sqrt (m : ℝ) + ((k : ℝ) / (m : ℝ)) / (1 - (k : ℝ) / Real.sqrt (m : ℝ)) := by
    have : M i j = D i j + (C * R * B) i j := rfl
    rw [this]
    calc |D i j + (C * R * B) i j| ≤ |D i j| + |(C * R * B) i j| := abs_add_le _ _
      _ ≤ 1 / Real.sqrt (m : ℝ) + ((k : ℝ) / (m : ℝ)) / (1 - (k : ℝ) / Real.sqrt (m : ℝ)) := by
        rw [hD_abs]; linarith
  have h1_le : 1 / Real.sqrt (m : ℝ) ≤ 1 / Real.sqrt (n : ℝ) :=
    one_div_le_one_div_of_le hsrt_n_pos hsrt_n_le_m
  have hk_div_n_lt : (k : ℝ) / Real.sqrt (n : ℝ) < 1 := (div_lt_one hsrt_n_pos).mpr hk_lt
  have hden_pos_n : 0 < 1 - (k : ℝ) / Real.sqrt (n : ℝ) := by linarith
  have hden_le : 1 - (k : ℝ) / Real.sqrt (n : ℝ) ≤ 1 - (k : ℝ) / Real.sqrt (m : ℝ) := by
    have : (k : ℝ) / Real.sqrt (m : ℝ) ≤ (k : ℝ) / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hsrt_n_pos hsrt_n_le_m
    linarith
  have h2_le : ((k : ℝ) / (m : ℝ)) / (1 - (k : ℝ) / Real.sqrt (m : ℝ)) ≤
      ((k : ℝ) / (n : ℝ)) / (1 - (k : ℝ) / Real.sqrt (n : ℝ)) := by
    have hnum_le : (k : ℝ) / (m : ℝ) ≤ (k : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn_pos (by exact_mod_cast (show n ≤ m by omega))
    exact div_le_div₀ (by positivity) hnum_le hden_pos_n hden_le
  have hrhs_eq : (1 + (k : ℝ) / (Real.sqrt (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)))) / Real.sqrt (n : ℝ) =
      1 / Real.sqrt (n : ℝ) + ((k : ℝ) / (n : ℝ)) / (1 - (k : ℝ) / Real.sqrt (n : ℝ)) := by
    have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
    rw [add_div, div_div]
    congr 1
    rw [show Real.sqrt (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) =
        (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)) by
      calc Real.sqrt (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ)
          = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)) := by ring
        _ = (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)) := by rw [hsqn]]
    rw [← div_div]
  linarith only [hM_tri, h1_le, h2_le, hrhs_eq]

end HadamardCond
