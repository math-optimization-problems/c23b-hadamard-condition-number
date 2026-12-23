module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import HadamardCond.HadamardGap
public import HadamardCond.Orthogonalize
public import HadamardCond.TraceRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HadamardCond

open Matrix Constant23b

lemma kappa_le_of_orthogonal_rounding {n : ℕ} (hn : 1 ≤ n)
    (M X : Matrix (Fin n) (Fin n) ℝ) (hMTM : Mᵀ * M = 1) (hX : isSignMatrix n X)
    (w e : ℝ) (hw : 0 < w) (he : 0 ≤ e) (hwe : w * e < 1)
    (hE : sigmaMax n hn (X - (1 / w) • M) ≤ e) :
    kappa n ≤ (1 + w * e) / (1 - w * e) := by
  set E := X - (1 / w) • M
  have hM_norm : ∀ u : Fin n → ℝ, ∑ i : Fin n, (M *ᵥ u) i ^ 2 = ∑ i : Fin n, (u i) ^ 2 := by
    intro u
    rw [vecNormSq_eq_dot]
    have hM' : Mᴴ * M = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hMTM
    rw [hM', Matrix.one_mulVec]
    simp [dotProduct, sq]
  have hscaled_norm : ∀ u : Fin n → ℝ,
      Real.sqrt (∑ i : Fin n, (((1 / w) • M) *ᵥ u) i ^ 2) =
        (1 / w) * Real.sqrt (∑ i : Fin n, (u i) ^ 2) := by
    intro u
    have h1 : ∀ i : Fin n, (((1 / w) • M) *ᵥ u) i ^ 2 = (1 / w) ^ 2 * (M *ᵥ u) i ^ 2 := by
      intro i; simp [Matrix.smul_mulVec, mul_pow]
    simp_rw [h1, ← Finset.mul_sum, hM_norm u]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hE_norm : ∀ u : Fin n → ℝ,
      Real.sqrt (∑ i : Fin n, (E *ᵥ u) i ^ 2) ≤ e * Real.sqrt (∑ i : Fin n, (u i) ^ 2) := by
    intro u
    have h1 := vecNormSq_le_sigmaMax_sq n hn E u
    have h2 : (sigmaMax n hn E) ^ 2 ≤ e ^ 2 :=
      pow_le_pow_left₀ (sigmaMax_nonneg n hn E) hE 2
    have h3 : ∑ i : Fin n, (E *ᵥ u) i ^ 2 ≤ e ^ 2 * ∑ i : Fin n, (u i) ^ 2 :=
      le_trans h1 (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hsq : (Real.sqrt (∑ i : Fin n, (E *ᵥ u) i ^ 2)) ^ 2 ≤
        (e * Real.sqrt (∑ i : Fin n, (u i) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact h3
    nlinarith [Real.sqrt_nonneg (∑ i : Fin n, (E *ᵥ u) i ^ 2),
      show 0 ≤ e * Real.sqrt (∑ i : Fin n, (u i) ^ 2) by positivity]
  have hL_pos : 0 < 1 / w - e := by
    have : 1 / w - e = (1 - w * e) / w := by field_simp [ne_of_gt hw]
    rw [this]; positivity
  have hU_nn : 0 ≤ 1 / w + e := by positivity
  have hmin : 1 / w - e ≤ sigmaMin n hn X := by
    refine sigmaMin_ge_of_lower_bound n hn X (1 / w - e) (le_of_lt hL_pos) fun u => ?_
    have hdecomp : ((1 / w) • M) *ᵥ u = (X *ᵥ u) + ((-E) *ᵥ u) := by
      ext i; simp [E, Matrix.sub_mulVec]
    have htri := fin_l2_triangle (X *ᵥ u) ((-E) *ᵥ u)
    have hneg_norm : ∑ i : Fin n, ((-E) *ᵥ u) i ^ 2 = ∑ i : Fin n, (E *ᵥ u) i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by simp [Matrix.neg_mulVec]
    have hsum_eq : ∑ i : Fin n, ((X *ᵥ u) i + ((-E) *ᵥ u) i) ^ 2 =
        ∑ i : Fin n, (((1 / w) • M) *ᵥ u) i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [congrFun hdecomp i]; rfl
    rw [hsum_eq, hscaled_norm u, hneg_norm] at htri
    have hge : (1 / w - e) * Real.sqrt (∑ i : Fin n, (u i) ^ 2) ≤
        Real.sqrt (∑ i : Fin n, (X *ᵥ u) i ^ 2) := by
      linarith [hE_norm u]
    have hsq := pow_le_pow_left₀ (by positivity) hge 2
    rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  have hmax : sigmaMax n hn X ≤ 1 / w + e := by
    refine sigmaMax_le_of_upper_bound n hn X (1 / w + e) hU_nn fun u => ?_
    have hdecomp : X *ᵥ u = (((1 / w) • M) *ᵥ u) + (E *ᵥ u) := by
      ext i; simp [E, Matrix.sub_mulVec]
    have htri := fin_l2_triangle (((1 / w) • M) *ᵥ u) (E *ᵥ u)
    have hsum_eq : ∑ i : Fin n, ((((1 / w) • M) *ᵥ u) i + (E *ᵥ u) i) ^ 2 =
        ∑ i : Fin n, (X *ᵥ u) i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have := congrFun hdecomp i; simp [this]
    rw [hsum_eq, hscaled_norm u] at htri
    have hle : Real.sqrt (∑ i : Fin n, (X *ᵥ u) i ^ 2) ≤
        (1 / w + e) * Real.sqrt (∑ i : Fin n, (u i) ^ 2) := by
      linarith [hE_norm u]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  have hkap := kappa_le_of_sign_matrix n hn X hX (1 / w - e) (1 / w + e) hL_pos hmin hmax
  have hrew : (1 / w + e) / (1 / w - e) = (1 + w * e) / (1 - w * e) := by
    have hne1 : 1 / w - e ≠ 0 := ne_of_gt hL_pos
    have hne2 : 1 - w * e ≠ 0 := by linarith
    field_simp [ne_of_gt hw, hne1, hne2]
  rwa [hrew] at hkap

theorem kappa_eventually_le_quarter (γ : ℝ) (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → kappa n ≤ 1 + (n : ℝ) ^ (γ - 1 / 4) := by
  set γ0 : ℝ := min γ (1 / 4)
  have hγ0_pos : 0 < γ0 := lt_min hγ (by norm_num)
  have hγ0_le_γ : γ0 ≤ γ := min_le_left _ _
  have hγ0_le_q : γ0 ≤ 1 / 4 := min_le_right _ _
  set p : ℕ := Nat.ceil (2 / γ0) + 1
  have hp1 : 1 ≤ p := by omega
  have h2p_inv : 1 / (2 * (p : ℝ)) ≤ γ0 / 4 := by
    have hp_ge : 2 / γ0 ≤ (p : ℝ) := by
      have hc := Nat.le_ceil (2 / γ0)
      dsimp [p]; push_cast; linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    have h1 := mul_le_mul_of_nonneg_left hp_ge (le_of_lt hγ0_pos)
    field_simp [ne_of_gt hγ0_pos] at h1
    linarith
  set ε : ℝ := γ0 / 2
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N_gap, hN_gap⟩ := hadamard_gap ε hε_pos
  set C0 : ℝ := 12 * (p : ℝ)
  have hC0_pos : 0 < C0 := by positivity
  set N1 : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / (1 / 2 - ε))) + 1
  set N2 : ℕ := Nat.ceil ((3 * C0) ^ (2 / γ0)) + 1
  set N : ℕ := max (max N_gap 16) (max N1 N2)
  refine ⟨N, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hn16 : 16 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hsrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  obtain ⟨m, hnm, hm_le, hHm⟩ := hN_gap n (by omega)
  set k : ℕ := m - n
  have hmk : m = n + k := by omega
  have hk_le_eps : (k : ℝ) ≤ (n : ℝ) ^ ε := by
    have hcast : (k : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hnm
    linarith
  have hhalf_eps_pos : 0 < 1 / 2 - ε := by dsimp [ε]; linarith
  have hn_half_eps : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 - ε) := by
    have hbase : (2 : ℝ) ^ (1 / (1 / 2 - ε)) ≤ (n : ℝ) := by
      have hc := Nat.le_ceil ((2 : ℝ) ^ (1 / (1 / 2 - ε)))
      have : (Nat.ceil ((2 : ℝ) ^ (1 / (1 / 2 - ε))) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show Nat.ceil ((2 : ℝ) ^ (1 / (1 / 2 - ε))) ≤ n by omega)
      linarith
    have h1 := Real.rpow_le_rpow (by positivity) hbase (le_of_lt hhalf_eps_pos)
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hhalf_eps_pos), Real.rpow_one] at h1
    exact h1
  have hk_le_half_sqrt : (k : ℝ) ≤ Real.sqrt (n : ℝ) / 2 := by
    have hprod : 2 * (n : ℝ) ^ ε ≤ Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc 2 * (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 / 2 - ε) * (n : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right hn_half_eps (by positivity)
        _ = (n : ℝ) ^ ((1 / 2 - ε) + ε) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ ((1 : ℝ) / 2) := by congr 1; ring
    linarith
  have hk_lt_sqrt : (k : ℝ) < Real.sqrt (n : ℝ) := by linarith
  rw [hmk] at hHm
  obtain ⟨M, hMTM, hMMT, hM_entry⟩ := orthogonal_from_hadamard hn1 hk_lt_sqrt hHm
  set δ : ℝ := (k : ℝ) / (Real.sqrt (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)))
  have hden_ge_half : (1 : ℝ) / 2 ≤ 1 - (k : ℝ) / Real.sqrt (n : ℝ) := by
    have hdiv : (k : ℝ) / Real.sqrt (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hsrt_n_pos]; linarith
    linarith
  have hδ_nn : 0 ≤ δ := div_nonneg (by positivity) (by positivity)
  have hδ_le_2 : δ ≤ 2 * (n : ℝ) ^ (ε - 1 / 2) := by
    have h1 : δ ≤ 2 * (k : ℝ) / Real.sqrt (n : ℝ) := by
      dsimp only [δ]
      rw [div_le_div_iff₀ (by positivity) hsrt_n_pos]
      have hmul : (k : ℝ) * Real.sqrt (n : ℝ) ≤ 2 * (k : ℝ) * (Real.sqrt (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ))) := by
        nlinarith [show (0 : ℝ) ≤ (k : ℝ) * Real.sqrt (n : ℝ) by positivity]
      linarith
    have h2 : 2 * (k : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * (n : ℝ) ^ (ε - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hn_pos, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk_le_eps (by positivity)) (by norm_num)
    exact le_trans h1 h2
  have hδ_le_1 : δ ≤ 1 := by
    have h1 : (n : ℝ) ^ (ε - 1 / 2) ≤ 1 / 2 := by
      rw [show ε - 1 / 2 = -(1 / 2 - ε) by ring, Real.rpow_neg (le_of_lt hn_pos), inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hn_half_eps
    linarith
  set w : ℝ := (1 + δ) / Real.sqrt (n : ℝ)
  have hw_pos : 0 < w := by positivity
  let P : Matrix (Fin n) (Fin n) ℝ := (1 / w) • M
  have hP_le1 : ∀ i j : Fin n, |P i j| ≤ 1 := by
    intro i j
    simp only [P, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (one_div_pos.mpr hw_pos)]
    rw [one_div_mul_eq_div, div_le_one hw_pos]
    exact hM_entry i j
  have hrow_var : ∀ i : Fin n, ∑ j : Fin n, (1 - (P i j) ^ 2) ≤ 2 * (n : ℝ) * δ := by
    intro i
    have hM_row : ∑ j : Fin n, (M i j) ^ 2 = 1 := by
      have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i i) hMMT
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h
    have hP_sum : ∑ j : Fin n, (P i j) ^ 2 = (n : ℝ) / (1 + δ) ^ 2 := by
      have hterm : ∀ j : Fin n, (P i j) ^ 2 = (1 / w) ^ 2 * (M i j) ^ 2 := fun j => by
        simp [P, mul_pow]
      simp_rw [hterm, ← Finset.mul_sum, hM_row, mul_one]
      dsimp only [w]
      have h1d : 0 < 1 + δ := by linarith
      field_simp [ne_of_gt hsrt_n_pos, ne_of_gt h1d]
      rw [Real.sq_sqrt (le_of_lt hn_pos)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, hP_sum]
    have h1d : 0 < (1 + δ) ^ 2 := by positivity
    rw [sub_le_iff_le_add]
    have hmul : (n : ℝ) * (1 + δ) ^ 2 ≤ (2 * (n : ℝ) * δ + (n : ℝ) / (1 + δ) ^ 2) * (1 + δ) ^ 2 := by
      have heq : (2 * (n : ℝ) * δ + (n : ℝ) / (1 + δ) ^ 2) * (1 + δ) ^ 2 =
          2 * (n : ℝ) * δ * (1 + δ) ^ 2 + (n : ℝ) := by field_simp [ne_of_gt h1d]
      rw [heq]
      have hdiff : (2 * (n : ℝ) * δ * (1 + δ) ^ 2 + (n : ℝ)) - (n : ℝ) * (1 + δ) ^ 2 =
          (n : ℝ) * δ ^ 2 * (3 + 2 * δ) := by ring
      have hdiff_nn : 0 ≤ (n : ℝ) * δ ^ 2 * (3 + 2 * δ) := by positivity
      linarith only [hdiff, hdiff_nn]
    exact le_of_mul_le_mul_right hmul h1d
  have hcol_var : ∀ j : Fin n, ∑ i : Fin n, (1 - (P i j) ^ 2) ≤ 2 * (n : ℝ) * δ := by
    intro j
    have hM_col : ∑ i : Fin n, (M i j) ^ 2 = 1 := by
      have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B j j) hMTM
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h
    have hP_sum : ∑ i : Fin n, (P i j) ^ 2 = (n : ℝ) / (1 + δ) ^ 2 := by
      have hterm : ∀ i : Fin n, (P i j) ^ 2 = (1 / w) ^ 2 * (M i j) ^ 2 := fun i => by
        simp [P, mul_pow]
      simp_rw [hterm, ← Finset.mul_sum, hM_col, mul_one]
      dsimp only [w]
      have h1d : 0 < 1 + δ := by linarith
      field_simp [ne_of_gt hsrt_n_pos, ne_of_gt h1d]
      rw [Real.sq_sqrt (le_of_lt hn_pos)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, hP_sum]
    have h1d : 0 < (1 + δ) ^ 2 := by positivity
    rw [sub_le_iff_le_add]
    have hmul : (n : ℝ) * (1 + δ) ^ 2 ≤ (2 * (n : ℝ) * δ + (n : ℝ) / (1 + δ) ^ 2) * (1 + δ) ^ 2 := by
      have heq : (2 * (n : ℝ) * δ + (n : ℝ) / (1 + δ) ^ 2) * (1 + δ) ^ 2 =
          2 * (n : ℝ) * δ * (1 + δ) ^ 2 + (n : ℝ) := by field_simp [ne_of_gt h1d]
      rw [heq]
      have hdiff : (2 * (n : ℝ) * δ * (1 + δ) ^ 2 + (n : ℝ)) - (n : ℝ) * (1 + δ) ^ 2 =
          (n : ℝ) * δ ^ 2 * (3 + 2 * δ) := by ring
      have hdiff_nn : 0 ≤ (n : ℝ) * δ ^ 2 * (3 + 2 * δ) := by positivity
      linarith only [hdiff, hdiff_nn]
    exact le_of_mul_le_mul_right hmul h1d
  set v : ℝ := 4 * (n : ℝ) ^ (ε + 1 / 2)
  have hv1 : 1 ≤ v := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ (ε + 1 / 2) := Real.one_le_rpow hn_ge1 (by positivity)
    dsimp [v]; linarith
  have h2nd_le_v : 2 * (n : ℝ) * δ ≤ v := by
    calc 2 * (n : ℝ) * δ ≤ 2 * (n : ℝ) * (2 * (n : ℝ) ^ (ε - 1 / 2)) :=
          mul_le_mul_of_nonneg_left hδ_le_2 (by positivity)
      _ = 4 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (ε - 1 / 2)) := by rw [Real.rpow_one]; ring
      _ = 4 * (n : ℝ) ^ (1 + (ε - 1 / 2)) := by rw [← Real.rpow_add hn_pos]
      _ = v := by dsimp [v]; congr 2; ring
  obtain ⟨X, hXsign, hX_err⟩ := exists_signMatrix_trace_rounding hn1 hp1 P hP_le1 v hv1
    (fun i => le_trans (hrow_var i) h2nd_le_v) (fun j => le_trans (hcol_var j) h2nd_le_v)
  set e : ℝ := (2 * (p : ℝ)) * (n : ℝ) ^ (1 / (2 * (p : ℝ))) * Real.sqrt v
  have he_nn : 0 ≤ e := by positivity
  have hsqrt_v : Real.sqrt v = 2 * (n : ℝ) ^ ((ε + 1 / 2) / 2) := by
    dsimp [v]
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn_pos)]
    congr 2; ring
  have hwe_le_C : w * e ≤ 8 * (p : ℝ) * (n : ℝ) ^ (γ0 / 2 - 1 / 4) := by
    have hw_le : w ≤ 2 / (n : ℝ) ^ ((1 : ℝ) / 2) := by
      dsimp [w]; rw [Real.sqrt_eq_rpow]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have he_eq : e = 4 * (p : ℝ) * ((n : ℝ) ^ (1 / (2 * (p : ℝ))) * (n : ℝ) ^ ((ε + 1 / 2) / 2)) := by
      dsimp [e]; rw [hsqrt_v]; ring
    have hwe1 : w * e ≤ 8 * (p : ℝ) * (n : ℝ) ^ (1 / (2 * (p : ℝ)) + (ε + 1 / 2) / 2 - 1 / 2) := by
      have hmul := mul_le_mul hw_le (le_of_eq he_eq) he_nn (by positivity)
      have hsimp : (2 / (n : ℝ) ^ ((1 : ℝ) / 2)) *
          (4 * (p : ℝ) * ((n : ℝ) ^ (1 / (2 * (p : ℝ))) * (n : ℝ) ^ ((ε + 1 / 2) / 2))) =
          8 * (p : ℝ) * (n : ℝ) ^ (1 / (2 * (p : ℝ)) + (ε + 1 / 2) / 2 - 1 / 2) := by
        rw [← Real.rpow_add hn_pos, Real.rpow_sub hn_pos]
        ring
      linarith
    have hexp_le : 1 / (2 * (p : ℝ)) + (ε + 1 / 2) / 2 - 1 / 2 ≤ γ0 / 2 - 1 / 4 := by
      dsimp [ε]; linarith [h2p_inv]
    have hpow_le : (n : ℝ) ^ (1 / (2 * (p : ℝ)) + (ε + 1 / 2) / 2 - 1 / 2) ≤ (n : ℝ) ^ (γ0 / 2 - 1 / 4) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
    exact le_trans hwe1 (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have h3C0_le : 3 * C0 ≤ (n : ℝ) ^ (γ0 / 2) := by
    have hbase : (3 * C0) ^ (2 / γ0) ≤ (n : ℝ) := by
      have hc := Nat.le_ceil ((3 * C0) ^ (2 / γ0))
      have : (Nat.ceil ((3 * C0) ^ (2 / γ0)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show Nat.ceil ((3 * C0) ^ (2 / γ0)) ≤ n by omega)
      linarith
    have h1 := Real.rpow_le_rpow (by positivity) hbase (show 0 ≤ γ0 / 2 by positivity)
    rw [← Real.rpow_mul (by positivity)] at h1
    have hmul1 : (2 / γ0) * (γ0 / 2) = 1 := by field_simp [ne_of_gt hγ0_pos]
    rw [hmul1, Real.rpow_one] at h1
    exact h1
  have hwe_le_third : w * e ≤ (1 / 3) * (n : ℝ) ^ (γ0 - 1 / 4) := by
    have h1 : 8 * (p : ℝ) ≤ C0 := by dsimp [C0]; linarith
    have h2 : C0 * (n : ℝ) ^ (γ0 / 2 - 1 / 4) ≤ (1 / 3) * (n : ℝ) ^ (γ0 - 1 / 4) := by
      have hmul := mul_le_mul_of_nonneg_right h3C0_le (show 0 ≤ (n : ℝ) ^ (γ0 / 2 - 1 / 4) by positivity)
      rw [← Real.rpow_add hn_pos] at hmul
      have hexp : γ0 / 2 + (γ0 / 2 - 1 / 4) = γ0 - 1 / 4 := by ring
      rw [hexp] at hmul
      linarith
    have h3 : 8 * (p : ℝ) * (n : ℝ) ^ (γ0 / 2 - 1 / 4) ≤ C0 * (n : ℝ) ^ (γ0 / 2 - 1 / 4) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    exact le_trans hwe_le_C (le_trans h3 h2)
  have hwe_lt_half : w * e ≤ 1 / 3 := by
    have hpow_le1 : (n : ℝ) ^ (γ0 - 1 / 4) ≤ 1 := by
      calc (n : ℝ) ^ (γ0 - 1 / 4) ≤ (n : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hγ0_le_q])
        _ = 1 := Real.rpow_zero _
    linarith only [hwe_le_third, hpow_le1]
  have hkap := kappa_le_of_orthogonal_rounding hn1 M X hMTM hXsign w e hw_pos he_nn
    (by linarith only [hwe_lt_half]) hX_err
  have hfrac : (1 + w * e) / (1 - w * e) ≤ 1 + 3 * (w * e) := by
    have hden : 0 < 1 - w * e := by linarith only [hwe_lt_half]
    rw [div_le_iff₀ hden]
    have hwe_nn : 0 ≤ w * e := mul_nonneg (le_of_lt hw_pos) he_nn
    have hquad : 0 ≤ (w * e) * (1 - 3 * (w * e)) :=
      mul_nonneg hwe_nn (by linarith only [hwe_lt_half])
    have hid : (1 + 3 * (w * e)) * (1 - w * e) - (1 + w * e) = (w * e) * (1 - 3 * (w * e)) := by ring
    linarith only [hquad, hid]
  have hmon : (n : ℝ) ^ (γ0 - 1 / 4) ≤ (n : ℝ) ^ (γ - 1 / 4) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hγ0_le_γ])
  linarith only [hkap, hfrac, hwe_le_third, hmon]

theorem C23b_ge_quarter : (1 : ℝ) / 4 ≤ Constant23b.C23b := by
  unfold Constant23b.C23b
  refine le_csSup C23b_bddAbove ?_
  let f : ℕ → ℝ := fun n => (n : ℝ) ^ ((1 : ℝ) / 4) * (kappa n - 1)
  refine ⟨f, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨N, hN⟩ := kappa_eventually_le_quarter δ hδ
    refine ⟨max N 1, ?_⟩
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hk_ge1 : 1 ≤ kappa n := kappa_ge_one n hn1
    have hk_le := hN n (by omega)
    have hf_nn : 0 ≤ f n := mul_nonneg (by positivity) (by linarith)
    rw [abs_of_nonneg hf_nn]
    calc f n = (n : ℝ) ^ ((1 : ℝ) / 4) * (kappa n - 1) := rfl
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (δ - 1 / 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (n : ℝ) ^ ((1 : ℝ) / 4 + (δ - 1 / 4)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ δ := by congr 1; ring
  · intro n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpow_ne : (n : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
    dsimp only [f]
    field_simp [hpow_ne]
    ring

theorem C23b_gt_5_div_23 : (5 : ℝ) / 23 < Constant23b.C23b := by
  linarith [C23b_ge_quarter]

theorem C23b_le_half : Constant23b.C23b ≤ 1 / 2 := by
  unfold Constant23b.C23b
  have hne : {α : ℝ | ∃ f : ℕ → ℝ, IsSubpolynomial f ∧
      ∀ n : ℕ, 1 ≤ n → kappa n = 1 + f n / (n : ℝ) ^ α}.Nonempty := by
    refine ⟨1 / 4, ?_⟩
    let f : ℕ → ℝ := fun n => (n : ℝ) ^ ((1 : ℝ) / 4) * (kappa n - 1)
    refine ⟨f, ?_, ?_⟩
    · intro δ hδ
      obtain ⟨N, hN⟩ := kappa_eventually_le_quarter δ hδ
      refine ⟨max N 1, ?_⟩
      intro n hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hk_ge1 : 1 ≤ kappa n := kappa_ge_one n hn1
      have hk_le := hN n (by omega)
      have hf_nn : 0 ≤ f n := mul_nonneg (by positivity) (by linarith)
      rw [abs_of_nonneg hf_nn]
      calc f n = (n : ℝ) ^ ((1 : ℝ) / 4) * (kappa n - 1) := rfl
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (δ - 1 / 4) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (n : ℝ) ^ ((1 : ℝ) / 4 + (δ - 1 / 4)) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ δ := by congr 1; ring
    · intro n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hpow_ne : (n : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
      dsimp only [f]
      field_simp [hpow_ne]
      ring
  exact csSup_le hne fun _ hα => alpha_le_half_of_mem hα

end HadamardCond
