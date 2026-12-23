module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import HadamardCond.Statement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HadamardCond

open Matrix Constant23b

lemma vecNormSq_eq_dot (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∑ i : Fin n, (A *ᵥ v) i ^ 2 = dotProduct v ((Aᴴ * A) *ᵥ v) := by
  have h1 : dotProduct v ((Aᴴ * A) *ᵥ v) = dotProduct (A *ᵥ v) (A *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
    simp [dotProduct]
  rw [h1]
  simp only [dotProduct, sq]

lemma eigenvector_normSq_eq_one {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.IsHermitian) (i : Fin n) :
    ∑ k : Fin n, (hG.eigenvectorBasis i k) ^ 2 = 1 := by
  have hnorm : ‖hG.eigenvectorBasis i‖ = 1 := hG.eigenvectorBasis.orthonormal.1 i
  have hsq : ‖hG.eigenvectorBasis i‖ ^ 2 = ∑ k : Fin n, ‖hG.eigenvectorBasis i k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [hnorm, one_pow] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq.symm

lemma eigenvalue_eq_vecNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i =
      ∑ k : Fin n, (A *ᵥ ⇑((Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorBasis i)) k ^ 2 := by
  set hG := Matrix.isHermitian_conjTranspose_mul_self A
  rw [vecNormSq_eq_dot, hG.mulVec_eigenvectorBasis i]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  have hfac : ∑ k : Fin n, hG.eigenvectorBasis i k * (hG.eigenvalues i * hG.eigenvectorBasis i k) =
      hG.eigenvalues i * ∑ k : Fin n, (hG.eigenvectorBasis i k) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfac, eigenvector_normSq_eq_one hG i, mul_one]

lemma sigmaMin_nonneg (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ sigmaMin n hn A :=
  Real.sqrt_nonneg _

lemma sigmaMax_nonneg (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ sigmaMax n hn A :=
  Real.sqrt_nonneg _

lemma sigmaMin_le_sigmaMax (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    sigmaMin n hn A ≤ sigmaMax n hn A := by
  unfold sigmaMin sigmaMax
  refine Real.sqrt_le_sqrt ?_
  have hi : (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) :=
    Finset.mem_univ _
  exact le_trans (Finset.inf'_le _ hi) (Finset.le_sup' _ hi)

lemma eigenvalue_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 ≤ (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i := by
  rw [eigenvalue_eq_vecNormSq A i]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

lemma eigenvalue_le_sigmaMax_sq (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i ≤ (sigmaMax n hn A) ^ 2 := by
  unfold sigmaMax
  have hle : (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i ≤
      Finset.univ.sup' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
        (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues :=
    Finset.le_sup' _ (Finset.mem_univ i)
  have hnn : 0 ≤ Finset.univ.sup' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
      (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues :=
    le_trans (eigenvalue_nonneg A i) hle
  rwa [Real.sq_sqrt hnn]

lemma sigmaMin_sq_le_eigenvalue (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (sigmaMin n hn A) ^ 2 ≤ (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i := by
  unfold sigmaMin
  have hle : Finset.univ.inf' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
        (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues ≤
      (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have hnn : 0 ≤ Finset.univ.inf' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
      (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues :=
    Finset.le_inf' _ _ fun j _ => eigenvalue_nonneg A j
  rwa [Real.sq_sqrt hnn]

lemma sigmaMin_ge_of_lower_bound (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (L : ℝ) (hL : 0 ≤ L)
    (hbound : ∀ v : Fin n → ℝ, L ^ 2 * ∑ k : Fin n, (v k) ^ 2 ≤ ∑ k : Fin n, (A *ᵥ v) k ^ 2) :
    L ≤ sigmaMin n hn A := by
  unfold sigmaMin
  rw [← Real.sqrt_sq hL]
  refine Real.sqrt_le_sqrt ?_
  refine Finset.le_inf' _ _ fun i _ => ?_
  rw [eigenvalue_eq_vecNormSq A i]
  have hb := hbound ⇑((Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorBasis i)
  rw [eigenvector_normSq_eq_one (Matrix.isHermitian_conjTranspose_mul_self A) i, mul_one] at hb
  exact hb

lemma sigmaMax_le_of_upper_bound (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (U : ℝ) (hU : 0 ≤ U)
    (hbound : ∀ v : Fin n → ℝ, ∑ k : Fin n, (A *ᵥ v) k ^ 2 ≤ U ^ 2 * ∑ k : Fin n, (v k) ^ 2) :
    sigmaMax n hn A ≤ U := by
  unfold sigmaMax
  rw [← Real.sqrt_sq hU]
  refine Real.sqrt_le_sqrt ?_
  refine Finset.sup'_le _ _ fun i _ => ?_
  rw [eigenvalue_eq_vecNormSq A i]
  have hb := hbound ⇑((Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorBasis i)
  rw [eigenvector_normSq_eq_one (Matrix.isHermitian_conjTranspose_mul_self A) i, mul_one] at hb
  exact hb

lemma vecNormSq_le_sigmaMax_sq (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∑ k : Fin n, (A *ᵥ v) k ^ 2 ≤ (sigmaMax n hn A) ^ 2 * ∑ k : Fin n, (v k) ^ 2 := by
  set hG := Matrix.isHermitian_conjTranspose_mul_self A
  set b := hG.eigenvectorBasis
  let x : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm v
  have hx_repr : x = ∑ i : Fin n, inner ℝ (b i) x • b i := (b.sum_repr' x).symm
  have hx_norm : ∑ k : Fin n, (v k) ^ 2 = ∑ i : Fin n, (inner ℝ (b i) x) ^ 2 := by
    have h1 : ‖x‖ ^ 2 = ∑ k : Fin n, (v k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x, Real.norm_eq_abs, sq_abs]
    have h2 : ‖x‖ ^ 2 = ∑ i : Fin n, (inner ℝ (b i) x) ^ 2 := by
      have hparseval := b.sum_sq_norm_inner_right x
      simpa [Real.norm_eq_abs, sq_abs] using hparseval.symm
    exact h1.symm.trans h2
  have hGx : (Aᴴ * A) *ᵥ v = ∑ i : Fin n, (hG.eigenvalues i * inner ℝ (b i) x) • ⇑(b i) := by
    have hv : v = ∑ i : Fin n, inner ℝ (b i) x • ⇑(b i) := by
      ext k
      have := congrArg (fun y : EuclideanSpace ℝ (Fin n) => y k) hx_repr
      simpa [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [hv, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hG.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
  have hdot : dotProduct v ((Aᴴ * A) *ᵥ v) = ∑ i : Fin n, hG.eigenvalues i * (inner ℝ (b i) x) ^ 2 := by
    rw [hGx, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    have hinner : dotProduct v ⇑(b i) = inner ℝ (b i) x := by
      simp only [dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
      rfl
    rw [hinner]
    ring
  rw [vecNormSq_eq_dot, hdot, hx_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (eigenvalue_le_sigmaMax_sq n hn A i) (sq_nonneg _)

lemma trace_pow_eq_sum_eigenvalues_pow {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.IsHermitian) (p : ℕ) :
    (G ^ p).trace = ∑ i : Fin n, (hG.eigenvalues i) ^ p := by
  have hspec := hG.spectral_theorem
  set U : Matrix (Fin n) (Fin n) ℝ := (hG.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hU_mul' : star U * U = 1 := Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hspec' : G = U * Matrix.diagonal hG.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hspec
  have hpow : ∀ k : ℕ, G ^ k = U * Matrix.diagonal (fun i => (hG.eigenvalues i) ^ k) * star U := by
    intro k
    induction k with
    | zero =>
      simp [hU_mul]
    | succ k ih =>
      rw [pow_succ, ih]
      conv_lhs => rhs; rw [hspec']
      have hassoc :
          U * Matrix.diagonal (fun i => hG.eigenvalues i ^ k) * star U *
              (U * Matrix.diagonal hG.eigenvalues * star U) =
            U * (Matrix.diagonal (fun i => hG.eigenvalues i ^ k) * (star U * U) *
              Matrix.diagonal hG.eigenvalues) * star U := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hU_mul', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      rfl
  rw [hpow p, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]

lemma sigmaMax_pow_le_trace_pow (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (p : ℕ) :
    (sigmaMax n hn A) ^ (2 * p) ≤ ((Aᴴ * A) ^ p).trace := by
  set hG := Matrix.isHermitian_conjTranspose_mul_self A
  rw [trace_pow_eq_sum_eigenvalues_pow hG p]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup'
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
    hG.eigenvalues
  have hnn : 0 ≤ hG.eigenvalues i₀ := eigenvalue_nonneg A i₀
  have hsq : (sigmaMax n hn A) ^ 2 = hG.eigenvalues i₀ := by
    unfold sigmaMax
    rw [hi₀, Real.sq_sqrt hnn]
  rw [pow_mul, hsq]
  exact Finset.single_le_sum (f := fun i => hG.eigenvalues i ^ p)
    (fun i _ => pow_nonneg (eigenvalue_nonneg A i) p) (Finset.mem_univ i₀)

def triSignMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i.1 ≤ j.1 then 1 else -1

lemma triSignMatrix_isSign (n : ℕ) : isSignMatrix n (triSignMatrix n) := by
  intro i j
  by_cases h : i.1 ≤ j.1
  · left; simp only [triSignMatrix, Matrix.of_apply, h, ↓reduceIte]
  · right; simp only [triSignMatrix, Matrix.of_apply, h, ↓reduceIte]

lemma triSignMatrix_sigmaMin_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < sigmaMin n hn (triSignMatrix n) := by
  set A := triSignMatrix n
  set hG := Matrix.isHermitian_conjTranspose_mul_self A
  have hpos_ev : ∀ i : Fin n, 0 < hG.eigenvalues i := by
    intro i
    rw [eigenvalue_eq_vecNormSq A i]
    set v := ⇑(hG.eigenvectorBasis i)
    have hnn : ∀ k : Fin n, 0 ≤ (A *ᵥ v) k ^ 2 := fun k => sq_nonneg _
    by_contra hle
    push Not at hle
    have hzero : ∑ k : Fin n, (A *ᵥ v) k ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun k _ => hnn k)
    have hall : ∀ k : Fin n, (A *ᵥ v) k = 0 := by
      intro k
      have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hzero k (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hk
    have hv_lt : ∀ k : Fin n, k.1 + 1 < n → v k = 0 := by
      intro k hk
      have h1 := hall k
      have h2 := hall ⟨k.1 + 1, hk⟩
      have hdiff : (A *ᵥ v) k - (A *ᵥ v) ⟨k.1 + 1, hk⟩ = 2 * v k := by
        simp only [Matrix.mulVec, dotProduct, A, triSignMatrix, Matrix.of_apply, ← Finset.sum_sub_distrib]
        have hterm : ∀ j : Fin n,
            (if k.1 ≤ j.1 then (1 : ℝ) else -1) * v j -
            (if k.1 + 1 ≤ j.1 then (1 : ℝ) else -1) * v j =
            if j = k then 2 * v k else 0 := by
          intro j
          by_cases hjk : j = k
          · subst hjk
            have h1' : j.1 ≤ j.1 := le_rfl
            have h2' : ¬ j.1 + 1 ≤ j.1 := by omega
            simp only [h1', h2', ↓reduceIte]; ring
          · have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
            by_cases hlt : j.1 < k.1
            · have ha : ¬ k.1 ≤ j.1 := by omega
              have hb : ¬ k.1 + 1 ≤ j.1 := by omega
              simp [hjk, ha, hb]
            · have ha : k.1 ≤ j.1 := by omega
              have hb : k.1 + 1 ≤ j.1 := by omega
              simp [hjk, ha, hb]
        simp_rw [hterm]
        simp
      linarith
    have hv_all : ∀ k : Fin n, v k = 0 := by
      intro k
      by_cases hk : k.1 + 1 < n
      · exact hv_lt k hk
      · have hlast : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have h0 := hall ⟨0, by omega⟩
        simp only [Matrix.mulVec, dotProduct, A, triSignMatrix, Matrix.of_apply] at h0
        have hsum : ∑ j : Fin n, (if (0 : ℕ) ≤ j.1 then (1 : ℝ) else -1) * v j = v k := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            have hjlt : j.1 + 1 < n := by
              have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
              have : k.1 = n - 1 := congrArg Fin.val hlast
              omega
            rw [hv_lt j hjlt, mul_zero]
          · intro hk'; exact absurd (Finset.mem_univ k) hk'
        linarith
    have hnorm := eigenvector_normSq_eq_one hG i
    have hnorm0 : ∑ k : Fin n, (v k) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hv_all k]; ring
    linarith
  unfold sigmaMin
  refine Real.sqrt_pos.mpr ?_
  exact (Finset.lt_inf'_iff _).mpr fun i _ => hpos_ev i

lemma condNumber_ge_one (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (1 : ENNReal) ≤ condNumber n hn A := by
  unfold condNumber
  split_ifs with h0
  · exact le_top
  · have hpos : 0 < sigmaMin n hn A :=
      lt_of_le_of_ne (sigmaMin_nonneg n hn A) (Ne.symm h0)
    have hge : 1 ≤ sigmaMax n hn A / sigmaMin n hn A :=
      (one_le_div hpos).mpr (sigmaMin_le_sigmaMax n hn A)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hge

lemma kappa_sInf_ne_top (n : ℕ) (hn : 1 ≤ n) :
    sInf {r : ENNReal | ∃ A : Matrix (Fin n) (Fin n) ℝ,
      isSignMatrix n A ∧ r = condNumber n hn A} ≠ ⊤ := by
  have hmem : condNumber n hn (triSignMatrix n) ∈
      {r : ENNReal | ∃ A : Matrix (Fin n) (Fin n) ℝ,
        isSignMatrix n A ∧ r = condNumber n hn A} :=
    ⟨triSignMatrix n, triSignMatrix_isSign n, rfl⟩
  have hle : sInf {r : ENNReal | ∃ A : Matrix (Fin n) (Fin n) ℝ,
      isSignMatrix n A ∧ r = condNumber n hn A} ≤ condNumber n hn (triSignMatrix n) :=
    sInf_le hmem
  have hne : condNumber n hn (triSignMatrix n) ≠ ⊤ := by
    unfold condNumber
    have hpos := triSignMatrix_sigmaMin_pos n hn
    simp [ne_of_gt hpos]
  exact ne_top_of_le_ne_top hne hle

lemma kappa_ge_one (n : ℕ) (hn : 1 ≤ n) : 1 ≤ kappa n := by
  unfold kappa
  simp only [hn, ↓reduceDIte]
  have hle : (1 : ENNReal) ≤ sInf {r : ENNReal | ∃ A : Matrix (Fin n) (Fin n) ℝ,
      isSignMatrix n A ∧ r = condNumber n hn A} := by
    refine le_sInf ?_
    rintro r ⟨A, _, rfl⟩
    exact condNumber_ge_one n hn A
  rw [← ENNReal.ofReal_one] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal (kappa_sInf_ne_top n hn)).mp hle

lemma kappa_le_of_sign_matrix (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : isSignMatrix n A) (L U : ℝ) (hL : 0 < L) (hmin : L ≤ sigmaMin n hn A)
    (hmax : sigmaMax n hn A ≤ U) :
    kappa n ≤ U / L := by
  unfold kappa
  simp only [hn, ↓reduceDIte]
  have hsmin_pos : 0 < sigmaMin n hn A := lt_of_lt_of_le hL hmin
  have hdiv : sigmaMax n hn A / sigmaMin n hn A ≤ U / L := by
    have hU : 0 ≤ U := le_trans (sigmaMax_nonneg n hn A) hmax
    exact div_le_div₀ hU hmax hL hmin
  have hcond : condNumber n hn A ≤ ENNReal.ofReal (U / L) := by
    unfold condNumber
    simp only [ne_of_gt hsmin_pos, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal hdiv
  have hsInf_le : sInf {r : ENNReal | ∃ B : Matrix (Fin n) (Fin n) ℝ,
      isSignMatrix n B ∧ r = condNumber n hn B} ≤ ENNReal.ofReal (U / L) :=
    le_trans (sInf_le ⟨A, hA, rfl⟩) hcond
  have hUL_nn : 0 ≤ U / L := div_nonneg (le_trans (sigmaMax_nonneg n hn A) hmax) (le_of_lt hL)
  exact ENNReal.toReal_le_of_le_ofReal hUL_nn hsInf_le

lemma condNumber_odd_lower (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : isSignMatrix n A) :
    ENNReal.ofReal (1 + 1 / (2 * Real.sqrt (n : ℝ))) ≤ condNumber n (by omega) A := by
  have hn1 : 1 ≤ n := by omega
  unfold condNumber
  split_ifs with h0
  · exact le_top
  · apply ENNReal.ofReal_le_ofReal
    set G := Aᴴ * A
    set hG := Matrix.isHermitian_conjTranspose_mul_self A
    set lam := hG.eigenvalues
    have hdiag : ∀ i : Fin n, G i i = (n : ℝ) := by
      intro i
      simp only [G, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
      have hsq : ∀ k : Fin n, A k i * A k i = 1 := fun k => by
        rcases hA k i with h | h <;> simp [h]
      simp [hsq]
    have hoff : ∀ i j : Fin n, i ≠ j → 1 ≤ (G i j) ^ 2 := by
      intro i j _
      have hint : ∃ m : ℤ, G i j = (m : ℝ) ∧ Odd m := by
        have hrec : ∀ s : Finset (Fin n),
            ∃ m : ℤ, (∑ k ∈ s, A k i * A k j) = (m : ℝ) ∧ (m % 2 = (s.card : ℤ) % 2) := by
          intro s
          induction s using Finset.induction_on with
          | empty => exact ⟨0, by simp, by simp⟩
          | insert a s ha ih =>
            obtain ⟨m, hm, hmod⟩ := ih
            have hprod : A a i * A a j = 1 ∨ A a i * A a j = -1 := by
              rcases hA a i with h1 | h1 <;> rcases hA a j with h2 | h2 <;> simp [h1, h2]
            rcases hprod with hp | hp
            · refine ⟨m + 1, ?_, ?_⟩
              · rw [Finset.sum_insert ha, hp, hm]; push_cast; ring
              · rw [Finset.card_insert_of_notMem ha]; push_cast; omega
            · refine ⟨m - 1, ?_, ?_⟩
              · rw [Finset.sum_insert ha, hp, hm]; push_cast; ring
              · rw [Finset.card_insert_of_notMem ha]; push_cast; omega
        obtain ⟨m, hm, hmod⟩ := hrec Finset.univ
        refine ⟨m, ?_, ?_⟩
        · simpa [G, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial] using hm
        · rw [Finset.card_univ, Fintype.card_fin] at hmod
          obtain ⟨r, hr⟩ := hodd
          refine ⟨(m - 1) / 2, ?_⟩
          omega
      obtain ⟨m, hm, hm_odd⟩ := hint
      have hm_ne : m ≠ 0 := by
        rintro rfl
        obtain ⟨r, hr⟩ := hm_odd
        omega
      have hm_sq : (1 : ℤ) ≤ m ^ 2 := by
        have : 1 ≤ m ∨ m ≤ -1 := by omega
        rcases this with h | h <;> nlinarith
      rw [hm]
      exact_mod_cast hm_sq
    have htr1 : ∑ k : Fin n, lam k = (n : ℝ) ^ 2 := by
      have h1 : G.trace = ∑ k : Fin n, lam k := hG.trace_eq_sum_eigenvalues
      have h2 : G.trace = (n : ℝ) ^ 2 := by
        simp [Matrix.trace, Matrix.diag, hdiag, sq]
      exact h1.symm.trans h2
    have htr2 : ∑ k : Fin n, (lam k) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (G i j) ^ 2 := by
      have h1 : (G ^ 2).trace = ∑ k : Fin n, (lam k) ^ 2 := trace_pow_eq_sum_eigenvalues_pow hG 2
      have h2 : (G ^ 2).trace = ∑ i : Fin n, ∑ j : Fin n, (G i j) ^ 2 := by
        rw [sq]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hsym : G j i = G i j := by
          have := congrArg (fun M => M j i) hG.eq
          simpa [G, Matrix.conjTranspose_apply, star_trivial] using this.symm
        rw [hsym, sq]
      exact h1.symm.trans h2
    have hvar : (n : ℝ) * ((n : ℝ) - 1) ≤ ∑ k : Fin n, (lam k - (n : ℝ)) ^ 2 := by
      have hexp : ∑ k : Fin n, (lam k - (n : ℝ)) ^ 2 = (∑ k : Fin n, (lam k) ^ 2) - (n : ℝ) ^ 3 := by
        have h1 : ∑ k : Fin n, (lam k - (n : ℝ)) ^ 2 =
            (∑ k : Fin n, (lam k) ^ 2) - (∑ k : Fin n, 2 * lam k * (n : ℝ)) +
              ∑ _k : Fin n, (n : ℝ) ^ 2 := by
          simp_rw [sub_sq]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h2 : ∑ k : Fin n, 2 * lam k * (n : ℝ) = 2 * (n : ℝ) * ∑ k : Fin n, lam k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, h2, htr1]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hGsum : (n : ℝ) ^ 3 + (n : ℝ) * ((n : ℝ) - 1) ≤ ∑ i : Fin n, ∑ j : Fin n, (G i j) ^ 2 := by
        have hsplit : ∀ i : Fin n,
            (n : ℝ) ^ 2 + ((n : ℝ) - 1) ≤ ∑ j : Fin n, (G i j) ^ 2 := by
          intro i
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
          have herase : ((n : ℝ) - 1) ≤ ∑ j ∈ Finset.univ.erase i, (G i j) ^ 2 := by
            have hle : ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) ≤
                ∑ j ∈ Finset.univ.erase i, (G i j) ^ 2 :=
              Finset.sum_le_sum fun j hj => hoff i j (Finset.ne_of_mem_erase hj).symm
            have hcard : ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) = (n : ℝ) - 1 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
                Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            linarith
          linarith
        calc (n : ℝ) ^ 3 + (n : ℝ) * ((n : ℝ) - 1)
            = ∑ _i : Fin n, ((n : ℝ) ^ 2 + ((n : ℝ) - 1)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, (G i j) ^ 2 := Finset.sum_le_sum fun i _ => hsplit i
      linarith
    set M := (sigmaMax n hn1 A) ^ 2
    set m := (sigmaMin n hn1 A) ^ 2
    have hbd : ∑ k : Fin n, (lam k - (n : ℝ)) ^ 2 ≤ (n : ℝ) * ((M - (n : ℝ)) * ((n : ℝ) - m)) := by
      have hnonneg : 0 ≤ ∑ k : Fin n, (M - lam k) * (lam k - m) := by
        refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ ?_
        · linarith [eigenvalue_le_sigmaMax_sq n hn1 A k]
        · linarith [sigmaMin_sq_le_eigenvalue n hn1 A k]
      have hid : ∑ k : Fin n, (M - lam k) * (lam k - m) =
          (n : ℝ) * ((M - (n : ℝ)) * ((n : ℝ) - m)) - ∑ k : Fin n, (lam k - (n : ℝ)) ^ 2 := by
        have hstep : ∀ k : Fin n,
            (M - lam k) * (lam k - m) + (lam k - (n : ℝ)) ^ 2 =
              (M - (n : ℝ)) * ((n : ℝ) - m) + (M + m - 2 * (n : ℝ)) * (lam k - (n : ℝ)) := by
          intro k; ring
        have hsum1 : ∑ k : Fin n, ((M - lam k) * (lam k - m) + (lam k - (n : ℝ)) ^ 2) =
            ∑ k : Fin n, ((M - (n : ℝ)) * ((n : ℝ) - m) +
              (M + m - 2 * (n : ℝ)) * (lam k - (n : ℝ))) :=
          Finset.sum_congr rfl fun k _ => hstep k
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum1
        have hcent : ∑ k : Fin n, (lam k - (n : ℝ)) = 0 := by
          rw [Finset.sum_sub_distrib, htr1]
          simp [sq]
        have hzero2 : ∑ k : Fin n, (M + m - 2 * (n : ℝ)) * (lam k - (n : ℝ)) = 0 := by
          rw [← Finset.mul_sum, hcent, mul_zero]
        rw [hzero2, add_zero] at hsum1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum1
        linarith
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hprod : (n : ℝ) - 1 ≤ (M - (n : ℝ)) * ((n : ℝ) - m) := by nlinarith
    have hm_pos : 0 < m := by
      have hsmin : 0 < sigmaMin n hn1 A := lt_of_le_of_ne (sigmaMin_nonneg n hn1 A) (Ne.symm h0)
      positivity
    have hM_ge : (n : ℝ) ≤ M := by
      by_contra hlt
      push Not at hlt
      have hsum_lt : ∑ k : Fin n, lam k < (n : ℝ) ^ 2 := by
        calc ∑ k : Fin n, lam k ≤ ∑ _k : Fin n, M :=
              Finset.sum_le_sum fun k _ => eigenvalue_le_sigmaMax_sq n hn1 A k
          _ = (n : ℝ) * M := by simp
          _ < (n : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_left hlt hn_pos
          _ = (n : ℝ) ^ 2 := by ring
      linarith
    have hm_le : m ≤ (n : ℝ) := by
      by_contra hgt
      push Not at hgt
      have hsum_gt : (n : ℝ) ^ 2 < ∑ k : Fin n, lam k := by
        calc (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) := by ring
          _ < (n : ℝ) * m := mul_lt_mul_of_pos_left hgt hn_pos
          _ = ∑ _k : Fin n, m := by simp
          _ ≤ ∑ k : Fin n, lam k :=
              Finset.sum_le_sum fun k _ => sigmaMin_sq_le_eigenvalue n hn1 A k
      linarith
    have hMm_sq : 4 * ((n : ℝ) - 1) ≤ (M - m) ^ 2 := by
      have : (M - m) ^ 2 - 4 * ((M - (n : ℝ)) * ((n : ℝ) - m)) = ((M - (n : ℝ)) - ((n : ℝ) - m)) ^ 2 := by
        ring
      nlinarith [sq_nonneg ((M - (n : ℝ)) - ((n : ℝ) - m))]
    have hMm_ge : 2 * Real.sqrt ((n : ℝ) - 1) ≤ M - m := by
      have hnn1 : 0 ≤ 2 * Real.sqrt ((n : ℝ) - 1) := by positivity
      have hnn2 : 0 ≤ M - m := by linarith
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) - 1 by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith)]
    have hratio : 1 + 2 * Real.sqrt ((n : ℝ) - 1) / (n : ℝ) ≤ M / m := by
      rw [le_div_iff₀ hm_pos]
      have h1 : 2 * Real.sqrt ((n : ℝ) - 1) * m ≤ (M - m) * (n : ℝ) := by
        calc 2 * Real.sqrt ((n : ℝ) - 1) * m ≤ 2 * Real.sqrt ((n : ℝ) - 1) * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hm_le (by positivity)
          _ ≤ (M - m) * (n : ℝ) := mul_le_mul_of_nonneg_right hMm_ge (le_of_lt hn_pos)
      have h2 : (1 + 2 * Real.sqrt ((n : ℝ) - 1) / (n : ℝ)) * m =
          m + (2 * Real.sqrt ((n : ℝ) - 1) * m) / (n : ℝ) := by ring
      rw [h2]
      have h3 : (2 * Real.sqrt ((n : ℝ) - 1) * m) / (n : ℝ) ≤ M - m := by
        rw [div_le_iff₀ hn_pos]; exact h1
      linarith
    have hsrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq_bound : (1 + 1 / (2 * Real.sqrt (n : ℝ))) ^ 2 ≤ M / m := by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hcmp : 1 / Real.sqrt (n : ℝ) + 1 / (4 * (n : ℝ)) ≤ 2 * Real.sqrt ((n : ℝ) - 1) / (n : ℝ) := by
        have h14 : 1 / (4 * (n : ℝ)) ≤ 1 / (4 * Real.sqrt (n : ℝ)) := by
          have hge1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
            have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
              rw [Real.le_sqrt (by positivity) (by positivity)]; linarith
            nlinarith [Real.sq_sqrt (le_of_lt hn_pos)]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have h54 : 5 / (4 * Real.sqrt (n : ℝ)) ≤ 2 * Real.sqrt ((n : ℝ) - 1) / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hn_pos]
          have hsq5 : (5 * (n : ℝ)) ^ 2 ≤ (2 * Real.sqrt ((n : ℝ) - 1) * (4 * Real.sqrt (n : ℝ))) ^ 2 := by
            have hR : (2 * Real.sqrt ((n : ℝ) - 1) * (4 * Real.sqrt (n : ℝ))) ^ 2 =
                64 * ((n : ℝ) - 1) * (n : ℝ) := by
              have : (2 * Real.sqrt ((n : ℝ) - 1) * (4 * Real.sqrt (n : ℝ))) ^ 2 =
                  64 * (Real.sqrt ((n : ℝ) - 1)) ^ 2 * (Real.sqrt (n : ℝ)) ^ 2 := by ring
              rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt (le_of_lt hn_pos)]
            rw [hR]; nlinarith
          nlinarith [show (0 : ℝ) ≤ 5 * (n : ℝ) by positivity,
            show (0 : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) - 1) * (4 * Real.sqrt (n : ℝ)) by positivity]
        have h54_eq : 1 / Real.sqrt (n : ℝ) + 1 / (4 * Real.sqrt (n : ℝ)) = 5 / (4 * Real.sqrt (n : ℝ)) := by
          ring
        linarith
      have hsq_exp : (1 + 1 / (2 * Real.sqrt (n : ℝ))) ^ 2 =
          1 + 1 / Real.sqrt (n : ℝ) + 1 / (4 * (n : ℝ)) := by
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
        field_simp [ne_of_gt hsrt_pos, ne_of_gt hn_pos]
        nlinarith [hsqn]
      linarith
    have hratio_sq : (sigmaMax n hn1 A / sigmaMin n hn1 A) ^ 2 = M / m := by
      rw [div_pow]
    have hnn_lhs : 0 ≤ 1 + 1 / (2 * Real.sqrt (n : ℝ)) := by positivity
    have hnn_rhs : 0 ≤ sigmaMax n hn1 A / sigmaMin n hn1 A :=
      div_nonneg (sigmaMax_nonneg n hn1 A) (sigmaMin_nonneg n hn1 A)
    nlinarith

lemma kappa_odd_lower (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    1 + 1 / (2 * Real.sqrt (n : ℝ)) ≤ kappa n := by
  have hn1 : 1 ≤ n := by omega
  unfold kappa
  simp only [hn1, ↓reduceDIte]
  have hle : ENNReal.ofReal (1 + 1 / (2 * Real.sqrt (n : ℝ))) ≤
      sInf {r : ENNReal | ∃ A : Matrix (Fin n) (Fin n) ℝ,
        isSignMatrix n A ∧ r = condNumber n hn1 A} := by
    refine le_sInf ?_
    rintro r ⟨A, hA, rfl⟩
    exact condNumber_odd_lower n hn hodd A hA
  exact (ENNReal.ofReal_le_iff_le_toReal (kappa_sInf_ne_top n hn1)).mp hle

lemma alpha_le_half_of_mem {α : ℝ}
    (hα : ∃ f : ℕ → ℝ, IsSubpolynomial f ∧
      ∀ n : ℕ, 1 ≤ n → kappa n = 1 + f n / (n : ℝ) ^ α) :
    α ≤ 1 / 2 := by
  obtain ⟨f, hf_sub, hf_eq⟩ := hα
  by_contra hgt
  push Not at hgt
  set δ : ℝ := (α - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨N, hN⟩ := hf_sub δ hδ
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) ^ (1 / δ))
  let k : ℕ := max (max N 3) (M + 1)
  let n : ℕ := 2 * k + 1
  have hn3 : 3 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnN : N ≤ n := by omega
  have hodd : Odd n := ⟨k, rfl⟩
  have hlow := kappa_odd_lower n hn3 hodd
  have heq := hf_eq n hn1
  have hfn : |f n| ≤ (n : ℝ) ^ δ := hN n hnN
  have hfn' : f n ≤ (n : ℝ) ^ δ := le_trans (le_abs_self _) hfn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
  have hbound : 1 / (2 * Real.sqrt (n : ℝ)) ≤ (n : ℝ) ^ δ / (n : ℝ) ^ α := by
    have : 1 / (2 * Real.sqrt (n : ℝ)) ≤ f n / (n : ℝ) ^ α := by linarith
    exact le_trans this (div_le_div_of_nonneg_right hfn' (le_of_lt hpow_pos))
  have h2_lt : (2 : ℝ) < (n : ℝ) ^ δ := by
    have hM_lt : (2 : ℝ) ^ (1 / δ) < (n : ℝ) := by
      have : (M : ℝ) < (n : ℝ) := by exact_mod_cast (show M < n by omega)
      linarith
    have hpow := Real.rpow_lt_rpow (by positivity) hM_lt hδ
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hδ), Real.rpow_one] at hpow
    exact hpow
  have hsqrt_eq : Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (n : ℝ)
  have hcomb : (n : ℝ) ^ α = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ * (n : ℝ) ^ δ := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1
    simp only [δ]
    ring
  rw [hsqrt_eq, hcomb] at hbound
  have hs1 : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hs2 : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_pos _
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hbound
  have hcancel : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ * (n : ℝ) ^ δ ≤
      (n : ℝ) ^ δ * (2 * (n : ℝ) ^ ((1 : ℝ) / 2)) := by linarith
  have hle2 : (n : ℝ) ^ δ ≤ 2 := by
    have hfac : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ δ := mul_pos hs1 hs2
    nlinarith
  linarith

lemma C23b_bddAbove :
    BddAbove {α : ℝ | ∃ f : ℕ → ℝ, IsSubpolynomial f ∧
      ∀ n : ℕ, 1 ≤ n → kappa n = 1 + f n / (n : ℝ) ^ α} :=
  ⟨1 / 2, fun _ hα => alpha_le_half_of_mem hα⟩

end HadamardCond
