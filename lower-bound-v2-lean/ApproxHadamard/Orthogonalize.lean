module

public import ApproxHadamard.GolayHadamard
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


namespace ApproxHadamard.Orthogonalize

open scoped Matrix
open ApproxHadamard.GolayHadamard

public def vNormSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * x i

public theorem vNormSq_def {n : ℕ} (x : Fin n → ℝ) :
    vNormSq x = ∑ i : Fin n, x i * x i := by rfl

public theorem vNormSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ vNormSq x := by
  rw [vNormSq_def]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

public theorem vNormSq_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) : vNormSq x = 0 ↔ x = 0 := by
  rw [vNormSq_def]
  constructor
  · intro h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i))).mp h
    ext i
    exact mul_self_eq_zero.mp (h0 i (Finset.mem_univ i))
  · intro h; subst h; simp

public theorem abs_dot_le_sqrt_mul_sqrt {n : ℕ} (u v : Fin n → ℝ) :
    |∑ i : Fin n, u i * v i| ≤ Real.sqrt (vNormSq u) * Real.sqrt (vNormSq v) := by
  have hsq : (∑ i : Fin n, u i * v i) ^ 2 ≤ vNormSq u * vNormSq v := by
    rw [vNormSq_def, vNormSq_def]
    have hdiff : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hid : ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 =
        2 * ((∑ i : Fin n, u i * u i) * (∑ j : Fin n, v j * v j) -
          (∑ i : Fin n, u i * v i) ^ 2) := by
      have h1 : ∀ i j : Fin n, (u i * v j - u j * v i) ^ 2 =
          (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i) -
          2 * ((u i * v i) * (u j * v j)) := fun i j => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.mul_sum]
      rw [sq]
      ring
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt (vNormSq u) * Real.sqrt (vNormSq v) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (vNormSq_nonneg u)]
  exact Real.sqrt_le_sqrt hsq

public theorem sqrt_vNormSq_add_le {n : ℕ} (u v : Fin n → ℝ) :
    Real.sqrt (vNormSq (u + v)) ≤ Real.sqrt (vNormSq u) + Real.sqrt (vNormSq v) := by
  have h1 : vNormSq (u + v) = vNormSq u + 2 * (∑ i : Fin n, u i * v i) + vNormSq v := by
    simp only [vNormSq_def, Pi.add_apply]
    have hpt : ∀ i : Fin n, (u i + v i) * (u i + v i) = u i * u i + 2 * (u i * v i) + v i * v i :=
      fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs := le_trans (le_abs_self _) (abs_dot_le_sqrt_mul_sqrt u v)
  have hsq : vNormSq (u + v) ≤ (Real.sqrt (vNormSq u) + Real.sqrt (vNormSq v)) ^ 2 := by
    rw [h1, add_sq, Real.sq_sqrt (vNormSq_nonneg u), Real.sq_sqrt (vNormSq_nonneg v)]
    linarith
  calc Real.sqrt (vNormSq (u + v))
      ≤ Real.sqrt ((Real.sqrt (vNormSq u) + Real.sqrt (vNormSq v)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (vNormSq u) + Real.sqrt (vNormSq v) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

public theorem exists_flat_orthogonal {n k : ℕ} (hn : 0 < n) (hk : k * k < n)
    (hHad : ExistsHadamard (k + n)) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ,
      M * Mᵀ = 1 ∧ Mᵀ * M = 1 ∧
      ∀ i j : Fin n,
        |M i j| ≤ (1 + (k : ℝ) / (Real.sqrt (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)))) /
          Real.sqrt (n : ℝ) := by
  rcases (ExistsHadamard_def _).mp hHad with ⟨H, hHe, hHmul⟩
  let m : ℕ := k + n
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < k + n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hkm_lt : (k : ℝ) / Real.sqrt (m : ℝ) < 1 := by
    rw [div_lt_one hsm_pos]
    have hsq : ((k : ℝ)) ^ 2 < (m : ℝ) := by
      have : k * k < k + n := by omega
      exact_mod_cast (show k ^ 2 < k + n by rw [sq]; exact this)
    calc (k : ℝ) = Real.sqrt ((k : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt (m : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hkn_lt : (k : ℝ) / Real.sqrt (n : ℝ) < 1 := by
    rw [div_lt_one hsn_pos]
    have hsq : ((k : ℝ)) ^ 2 < (n : ℝ) := by
      exact_mod_cast (show k ^ 2 < n by rw [sq]; exact hk)
    calc (k : ℝ) = Real.sqrt ((k : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  let Q : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
    Matrix.of fun i j => (H i j : ℝ) / Real.sqrt (m : ℝ)
  have hQ_abs : ∀ i j, |Q i j| = 1 / Real.sqrt (m : ℝ) := by
    intro i j
    simp only [Q, Matrix.of_apply, abs_div, abs_of_pos hsm_pos]
    rcases hHe i j with h | h <;> simp [h]
  have hQ_orth : Q * Qᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.one_apply]
    have hmul_int := congrFun (congrFun hHmul i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      Fintype.card_fin, smul_eq_mul] at hmul_int
    have hsum : ∑ t : Fin (k + n), ((H i t : ℝ) / Real.sqrt (m : ℝ)) *
        ((H j t : ℝ) / Real.sqrt (m : ℝ)) =
        ((∑ t : Fin (k + n), H i t * H j t : ℤ) : ℝ) / (m : ℝ) := by
      push_cast
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt hm_pos), div_eq_mul_inv]
    rw [hsum, hmul_int]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one, Int.cast_natCast]
      exact div_self (ne_of_gt hm_pos)
    · simp [hij]
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => Q (Fin.castAdd n i) (Fin.castAdd n j)
  let B : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun i j => Q (Fin.castAdd n i) (Fin.natAdd k j)
  let C : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j => Q (Fin.natAdd k i) (Fin.castAdd n j)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => Q (Fin.natAdd k i) (Fin.natAdd k j)
  have hBB : A * Aᵀ + B * Bᵀ = 1 := by
    ext i j
    have h := congrFun (congrFun hQ_orth (Fin.castAdd n i)) (Fin.castAdd n j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_add] at h
    have hij : Fin.castAdd n i = Fin.castAdd n j ↔ i = j := by
      constructor
      · intro he; exact Fin.ext (by simpa using congrArg Fin.val he)
      · intro he; subst he; rfl
    simpa [A, B, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      hij] using h
  have hAC : A * Cᵀ + B * Dᵀ = 0 := by
    ext i j
    have h := congrFun (congrFun hQ_orth (Fin.castAdd n i)) (Fin.natAdd k j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_add] at h
    have hne : Fin.castAdd n i ≠ Fin.natAdd k j := by
      intro he; have := congrArg Fin.val he; simp at this; omega
    simpa [A, B, C, D, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, hne] using h
  have hCA : C * Aᵀ + D * Bᵀ = 0 := by
    ext i j
    have h := congrFun (congrFun hQ_orth (Fin.natAdd k i)) (Fin.castAdd n j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_add] at h
    have hne : Fin.natAdd k i ≠ Fin.castAdd n j := by
      intro he; have := congrArg Fin.val he; simp at this; omega
    simpa [A, B, C, D, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, hne] using h
  have hDD : C * Cᵀ + D * Dᵀ = 1 := by
    ext i j
    have h := congrFun (congrFun hQ_orth (Fin.natAdd k i)) (Fin.natAdd k j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_add] at h
    have hij : Fin.natAdd k i = Fin.natAdd k j ↔ i = j := by
      constructor
      · intro he; exact Fin.ext (by have := congrArg Fin.val he; simp at this; omega)
      · intro he; subst he; rfl
    simpa [C, D, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      hij] using h
  have hA_op : ∀ x : Fin k → ℝ,
      Real.sqrt (vNormSq (A *ᵥ x)) ≤ ((k : ℝ) / Real.sqrt (m : ℝ)) * Real.sqrt (vNormSq x) := by
    intro x
    have hrow : ∀ i : Fin k, ((A *ᵥ x) i) ^ 2 ≤ ((k : ℝ) / (m : ℝ)) * vNormSq x := by
      intro i
      have hcs := abs_dot_le_sqrt_mul_sqrt (fun j => A i j) x
      have hrow_norm : vNormSq (fun j => A i j) = (k : ℝ) / (m : ℝ) := by
        simp only [vNormSq_def, A, Matrix.of_apply]
        have hterm : ∀ j : Fin k, Q (Fin.castAdd n i) (Fin.castAdd n j) *
            Q (Fin.castAdd n i) (Fin.castAdd n j) = 1 / (m : ℝ) := by
          intro j
          have ha := hQ_abs (Fin.castAdd n i) (Fin.castAdd n j)
          rw [← sq, ← sq_abs, ha, one_div, inv_pow, Real.sq_sqrt (le_of_lt hm_pos), one_div]
        simp [hterm, div_eq_mul_inv]
      have hax : (A *ᵥ x) i = ∑ j : Fin k, A i j * x j := rfl
      rw [hax, ← sq_abs]
      calc |∑ j : Fin k, A i j * x j| ^ 2
          ≤ (Real.sqrt (vNormSq (fun j => A i j)) * Real.sqrt (vNormSq x)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = ((k : ℝ) / (m : ℝ)) * vNormSq x := by
            rw [mul_pow, hrow_norm, Real.sq_sqrt (by positivity), Real.sq_sqrt (vNormSq_nonneg x)]
    have hsum : vNormSq (A *ᵥ x) ≤ (((k : ℝ) / Real.sqrt (m : ℝ)) * Real.sqrt (vNormSq x)) ^ 2 := by
      rw [vNormSq_def]
      calc ∑ i : Fin k, (A *ᵥ x) i * (A *ᵥ x) i
          = ∑ i : Fin k, ((A *ᵥ x) i) ^ 2 := by simp [sq]
        _ ≤ ∑ _i : Fin k, ((k : ℝ) / (m : ℝ)) * vNormSq x := Finset.sum_le_sum fun i _ => hrow i
        _ = (k : ℝ) * (((k : ℝ) / (m : ℝ)) * vNormSq x) := by simp
        _ = (((k : ℝ) / Real.sqrt (m : ℝ)) * Real.sqrt (vNormSq x)) ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hm_pos), Real.sq_sqrt (vNormSq_nonneg x)]
            ring
    calc Real.sqrt (vNormSq (A *ᵥ x))
        ≤ Real.sqrt ((((k : ℝ) / Real.sqrt (m : ℝ)) * Real.sqrt (vNormSq x)) ^ 2) :=
          Real.sqrt_le_sqrt hsum
      _ = ((k : ℝ) / Real.sqrt (m : ℝ)) * Real.sqrt (vNormSq x) :=
          Real.sqrt_sq (by positivity)
  have hdet_ne : (1 - A).det ≠ 0 := by
    intro h0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0 with ⟨v, hv_ne, hv_eq⟩
    have hAv : A *ᵥ v = v := by
      have : (1 - A) *ᵥ v = v - A *ᵥ v := by simp [Matrix.sub_mulVec]
      rw [this] at hv_eq
      exact (sub_eq_zero.mp hv_eq).symm
    have hpos : 0 < Real.sqrt (vNormSq v) := by
      refine Real.sqrt_pos.mpr (lt_of_le_of_ne (vNormSq_nonneg v) ?_)
      intro h; exact hv_ne ((vNormSq_eq_zero_iff v).mp h.symm)
    have hle := hA_op v
    rw [hAv] at hle
    nlinarith
  have hunit : IsUnit (1 - A).det := isUnit_iff_ne_zero.mpr hdet_ne
  let R : Matrix (Fin k) (Fin k) ℝ := (1 - A)⁻¹
  have hR_right : (1 - A) * R = 1 := Matrix.mul_nonsing_inv (1 - A) hunit
  have hR_left : R * (1 - A) = 1 := Matrix.nonsing_inv_mul (1 - A) hunit
  have hR_tr_right : Rᵀ * (1 - Aᵀ) = 1 := by
    have := congrArg Matrix.transpose hR_right
    simpa [Matrix.transpose_mul, Matrix.transpose_sub] using this
  have hR_tr_left : (1 - Aᵀ) * Rᵀ = 1 := by
    have := congrArg Matrix.transpose hR_left
    simpa [Matrix.transpose_mul, Matrix.transpose_sub] using this
  have hR_op : ∀ x : Fin k → ℝ,
      Real.sqrt (vNormSq (R *ᵥ x)) ≤ (1 - (k : ℝ) / Real.sqrt (m : ℝ))⁻¹ * Real.sqrt (vNormSq x) := by
    intro x
    let y := R *ᵥ x
    have hy_eq : y = x + A *ᵥ y := by
      have h1 : (1 - A) *ᵥ y = x := by
        simp only [y, Matrix.mulVec_mulVec, hR_right, Matrix.one_mulVec]
      have h2 : (1 - A) *ᵥ y = y - A *ᵥ y := by simp [Matrix.sub_mulVec]
      rw [h2] at h1
      exact eq_add_of_sub_eq h1
    have htri : Real.sqrt (vNormSq y) ≤ Real.sqrt (vNormSq x) + Real.sqrt (vNormSq (A *ᵥ y)) := by
      conv_lhs => rw [hy_eq]
      exact sqrt_vNormSq_add_le x (A *ᵥ y)
    have hAy := hA_op y
    have h1m : 0 < 1 - (k : ℝ) / Real.sqrt (m : ℝ) := by linarith
    have hmul : (1 - (k : ℝ) / Real.sqrt (m : ℝ)) * Real.sqrt (vNormSq y) ≤ Real.sqrt (vNormSq x) := by
      linarith
    rw [inv_mul_eq_div, le_div_iff₀' h1m]
    exact hmul
  let M : Matrix (Fin n) (Fin n) ℝ := D + C * R * B
  have hM_orth : M * Mᵀ = 1 := by
    have hDD' : D * Dᵀ = 1 - C * Cᵀ := eq_sub_of_add_eq' hDD
    have hBB' : B * Bᵀ = 1 - A * Aᵀ := eq_sub_of_add_eq' hBB
    have hBD' : B * Dᵀ = -(A * Cᵀ) := eq_neg_of_add_eq_zero_right hAC
    have hDB' : D * Bᵀ = -(C * Aᵀ) := eq_neg_of_add_eq_zero_right hCA
    have hexp : M * Mᵀ =
        D * Dᵀ + (D * Bᵀ) * Rᵀ * Cᵀ + C * R * (B * Dᵀ) + C * R * (B * Bᵀ) * Rᵀ * Cᵀ := by
      simp only [M, Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_assoc]
      abel
    rw [hexp, hDD', hDB', hBD', hBB']
    have hmid :
        -(C * Cᵀ) + -(C * Aᵀ) * Rᵀ * Cᵀ + C * R * -(A * Cᵀ) + C * R * (1 - A * Aᵀ) * Rᵀ * Cᵀ =
        C * R * (-(1 - A) * (1 - Aᵀ) - (1 - A) * Aᵀ - A * (1 - Aᵀ) + (1 - A * Aᵀ)) * Rᵀ * Cᵀ := by
      have hc1 : C * Cᵀ = C * R * ((1 - A) * (1 - Aᵀ)) * Rᵀ * Cᵀ := by
        have h1 : R * (1 - A) * ((1 - Aᵀ) * Rᵀ) = (1 : Matrix (Fin k) (Fin k) ℝ) := by
          rw [hR_left, hR_tr_left, Matrix.one_mul]
        calc C * Cᵀ = C * (1 : Matrix (Fin k) (Fin k) ℝ) * Cᵀ := by simp
          _ = C * (R * (1 - A) * ((1 - Aᵀ) * Rᵀ)) * Cᵀ := by rw [h1]
          _ = C * R * ((1 - A) * (1 - Aᵀ)) * Rᵀ * Cᵀ := by simp only [Matrix.mul_assoc]
      have hc2 : C * Aᵀ * Rᵀ * Cᵀ = C * R * ((1 - A) * Aᵀ) * Rᵀ * Cᵀ := by
        calc C * Aᵀ * Rᵀ * Cᵀ = C * (1 : Matrix (Fin k) (Fin k) ℝ) * Aᵀ * Rᵀ * Cᵀ := by simp
          _ = C * (R * (1 - A)) * Aᵀ * Rᵀ * Cᵀ := by rw [hR_left]
          _ = C * R * ((1 - A) * Aᵀ) * Rᵀ * Cᵀ := by simp only [Matrix.mul_assoc]
      have hc3 : C * R * (A * Cᵀ) = C * R * (A * (1 - Aᵀ)) * Rᵀ * Cᵀ := by
        calc C * R * (A * Cᵀ) = C * R * (A * (1 : Matrix (Fin k) (Fin k) ℝ) * Cᵀ) := by simp
          _ = C * R * (A * ((1 - Aᵀ) * Rᵀ) * Cᵀ) := by rw [hR_tr_left]
          _ = C * R * (A * (1 - Aᵀ)) * Rᵀ * Cᵀ := by simp only [Matrix.mul_assoc]
      have hfact : ∀ P Q S T : Matrix (Fin k) (Fin k) ℝ,
          -(C * R * P * Rᵀ * Cᵀ) + -(C * R * Q * Rᵀ * Cᵀ) + -(C * R * S * Rᵀ * Cᵀ) +
            C * R * T * Rᵀ * Cᵀ =
          C * R * (-P - Q - S + T) * Rᵀ * Cᵀ := by
        intro P Q S T
        simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg]
      rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, hc1, hc2, hc3, hfact]
      simp only [Matrix.neg_mul]
    have hzero : -(1 - A) * (1 - Aᵀ) - (1 - A) * Aᵀ - A * (1 - Aᵀ) + (1 - A * Aᵀ) = 0 := by
      noncomm_ring
    calc 1 - C * Cᵀ + -(C * Aᵀ) * Rᵀ * Cᵀ + C * R * -(A * Cᵀ) + C * R * (1 - A * Aᵀ) * Rᵀ * Cᵀ
        = 1 + (-(C * Cᵀ) + -(C * Aᵀ) * Rᵀ * Cᵀ + C * R * -(A * Cᵀ) + C * R * (1 - A * Aᵀ) * Rᵀ * Cᵀ) := by
          abel
      _ = 1 + C * R * (-(1 - A) * (1 - Aᵀ) - (1 - A) * Aᵀ - A * (1 - Aᵀ) + (1 - A * Aᵀ)) * Rᵀ * Cᵀ := by
          rw [hmid]
      _ = 1 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hM_orth' : Mᵀ * M = 1 := by
    have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr fun h => by
      have h1 : M.det * Mᵀ.det = 1 := by rw [← Matrix.det_mul, hM_orth, Matrix.det_one]
      rw [h, zero_mul] at h1
      exact zero_ne_one h1
    have hMinv : M⁻¹ = Mᵀ := by
      calc M⁻¹ = M⁻¹ * (M * Mᵀ) := by rw [hM_orth, Matrix.mul_one]
        _ = (M⁻¹ * M) * Mᵀ := by rw [Matrix.mul_assoc]
        _ = Mᵀ := by rw [Matrix.nonsing_inv_mul M hMunit, Matrix.one_mul]
    rw [← hMinv]
    exact Matrix.nonsing_inv_mul M hMunit
  refine ⟨M, hM_orth, hM_orth', fun i j => ?_⟩
  have hD_le : |D i j| ≤ 1 / Real.sqrt (n : ℝ) := by
    change |Q (Fin.natAdd k i) (Fin.natAdd k j)| ≤ _
    rw [hQ_abs]
    have hnm : Real.sqrt (n : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show n ≤ k + n by omega))
    exact one_div_le_one_div_of_le hsn_pos hnm
  have hCRB_le : |(C * R * B) i j| ≤
      ((k : ℝ) / (m : ℝ)) * (1 - (k : ℝ) / Real.sqrt (m : ℝ))⁻¹ := by
    have hdot : (C * R * B) i j = ∑ t : Fin k, C i t * (R *ᵥ (fun s => B s j)) t := by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hdot]
    have hcs := abs_dot_le_sqrt_mul_sqrt (fun t => C i t) (R *ᵥ (fun s => B s j))
    have hCnorm : vNormSq (fun t => C i t) = (k : ℝ) / (m : ℝ) := by
      simp only [vNormSq_def, C, Matrix.of_apply]
      have hpt : ∀ t : Fin k, Q (Fin.natAdd k i) (Fin.castAdd n t) *
          Q (Fin.natAdd k i) (Fin.castAdd n t) = 1 / (m : ℝ) := by
        intro t
        have ha := hQ_abs (Fin.natAdd k i) (Fin.castAdd n t)
        rw [← sq, ← sq_abs, ha, one_div, inv_pow, Real.sq_sqrt (le_of_lt hm_pos), one_div]
      simp [hpt, div_eq_mul_inv]
    have hBnorm : vNormSq (fun s => B s j) = (k : ℝ) / (m : ℝ) := by
      simp only [vNormSq_def, B, Matrix.of_apply]
      have hpt : ∀ s : Fin k, Q (Fin.castAdd n s) (Fin.natAdd k j) *
          Q (Fin.castAdd n s) (Fin.natAdd k j) = 1 / (m : ℝ) := by
        intro s
        have ha := hQ_abs (Fin.castAdd n s) (Fin.natAdd k j)
        rw [← sq, ← sq_abs, ha, one_div, inv_pow, Real.sq_sqrt (le_of_lt hm_pos), one_div]
      simp [hpt, div_eq_mul_inv]
    have hRB := hR_op (fun s => B s j)
    calc |∑ t : Fin k, C i t * (R *ᵥ (fun s => B s j)) t|
        ≤ Real.sqrt (vNormSq (fun t => C i t)) * Real.sqrt (vNormSq (R *ᵥ (fun s => B s j))) := hcs
      _ ≤ Real.sqrt ((k : ℝ) / (m : ℝ)) *
          ((1 - (k : ℝ) / Real.sqrt (m : ℝ))⁻¹ * Real.sqrt ((k : ℝ) / (m : ℝ))) := by
            rw [hCnorm, ← hBnorm]
            exact mul_le_mul_of_nonneg_left hRB (Real.sqrt_nonneg _)
      _ = ((k : ℝ) / (m : ℝ)) * (1 - (k : ℝ) / Real.sqrt (m : ℝ))⁻¹ := by
            rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, Real.mul_self_sqrt (by positivity)]
            ring
  have hCRB_n : ((k : ℝ) / (m : ℝ)) * (1 - (k : ℝ) / Real.sqrt (m : ℝ))⁻¹ ≤
      ((k : ℝ) / (Real.sqrt (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)))) / Real.sqrt (n : ℝ) := by
    have hmn : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show n ≤ k + n by omega)
    have hsm_ge : Real.sqrt (n : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hmn
    have h1m_pos : 0 < 1 - (k : ℝ) / Real.sqrt (n : ℝ) := by linarith
    have h1m_le : 1 - (k : ℝ) / Real.sqrt (n : ℝ) ≤ 1 - (k : ℝ) / Real.sqrt (m : ℝ) := by
      have : (k : ℝ) / Real.sqrt (m : ℝ) ≤ (k : ℝ) / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hsn_pos hsm_ge
      linarith
    have hinv_le : (1 - (k : ℝ) / Real.sqrt (m : ℝ))⁻¹ ≤ (1 - (k : ℝ) / Real.sqrt (n : ℝ))⁻¹ :=
      inv_anti₀ h1m_pos h1m_le
    have hkm_le : (k : ℝ) / (m : ℝ) ≤ (k : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn_pos hmn
    calc ((k : ℝ) / (m : ℝ)) * (1 - (k : ℝ) / Real.sqrt (m : ℝ))⁻¹
        ≤ ((k : ℝ) / (n : ℝ)) * (1 - (k : ℝ) / Real.sqrt (n : ℝ))⁻¹ :=
          mul_le_mul hkm_le hinv_le (by positivity) (by positivity)
      _ = ((k : ℝ) / (Real.sqrt (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)))) / Real.sqrt (n : ℝ) := by
          field_simp [ne_of_gt hn_pos, ne_of_gt hsn_pos, ne_of_gt h1m_pos]
          rw [Real.sq_sqrt (le_of_lt hn_pos)]
  have hM_tri : |M i j| ≤ |D i j| + |(C * R * B) i j| := abs_add_le (D i j) ((C * R * B) i j)
  have hsum_eq : (1 + (k : ℝ) / (Real.sqrt (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)))) /
      Real.sqrt (n : ℝ) =
      1 / Real.sqrt (n : ℝ) +
      ((k : ℝ) / (Real.sqrt (n : ℝ) * (1 - (k : ℝ) / Real.sqrt (n : ℝ)))) / Real.sqrt (n : ℝ) := by
    rw [add_div]
  rw [hsum_eq]
  linarith

end ApproxHadamard.Orthogonalize
