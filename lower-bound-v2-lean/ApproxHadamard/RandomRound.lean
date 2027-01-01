module

public import ApproxHadamard.Orthogonalize
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring


namespace ApproxHadamard.RandomRound

open scoped Matrix
open ApproxHadamard.Orthogonalize


private theorem dot_mulVec_self_eq_vNormSq {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    dotProduct x ((Zᵀ * Z) *ᵥ x) = vNormSq (Z *ᵥ x) := by
  rw [vNormSq_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ i : Fin n, x i * ∑ j : Fin n, (∑ k : Fin n, Z k i * Z k j) * x j
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * (Z k i * (Z k j * x j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin n, (∑ j : Fin n, Z k j * x j) * (∑ j : Fin n, Z k j * x j) := by
        have hswap : ∀ i : Fin n,
            ∑ j : Fin n, ∑ k : Fin n, x i * (Z k i * (Z k j * x j)) =
            ∑ k : Fin n, ∑ j : Fin n, x i * (Z k i * (Z k j * x j)) :=
          fun _ => Finset.sum_comm
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring

private theorem vNormSq_mulVec_le_trace_mul {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    vNormSq (Z *ᵥ x) ≤ (Zᵀ * Z).trace * vNormSq x := by
  have htr : (Zᵀ * Z).trace = ∑ k : Fin n, vNormSq (fun j => Z k j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, vNormSq_def]
    rw [Finset.sum_comm]
  rw [htr, Finset.sum_mul, vNormSq_def]
  refine Finset.sum_le_sum fun k _ => ?_
  have hcs := abs_dot_le_sqrt_mul_sqrt (fun j => Z k j) x
  have hsq : ((Z *ᵥ x) k) ^ 2 ≤ vNormSq (fun j => Z k j) * vNormSq x := by
    change (∑ j : Fin n, Z k j * x j) ^ 2 ≤ _
    rw [← sq_abs]
    calc |∑ j : Fin n, Z k j * x j| ^ 2
        ≤ (Real.sqrt (vNormSq (fun j => Z k j)) * Real.sqrt (vNormSq x)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = vNormSq (fun j => Z k j) * vNormSq x := by
          rw [mul_pow, Real.sq_sqrt (vNormSq_nonneg _), Real.sq_sqrt (vNormSq_nonneg _)]
  simpa [sq] using hsq

private theorem symm_quad_sq_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : Bᵀ = B) (x : Fin n → ℝ) :
    (dotProduct x (B *ᵥ x)) ^ 2 ≤ vNormSq x * dotProduct x ((B * B) *ᵥ x) := by
  have hBx : vNormSq (B *ᵥ x) = dotProduct x ((B * B) *ᵥ x) := by
    have := dot_mulVec_self_eq_vNormSq B x
    rw [hB] at this
    exact this.symm
  rw [← hBx]
  have hcs := abs_dot_le_sqrt_mul_sqrt x (B *ᵥ x)
  have hdot : dotProduct x (B *ᵥ x) = ∑ i : Fin n, x i * (B *ᵥ x) i := rfl
  rw [hdot, ← sq_abs]
  calc |∑ i : Fin n, x i * (B *ᵥ x) i| ^ 2
      ≤ (Real.sqrt (vNormSq x) * Real.sqrt (vNormSq (B *ᵥ x))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = vNormSq x * vNormSq (B *ᵥ x) := by
        rw [mul_pow, Real.sq_sqrt (vNormSq_nonneg _), Real.sq_sqrt (vNormSq_nonneg _)]

public theorem vNormSq_mulVec_pow_le_trace_pow2 {n r : ℕ}
    (Z : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (vNormSq (Z *ᵥ x)) ^ (2 ^ r) ≤ ((Zᵀ * Z) ^ (2 ^ r)).trace * (vNormSq x) ^ (2 ^ r) := by
  let A : Matrix (Fin n) (Fin n) ℝ := Zᵀ * Z
  have hA_sym : Aᵀ = A := by simp [A, Matrix.transpose_mul]
  have hAp_sym : ∀ k : ℕ, (A ^ k)ᵀ = A ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.transpose_mul, hA_sym, ih, ← pow_succ', ← pow_succ]
  have hiter : ∀ k : ℕ,
      (dotProduct x (A *ᵥ x)) ^ (2 ^ k) ≤
        (vNormSq x) ^ (2 ^ k - 1) * dotProduct x ((A ^ (2 ^ k)) *ᵥ x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hnn_lhs : 0 ≤ (dotProduct x (A *ᵥ x)) ^ (2 ^ k) := by
        rw [dot_mulVec_self_eq_vNormSq]; exact pow_nonneg (vNormSq_nonneg _) _
      have hsq := pow_le_pow_left₀ hnn_lhs ih 2
      have hpow_eq : ((dotProduct x (A *ᵥ x)) ^ (2 ^ k)) ^ 2 = (dotProduct x (A *ᵥ x)) ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, pow_succ]
      rw [hpow_eq, mul_pow] at hsq
      have hstep := symm_quad_sq_le (A ^ (2 ^ k)) (hAp_sym (2 ^ k)) x
      have hAmul : A ^ (2 ^ k) * A ^ (2 ^ k) = A ^ (2 ^ (k + 1)) := by
        rw [← pow_add, pow_succ, mul_two]
      rw [hAmul] at hstep
      have hmul := mul_le_mul_of_nonneg_left hstep
        (pow_nonneg (pow_nonneg (vNormSq_nonneg x) (2 ^ k - 1)) 2)
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hexp : ((vNormSq x) ^ (2 ^ k - 1)) ^ 2 * vNormSq x = (vNormSq x) ^ (2 ^ (k + 1) - 1) := by
        rw [← pow_mul, ← pow_succ]
        congr 1; rw [pow_succ]; omega
      calc (dotProduct x (A *ᵥ x)) ^ (2 ^ (k + 1))
          ≤ ((vNormSq x) ^ (2 ^ k - 1)) ^ 2 * (dotProduct x ((A ^ (2 ^ k)) *ᵥ x)) ^ 2 := hsq
        _ ≤ ((vNormSq x) ^ (2 ^ k - 1)) ^ 2 * (vNormSq x * dotProduct x ((A ^ (2 ^ (k + 1))) *ᵥ x)) := hmul
        _ = (vNormSq x) ^ (2 ^ (k + 1) - 1) * dotProduct x ((A ^ (2 ^ (k + 1))) *ᵥ x) := by
            rw [← mul_assoc, hexp]
  cases r with
  | zero =>
    simpa [A] using vNormSq_mulVec_le_trace_mul Z x
  | succ r' =>
    have h1 := hiter (r' + 1)
    rw [dot_mulVec_self_eq_vNormSq] at h1
    let M : Matrix (Fin n) (Fin n) ℝ := A ^ (2 ^ r')
    have hM_sq : Mᵀ * M = A ^ (2 ^ (r' + 1)) := by
      simp only [M, hAp_sym (2 ^ r'), ← pow_add, pow_succ, mul_two]
    have h2 : dotProduct x ((A ^ (2 ^ (r' + 1))) *ᵥ x) ≤
        ((A ^ (2 ^ (r' + 1))).trace) * vNormSq x := by
      rw [← hM_sq, dot_mulVec_self_eq_vNormSq]
      exact vNormSq_mulVec_le_trace_mul M x
    have h2r_pos : 1 ≤ 2 ^ (r' + 1) := Nat.one_le_pow _ 2 (by omega)
    have hexp : (vNormSq x) ^ (2 ^ (r' + 1) - 1) * vNormSq x = (vNormSq x) ^ (2 ^ (r' + 1)) := by
      rw [← pow_succ]; congr 1; omega
    calc (vNormSq (Z *ᵥ x)) ^ (2 ^ (r' + 1))
        ≤ (vNormSq x) ^ (2 ^ (r' + 1) - 1) * dotProduct x ((A ^ (2 ^ (r' + 1))) *ᵥ x) := h1
      _ ≤ (vNormSq x) ^ (2 ^ (r' + 1) - 1) * ((A ^ (2 ^ (r' + 1))).trace * vNormSq x) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (vNormSq_nonneg x) _)
      _ = (A ^ (2 ^ (r' + 1))).trace * (vNormSq x) ^ (2 ^ (r' + 1)) := by
          rw [← hexp]; ring


private def stepEdge {n p : ℕ} (hp : 0 < p) (w : Fin (2 * p) → Fin n) (s : Fin (2 * p)) :
    Fin n × Fin n :=
  let nxt : Fin (2 * p) := ⟨(s.1 + 1) % (2 * p), Nat.mod_lt _ (by omega)⟩
  if s.1 % 2 = 0 then (w nxt, w s) else (w s, w nxt)

private theorem trace_pow_transpose_mul_eq_walks {n p : ℕ} (hp : 0 < p)
    (Z : Matrix (Fin n) (Fin n) ℝ) :
    ((Zᵀ * Z) ^ p).trace =
      ∑ w : Fin (2 * p) → Fin n, ∏ s : Fin (2 * p), Z (stepEdge hp w s).1 (stepEdge hp w s).2 := by
  have hopen : ∀ (k : ℕ) (hk : 0 < k) (i j : Fin n),
      ((Zᵀ * Z) ^ k) i j =
      ∑ mid : Fin (2 * k - 1) → Fin n,
        (∏ t : Fin k,
          let cL : Fin n := if h0 : t.1 = 0 then i else mid ⟨2 * t.1 - 1, by omega⟩
          let rM : Fin n := mid ⟨2 * t.1, by omega⟩
          let cR : Fin n := if hlast : t.1 + 1 = k then j else mid ⟨2 * t.1 + 1, by omega⟩
          Z rM cL * Z rM cR) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro i j
      cases k with
      | zero =>
        rw [pow_succ, pow_zero, one_mul, Matrix.mul_apply]
        simp only [Matrix.transpose_apply]
        refine Finset.sum_bij (fun r _ => fun _ : Fin (2 * 1 - 1) => r) (fun _ _ => Finset.mem_univ _)
          (fun r₁ _ r₂ _ h => congrFun h 0)
          (fun f _ => ⟨f 0, Finset.mem_univ _, by funext x; fin_cases x; rfl⟩)
          (fun r _ => by simp)
      | succ k' =>
        rw [pow_succ, Matrix.mul_apply]
        simp_rw [ih (by omega) i]
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        simp_rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        let N : ℕ := 2 * (k' + 1 + 1) - 1
        let Nprev : ℕ := 2 * (k' + 1) - 1
        refine Finset.sum_bij
          (fun x _ => fun idx : Fin N =>
            if h1 : idx.1 < Nprev then x.1.2 ⟨idx.1, h1⟩
            else if idx.1 = Nprev then x.1.1
            else x.2)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ _ x₂ _ h
          have hc : x₁.1.1 = x₂.1.1 := by
            have := congrFun h ⟨Nprev, by omega⟩
            simp [Nprev] at this; exact this
          have hr : x₁.2 = x₂.2 := by
            have := congrFun h ⟨Nprev + 1, by omega⟩
            have h1 : ¬(Nprev + 1 < Nprev) := by omega
            simp [h1] at this; exact this
          have hm : x₁.1.2 = x₂.1.2 := by
            funext idx
            have hlt : idx.1 < Nprev := idx.2
            have := congrFun h ⟨idx.1, by omega⟩
            simp only [hlt, ↓reduceDIte] at this; exact this
          exact Prod.ext (Prod.ext hc hm) hr
        · intro f _
          refine ⟨((f ⟨Nprev, by omega⟩, fun idx : Fin Nprev => f ⟨idx.1, by omega⟩),
            f ⟨Nprev + 1, by omega⟩), Finset.mem_univ _, ?_⟩
          funext idx
          by_cases h1 : idx.1 < Nprev
          · simp [h1]
          · by_cases h2 : idx.1 = Nprev
            · simp only [h1, ↓reduceDIte]
              simp only [h2, ↓reduceIte]
              congr 1; exact Fin.ext h2.symm
            · have h3 : idx.1 = Nprev + 1 := by omega
              simp only [h1, ↓reduceDIte]
              simp only [h2, ↓reduceIte]
              congr 1; exact Fin.ext h3.symm
        · intro x _
          conv_rhs => rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun t _ => ?_
            have ht1 : 2 * t.1 < Nprev := by omega
            have ht2 : 2 * t.1 - 1 < Nprev := by omega
            simp only [Fin.val_castSucc, ht1, ht2, ↓reduceDIte]
            by_cases hlast : t.1 + 1 = k' + 1
            · have hne : ¬(t.1 + 1 = k' + 1 + 1) := by omega
              have heq : 2 * t.1 + 1 = Nprev := by omega
              have hnotlt : ¬(2 * t.1 + 1 < Nprev) := by omega
              simp only [hne, hnotlt, ↓reduceDIte]
              simp only [hlast, heq, ↓reduceDIte, ↓reduceIte]
            · have hne : ¬(t.1 + 1 = k' + 1 + 1) := by omega
              have hlt : 2 * t.1 + 1 < Nprev := by omega
              simp only [hlast, hne, hlt, ↓reduceDIte]
          · have h0 : ¬(k' + 1 = 0) := by omega
            have h1 : ¬(2 * (k' + 1) - 1 < Nprev) := by omega
            have h2 : 2 * (k' + 1) - 1 = Nprev := by omega
            have h3 : ¬(2 * (k' + 1) < Nprev) := by omega
            have h4 : ¬(2 * (k' + 1) = Nprev) := by omega
            simp only [Fin.val_last, h0, h1, h3, h4, ↓reduceDIte, ↓reduceIte]
            simp only [h2, ↓reduceIte]
  simp only [Matrix.trace, Matrix.diag_apply]
  simp_rw [hopen p hp]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun x _ => fun idx : Fin (2 * p) =>
      if h0 : idx.1 = 0 then x.1 else x.2 ⟨idx.1 - 1, by omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x₁ _ x₂ _ h
    have hi : x₁.1 = x₂.1 := by
      have := congrFun h ⟨0, by omega⟩; simp at this; exact this
    have hm : x₁.2 = x₂.2 := by
      funext idx
      have := congrFun h ⟨idx.1 + 1, by omega⟩
      simp at this; exact this
    cases x₁; cases x₂; simp_all
  · intro w _
    refine ⟨⟨w ⟨0, by omega⟩, fun idx => w ⟨idx.1 + 1, by omega⟩⟩, Finset.mem_univ _, ?_⟩
    funext idx
    by_cases h0 : idx.1 = 0
    · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext h0.symm
    · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
  · intro x _
    let w : Fin (2 * p) → Fin n := fun idx =>
      if h0 : idx.1 = 0 then x.1 else x.2 ⟨idx.1 - 1, by omega⟩
    have hpair : ∏ s : Fin (2 * p), Z (stepEdge hp w s).1 (stepEdge hp w s).2 =
        ∏ t : Fin p, Z (stepEdge hp w ⟨2 * t.1, by omega⟩).1 (stepEdge hp w ⟨2 * t.1, by omega⟩).2 *
          Z (stepEdge hp w ⟨2 * t.1 + 1, by omega⟩).1 (stepEdge hp w ⟨2 * t.1 + 1, by omega⟩).2 := by
      let e : Fin p × Fin 2 ≃ Fin (2 * p) :=
        { toFun := fun q => ⟨2 * q.1.1 + q.2.1, by omega⟩
          invFun := fun s => (⟨s.1 / 2, by omega⟩, ⟨s.1 % 2, Nat.mod_lt _ (by omega)⟩)
          left_inv := fun ⟨a, b⟩ => by
            ext <;> simp <;> omega
          right_inv := fun s => by
            apply Fin.ext; simp; omega }
      symm
      calc ∏ t : Fin p, Z (stepEdge hp w ⟨2 * t.1, by omega⟩).1 (stepEdge hp w ⟨2 * t.1, by omega⟩).2 *
              Z (stepEdge hp w ⟨2 * t.1 + 1, by omega⟩).1 (stepEdge hp w ⟨2 * t.1 + 1, by omega⟩).2
          = ∏ t : Fin p, ∏ b : Fin 2, Z (stepEdge hp w (e (t, b))).1 (stepEdge hp w (e (t, b))).2 := by
            refine Finset.prod_congr rfl fun t _ => ?_
            rw [Fin.prod_univ_two]
            simp only [e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, add_zero]
        _ = ∏ q : Fin p × Fin 2, Z (stepEdge hp w (e q)).1 (stepEdge hp w (e q)).2 := by
            rw [Fintype.prod_prod_type' (fun t b => Z (stepEdge hp w (e (t, b))).1 (stepEdge hp w (e (t, b))).2)]
        _ = ∏ s : Fin (2 * p), Z (stepEdge hp w s).1 (stepEdge hp w s).2 :=
            Fintype.prod_equiv e _ _ (fun _ => rfl)
    rw [hpair]
    refine Finset.prod_congr rfl fun t _ => ?_
    have hev : (2 * t.1) % 2 = 0 := by omega
    have hodd : ¬((2 * t.1 + 1) % 2 = 0) := by omega
    have hmod1 : (2 * t.1 + 1) % (2 * p) = 2 * t.1 + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [stepEdge, hev, hodd, ↓reduceIte, hmod1]
    have hrM : w ⟨2 * t.1 + 1, by omega⟩ = x.2 ⟨2 * t.1, by omega⟩ := by simp [w]
    have hcL : w ⟨2 * t.1, by omega⟩ =
        if h0 : t.1 = 0 then x.1 else x.2 ⟨2 * t.1 - 1, by omega⟩ := by
      by_cases ht0 : t.1 = 0
      · simp [w, ht0]
      · have : 2 * t.1 ≠ 0 := by omega
        simp [w, ht0, this]
    have hcR : w ⟨(2 * t.1 + 1 + 1) % (2 * p), Nat.mod_lt _ (by omega)⟩ =
        if hlast : t.1 + 1 = p then x.1 else x.2 ⟨2 * t.1 + 1, by omega⟩ := by
      by_cases hlast : t.1 + 1 = p
      · have hmod : (2 * t.1 + 1 + 1) % (2 * p) = 0 := by
          rw [show 2 * t.1 + 1 + 1 = 2 * p by omega, Nat.mod_self]
        simp [w, hlast, hmod]
      · have hmod : (2 * t.1 + 1 + 1) % (2 * p) = 2 * t.1 + 2 := Nat.mod_eq_of_lt (by omega)
        simp [w, hlast, hmod]
    rw [hrM, hcL, hcR]


private theorem tree_peeling_bound {n m : ℕ} (V : ℝ) (hV : 0 ≤ V)
    (edgeWt : Fin m → Fin m → Fin n → Fin n → ℝ)
    (hnn : ∀ u v a b, 0 ≤ edgeWt u v a b)
    (hrow : ∀ u v b, ∑ a : Fin n, edgeWt u v a b ≤ V)
    (S : Finset (Fin m)) (par : Fin m → Fin m)
    (hS_ne : S.Nonempty)
    (hpar_mem : ∀ u ∈ S, u ≠ S.min' hS_ne → par u ∈ S)
    (hpar_lt : ∀ u ∈ S, u ≠ S.min' hS_ne → par u < u) :
    ∑ φ : S → Fin n, ∏ u ∈ (S.erase (S.min' hS_ne)).attach,
      edgeWt u.1 (par u.1) (φ ⟨u.1, Finset.mem_of_mem_erase u.2⟩)
        (φ ⟨par u.1, hpar_mem u.1 (Finset.mem_of_mem_erase u.2) (Finset.ne_of_mem_erase u.2)⟩) ≤
      (n : ℝ) * V ^ (S.card - 1) := by
  suffices hgen : ∀ (k : ℕ) (T : Finset (Fin m)) (hT_ne : T.Nonempty),
      T.card = k →
      ∀ (hmem : ∀ u ∈ T, u ≠ T.min' hT_ne → par u ∈ T),
      (∀ u ∈ T, u ≠ T.min' hT_ne → par u < u) →
      ∑ φ : T → Fin n, ∏ u ∈ (T.erase (T.min' hT_ne)).attach,
        edgeWt u.1 (par u.1) (φ ⟨u.1, Finset.mem_of_mem_erase u.2⟩)
          (φ ⟨par u.1, hmem u.1 (Finset.mem_of_mem_erase u.2) (Finset.ne_of_mem_erase u.2)⟩) ≤
        (n : ℝ) * V ^ (T.card - 1) by
    exact hgen S.card S hS_ne rfl hpar_mem hpar_lt
  intro k
  induction k with
  | zero =>
    intro T hT_ne hcard
    exact absurd hcard (Finset.card_ne_zero.mpr hT_ne)
  | succ k ih =>
    intro T hT_ne hcard hmem hlt
    cases k with
    | zero =>
      have hmin_eq : T.erase (T.min' hT_ne) = ∅ := by
        rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.min'_mem T hT_ne), hcard]
      have hmt : ∀ x : Fin m, x ∈ T.erase (T.min' hT_ne) → False := fun x hx => by
        rw [hmin_eq] at hx; simp at hx
      have hprod1 : ∀ φ : T → Fin n,
          (∏ u ∈ (T.erase (T.min' hT_ne)).attach,
            edgeWt u.1 (par u.1) (φ ⟨u.1, Finset.mem_of_mem_erase u.2⟩)
              (φ ⟨par u.1, hmem u.1 (Finset.mem_of_mem_erase u.2) (Finset.ne_of_mem_erase u.2)⟩)) = 1 := by
        intro φ
        refine Finset.prod_eq_one fun u _ => (hmt u.1 u.2).elim
      simp_rw [hprod1]
      simp [hcard]
    | succ k' =>
      let uMax : Fin m := T.max' hT_ne
      let uMin : Fin m := T.min' hT_ne
      have huMax_mem : uMax ∈ T := Finset.max'_mem T hT_ne
      have huMin_mem : uMin ∈ T := Finset.min'_mem T hT_ne
      have huMax_ne_min : uMax ≠ uMin := by
        intro heq
        have hsub : T ⊆ {uMin} := by
          intro x hx
          rw [Finset.mem_singleton]
          have h1 : uMin ≤ x := Finset.min'_le T x hx
          have h2 : x ≤ uMax := Finset.le_max' T x hx
          rw [heq] at h2
          exact le_antisymm h2 h1
        have hle := Finset.card_le_card hsub
        simp [hcard] at hle
      let T' : Finset (Fin m) := T.erase uMax
      have huMin_mem' : uMin ∈ T' := Finset.mem_erase.mpr ⟨huMax_ne_min.symm, huMin_mem⟩
      have hT'_ne : T'.Nonempty := ⟨uMin, huMin_mem'⟩
      have hT'_card : T'.card = k' + 1 := by
        rw [Finset.card_erase_of_mem huMax_mem, hcard]; omega
      have hT'_min : T'.min' hT'_ne = uMin := by
        apply le_antisymm
        · exact Finset.min'_le T' uMin huMin_mem'
        · exact Finset.min'_le T (T'.min' hT'_ne) (Finset.mem_of_mem_erase (Finset.min'_mem T' hT'_ne))
      have hmem' : ∀ u ∈ T', u ≠ T'.min' hT'_ne → par u ∈ T' := by
        intro u hu hne
        rw [hT'_min] at hne
        have huT : u ∈ T := Finset.mem_of_mem_erase hu
        have hpuT : par u ∈ T := hmem u huT hne
        have hlt_u : par u < u := hlt u huT hne
        have hu_le : u ≤ uMax := Finset.le_max' T u huT
        exact Finset.mem_erase.mpr ⟨ne_of_lt (lt_of_lt_of_le hlt_u hu_le), hpuT⟩
      have hlt' : ∀ u ∈ T', u ≠ T'.min' hT'_ne → par u < u := by
        intro u hu hne
        rw [hT'_min] at hne
        exact hlt u (Finset.mem_of_mem_erase hu) hne
      have hpar_max_mem' : par uMax ∈ T' := by
        have hpuT := hmem uMax huMax_mem huMax_ne_min
        have hplt := hlt uMax huMax_mem huMax_ne_min
        exact Finset.mem_erase.mpr ⟨ne_of_lt hplt, hpuT⟩
      let eFun : (T' → Fin n) × Fin n ≃ (T → Fin n) :=
        { toFun := fun p ⟨u, hu⟩ =>
            if h : u = uMax then p.2 else p.1 ⟨u, Finset.mem_erase.mpr ⟨h, hu⟩⟩
          invFun := fun φ => (fun ⟨u, hu⟩ => φ ⟨u, Finset.mem_of_mem_erase hu⟩, φ ⟨uMax, huMax_mem⟩)
          left_inv := fun ⟨ψ, a⟩ => by
            ext u
            · simp [Finset.ne_of_mem_erase u.2]
            · simp
          right_inv := fun φ => by
            ext ⟨u, hu⟩
            by_cases h : u = uMax
            · subst h; simp
            · simp [h] }
      rw [← Fintype.sum_equiv eFun _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hfactor : ∀ (ψ : T' → Fin n) (a : Fin n),
          (∏ u ∈ (T.erase (T.min' hT_ne)).attach,
            edgeWt u.1 (par u.1) (eFun (ψ, a) ⟨u.1, Finset.mem_of_mem_erase u.2⟩)
              (eFun (ψ, a) ⟨par u.1, hmem u.1 (Finset.mem_of_mem_erase u.2) (Finset.ne_of_mem_erase u.2)⟩)) =
          edgeWt uMax (par uMax) a (ψ ⟨par uMax, hpar_max_mem'⟩) *
          (∏ u ∈ (T'.erase (T'.min' hT'_ne)).attach,
            edgeWt u.1 (par u.1) (ψ ⟨u.1, Finset.mem_of_mem_erase u.2⟩)
              (ψ ⟨par u.1, hmem' u.1 (Finset.mem_of_mem_erase u.2) (Finset.ne_of_mem_erase u.2)⟩)) := by
        intro ψ a
        have huMax_er : uMax ∈ T.erase uMin := Finset.mem_erase.mpr ⟨huMax_ne_min, huMax_mem⟩
        have hsplit := Finset.mul_prod_erase (T.erase uMin).attach
          (fun u : {x // x ∈ T.erase uMin} =>
            edgeWt u.1 (par u.1) (eFun (ψ, a) ⟨u.1, Finset.mem_of_mem_erase u.2⟩)
              (eFun (ψ, a) ⟨par u.1, hmem u.1 (Finset.mem_of_mem_erase u.2) (Finset.ne_of_mem_erase u.2)⟩))
          (Finset.mem_attach _ ⟨uMax, huMax_er⟩)
        rw [← hsplit]
        congr 1
        · have hne_par : par uMax ≠ uMax := ne_of_lt (hlt uMax huMax_mem huMax_ne_min)
          simp [eFun, hne_par]
        · have hmem_er : ∀ y : Fin m, y ∈ T'.erase (T'.min' hT'_ne) → y ∈ T'.erase uMin :=
            fun y hy => by rwa [hT'_min] at hy
          refine Finset.prod_bij
            (fun u hu => ⟨u.1, by
              rw [hT'_min]
              have hne_max : u.1 ≠ uMax := fun h =>
                (Finset.mem_erase.mp hu).1 (Subtype.ext h)
              exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase u.2,
                Finset.mem_erase.mpr ⟨hne_max, Finset.mem_of_mem_erase u.2⟩⟩⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (fun _ _ _ _ h => Subtype.ext
              (congrArg (Subtype.val : {x // x ∈ T'.erase (T'.min' hT'_ne)} → Fin m) h))
            (fun v _ => ⟨⟨v.1, by
              have hv := hmem_er v.1 v.2
              exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hv,
                Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)⟩⟩,
              Finset.mem_erase.mpr ⟨fun h =>
                Finset.ne_of_mem_erase (Finset.mem_of_mem_erase v.2)
                  (congrArg (Subtype.val : {x // x ∈ T.erase uMin} → Fin m) h),
                Finset.mem_attach _ _⟩,
              rfl⟩)
            (fun u hu => ?_)
          have hne_u : u.1 ≠ uMax := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
          have hne_pu : par u.1 ≠ uMax := ne_of_lt (lt_of_lt_of_le
            (hlt u.1 (Finset.mem_of_mem_erase u.2) (Finset.ne_of_mem_erase u.2))
            (Finset.le_max' T u.1 (Finset.mem_of_mem_erase u.2)))
          simp [eFun, hne_u, hne_pu]
      simp_rw [hfactor, ← Finset.sum_mul]
      have hbound : ∑ ψ : T' → Fin n,
          (∑ a : Fin n, edgeWt uMax (par uMax) a (ψ ⟨par uMax, hpar_max_mem'⟩)) *
          (∏ u ∈ (T'.erase (T'.min' hT'_ne)).attach,
            edgeWt u.1 (par u.1) (ψ ⟨u.1, Finset.mem_of_mem_erase u.2⟩)
              (ψ ⟨par u.1, hmem' u.1 (Finset.mem_of_mem_erase u.2) (Finset.ne_of_mem_erase u.2)⟩)) ≤
          V * ∑ ψ : T' → Fin n,
            ∏ u ∈ (T'.erase (T'.min' hT'_ne)).attach,
              edgeWt u.1 (par u.1) (ψ ⟨u.1, Finset.mem_of_mem_erase u.2⟩)
                (ψ ⟨par u.1, hmem' u.1 (Finset.mem_of_mem_erase u.2) (Finset.ne_of_mem_erase u.2)⟩) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ψ _ => ?_
        exact mul_le_mul_of_nonneg_right (hrow uMax (par uMax) _)
          (Finset.prod_nonneg fun u _ => hnn _ _ _ _)
      have hih := ih T' hT'_ne hT'_card hmem' hlt'
      calc _ ≤ V * ((n : ℝ) * V ^ (T'.card - 1)) := le_trans hbound (mul_le_mul_of_nonneg_left hih hV)
        _ = (n : ℝ) * V ^ (T.card - 1) := by
            rw [hcard, hT'_card]
            simp only [Nat.add_sub_cancel]
            rw [pow_succ]; ring


private def signVal (b : Bool) : ℝ := if b then 1 else -1

public theorem exists_sign_matrix_close {n r : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM1 : M * Mᵀ = 1) (hM2 : Mᵀ * M = 1)
    {w δ : ℝ} (hw : 0 < w) (hδ : 0 ≤ δ)
    (hMw : ∀ i j, |M i j| ≤ w)
    (hw_ub : w ≤ (1 + δ) / Real.sqrt (n : ℝ)) :
    let p : ℕ := 2 ^ r
    ∃ X : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, X i j = 1 ∨ X i j = -1) ∧
      ∀ x : Fin n → ℝ,
        Real.sqrt (vNormSq ((X - (1 / w) • M) *ᵥ x)) ≤
          ((4 * p : ℕ) : ℝ) * (n : ℝ) ^ (1 / (2 * p : ℝ)) *
            Real.sqrt (max 1 (2 * (n : ℝ) * δ)) * Real.sqrt (vNormSq x) := by
  intro p
  have hp : 0 < p := Nat.pow_pos (by omega : 0 < 2)
  let Ω := Fin n × Fin n → Bool
  let u : Fin n × Fin n → ℝ := fun e => M e.1 e.2 / w
  have hu_le1 : ∀ e, |u e| ≤ 1 := fun e => by
    simp only [u, abs_div, abs_of_pos hw]
    exact (div_le_one hw).mpr (hMw e.1 e.2)
  let wt : Fin n × Fin n → Bool → ℝ := fun e b => (1 + signVal b * u e) / 2
  have hwt_nn : ∀ e b, 0 ≤ wt e b := fun e b => by
    have h1 := (abs_le.mp (hu_le1 e)).1
    have h2 := (abs_le.mp (hu_le1 e)).2
    cases b <;> simp only [wt, signVal, ↓reduceIte, Bool.false_eq_true] <;> linarith
  have hwt_sum : ∀ e, ∑ b : Bool, wt e b = 1 := fun e => by
    simp only [Fintype.sum_bool, wt, signVal, ↓reduceIte, Bool.false_eq_true]; ring
  let prob : Ω → ℝ := fun ω => ∏ e : Fin n × Fin n, wt e (ω e)
  have hprob_nn : ∀ ω, 0 ≤ prob ω := fun ω => Finset.prod_nonneg fun e _ => hwt_nn e (ω e)
  have hprob_sum : ∑ ω : Ω, prob ω = 1 := by
    have h := (Fintype.prod_sum wt).symm
    simp only [hwt_sum, Finset.prod_const_one] at h
    exact h
  let Z : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω =>
    Matrix.of fun i j => signVal (ω (i, j)) - u (i, j)
  let μ : Fin n × Fin n → ℕ → ℝ := fun e m =>
    ∑ b : Bool, wt e b * (signVal b - u e) ^ m
  let σSq : Fin n × Fin n → ℝ := fun e => 1 - (u e) ^ 2
  have hσ_nn : ∀ e, 0 ≤ σSq e := fun e => by
    have h1 := (abs_le.mp (hu_le1 e)).1
    have h2 := (abs_le.mp (hu_le1 e)).2
    simp only [σSq]; nlinarith
  have hσ_le1 : ∀ e, σSq e ≤ 1 := fun e => by
    simp only [σSq]; linarith [sq_nonneg (u e)]
  have hμ0 : ∀ e, μ e 0 = 1 := fun e => by
    simp only [μ, pow_zero, mul_one]; exact hwt_sum e
  have hμ1 : ∀ e, μ e 1 = 0 := fun e => by
    simp only [μ, Fintype.sum_bool, wt, signVal, ↓reduceIte, Bool.false_eq_true, pow_one]; ring
  have hμ2 : ∀ e, μ e 2 = σSq e := fun e => by
    simp only [μ, σSq, Fintype.sum_bool, wt, signVal, ↓reduceIte, Bool.false_eq_true]; ring
  have hμ_bound : ∀ e m, 2 ≤ m → |μ e m| ≤ (2 : ℝ) ^ (m - 2) * σSq e := by
    intro e m hm
    have h1 := (abs_le.mp (hu_le1 e)).1
    have h2 := (abs_le.mp (hu_le1 e)).2
    have hterm : ∀ b : Bool, |wt e b * (signVal b - u e) ^ m| ≤
        (2 : ℝ) ^ (m - 2) * (wt e b * (signVal b - u e) ^ 2) := by
      intro b
      rw [abs_mul, abs_of_nonneg (hwt_nn e b), abs_pow]
      have habs : |signVal b - u e| ≤ 2 := by
        cases b <;> simp only [signVal, ↓reduceIte, Bool.false_eq_true, abs_le] <;> constructor <;> linarith
      have hpow_le : |signVal b - u e| ^ m ≤ (2 : ℝ) ^ (m - 2) * (signVal b - u e) ^ 2 := by
        have hm_eq : m = (m - 2) + 2 := by omega
        conv_lhs => rw [hm_eq, pow_add, sq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs (m - 2)) (sq_nonneg _)
      calc wt e b * |signVal b - u e| ^ m
          ≤ wt e b * ((2 : ℝ) ^ (m - 2) * (signVal b - u e) ^ 2) :=
            mul_le_mul_of_nonneg_left hpow_le (hwt_nn e b)
        _ = (2 : ℝ) ^ (m - 2) * (wt e b * (signVal b - u e) ^ 2) := by ring
    calc |μ e m|
        ≤ ∑ b : Bool, |wt e b * (signVal b - u e) ^ m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : Bool, (2 : ℝ) ^ (m - 2) * (wt e b * (signVal b - u e) ^ 2) :=
          Finset.sum_le_sum fun b _ => hterm b
      _ = (2 : ℝ) ^ (m - 2) * μ e 2 := by rw [← Finset.mul_sum]
      _ = (2 : ℝ) ^ (m - 2) * σSq e := by rw [hμ2]
  let V : ℝ := max 1 (2 * (n : ℝ) * δ)
  have hV_ge1 : 1 ≤ V := le_max_left _ _
  have hV_nn : 0 ≤ V := le_trans (by norm_num) hV_ge1
  have hinv_w2 : (n : ℝ) - 1 / w ^ 2 ≤ V := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hw2 : w ^ 2 ≤ (1 + δ) ^ 2 / (n : ℝ) := by
      have := pow_le_pow_left₀ (le_of_lt hw) hw_ub 2
      rwa [div_pow, Real.sq_sqrt (le_of_lt hn_pos)] at this
    have h1w2 : (n : ℝ) / (1 + δ) ^ 2 ≤ 1 / w ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have := mul_le_mul_of_nonneg_left hw2 (le_of_lt hn_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hn_pos)] at this
    have hdiff : (n : ℝ) - (n : ℝ) / (1 + δ) ^ 2 ≤ 2 * (n : ℝ) * δ := by
      have h1d : (0 : ℝ) < (1 + δ) ^ 2 := by positivity
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      have : (n : ℝ) - 2 * (n : ℝ) * δ ≤ (n : ℝ) / (1 + δ) ^ 2 := by
        rw [le_div_iff₀ h1d]
        have hpoly : (1 - 2 * δ) * (1 + δ) ^ 2 = 1 - δ ^ 2 * (3 + 2 * δ) := by ring
        have h3 : 0 ≤ δ ^ 2 * (3 + 2 * δ) := by positivity
        nlinarith
      exact this
    exact le_trans (by linarith) (le_max_right 1 (2 * (n : ℝ) * δ))
  have hrow_sum : ∀ i : Fin n, ∑ j : Fin n, σSq (i, j) ≤ V := by
    intro i
    have hMii := congrFun (congrFun hM1 i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hMii
    have hsum : ∑ j : Fin n, σSq (i, j) = (n : ℝ) - 1 / w ^ 2 := by
      simp only [σSq, u, div_pow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hdiv : ∑ j : Fin n, M i j ^ 2 / w ^ 2 = (∑ j : Fin n, M i j ^ 2) / w ^ 2 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
      have hsq : ∑ j : Fin n, M i j ^ 2 = 1 := by
        simpa [sq] using hMii
      rw [hdiv, hsq]
    rw [hsum]; exact hinv_w2
  have hcol_sum : ∀ j : Fin n, ∑ i : Fin n, σSq (i, j) ≤ V := by
    intro j
    have hMjj := congrFun (congrFun hM2 j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hMjj
    have hsum : ∑ i : Fin n, σSq (i, j) = (n : ℝ) - 1 / w ^ 2 := by
      simp only [σSq, u, div_pow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hdiv : ∑ i : Fin n, M i j ^ 2 / w ^ 2 = (∑ i : Fin n, M i j ^ 2) / w ^ 2 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul]
      have hsq : ∑ i : Fin n, M i j ^ 2 = 1 := by
        simpa [sq] using hMjj
      rw [hdiv, hsq]
    rw [hsum]; exact hinv_w2
  have hexp_prod : ∀ f : (Fin n × Fin n) → ℕ,
      ∑ ω : Ω, prob ω * (∏ e : Fin n × Fin n, (Z ω e.1 e.2) ^ (f e)) =
      ∏ e : Fin n × Fin n, μ e (f e) := by
    intro f
    have h1 : ∀ ω : Ω, prob ω * (∏ e : Fin n × Fin n, (Z ω e.1 e.2) ^ (f e)) =
        ∏ e : Fin n × Fin n, (wt e (ω e) * (signVal (ω e) - u e) ^ (f e)) := by
      intro ω; simp only [prob, Z, Matrix.of_apply, Finset.prod_mul_distrib]
    simp_rw [h1]
    exact (Fintype.prod_sum (fun e b => wt e b * (signVal b - u e) ^ (f e))).symm
  have hexp_trace : ∑ ω : Ω, prob ω * (((Z ω)ᵀ * Z ω) ^ p).trace ≤
      ((4 * p : ℕ) : ℝ) ^ (2 * p) * (n : ℝ) * V ^ p := by
    simp_rw [trace_pow_transpose_mul_eq_walks hp, Finset.mul_sum]
    rw [Finset.sum_comm]
    let shapeOf : (Fin (2 * p) → Fin n) → (Fin (2 * p) → Fin (2 * p)) := fun w s =>
      (Finset.univ.filter fun t : Fin (2 * p) => t.1 % 2 = s.1 % 2 ∧ w t = w s).min'
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
    have hgroup :
        ∑ w : Fin (2 * p) → Fin n, ∑ ω : Ω, prob ω *
          ∏ s : Fin (2 * p), Z ω (stepEdge hp w s).1 (stepEdge hp w s).2 =
        ∑ sh : Fin (2 * p) → Fin (2 * p),
          ∑ w ∈ Finset.univ.filter (fun w => shapeOf w = sh),
            ∑ ω : Ω, prob ω * ∏ s : Fin (2 * p), Z ω (stepEdge hp w s).1 (stepEdge hp w s).2 := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    rw [hgroup]
    have hshape_bound : ∀ sh : Fin (2 * p) → Fin (2 * p),
        ∑ w ∈ Finset.univ.filter (fun w => shapeOf w = sh),
          ∑ ω : Ω, prob ω * ∏ s : Fin (2 * p), Z ω (stepEdge hp w s).1 (stepEdge hp w s).2 ≤
        (2 : ℝ) ^ (2 * p) * (n : ℝ) * V ^ p := by
      intro sh
      by_cases hne_fib : (Finset.univ.filter (fun w : Fin (2 * p) → Fin n => shapeOf w = sh)).Nonempty
      · rcases hne_fib with ⟨w₀, hw₀⟩
        have hsh_eq : shapeOf w₀ = sh := (Finset.mem_filter.mp hw₀).2
        have hshapeOf_mem : ∀ (w : Fin (2 * p) → Fin n) (s : Fin (2 * p)),
            (shapeOf w s).1 % 2 = s.1 % 2 ∧ w (shapeOf w s) = w s := fun w s =>
          (Finset.mem_filter.mp (Finset.min'_mem
            (Finset.univ.filter fun t : Fin (2 * p) => t.1 % 2 = s.1 % 2 ∧ w t = w s)
            ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩)).2
        have hsh_le : ∀ s, sh s ≤ s := fun s => by
          rw [← hsh_eq]
          exact Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩)
        have hsh_par : ∀ s, (sh s).1 % 2 = s.1 % 2 := fun s => by
          rw [← hsh_eq]; exact (hshapeOf_mem w₀ s).1
        have hsh_idem : ∀ s, sh (sh s) = sh s := fun s => by
          rw [← hsh_eq]
          have hmem := hshapeOf_mem w₀ s
          have hfilt : (Finset.univ.filter fun t : Fin (2 * p) =>
              t.1 % 2 = (shapeOf w₀ s).1 % 2 ∧ w₀ t = w₀ (shapeOf w₀ s)) =
              (Finset.univ.filter fun t : Fin (2 * p) => t.1 % 2 = s.1 % 2 ∧ w₀ t = w₀ s) := by
            ext t; simp [hmem.1, hmem.2]
          simp only [shapeOf, hfilt]
        let shEdge : Fin (2 * p) → Fin (2 * p) × Fin (2 * p) := fun s =>
          let nxt : Fin (2 * p) := ⟨(s.1 + 1) % (2 * p), Nat.mod_lt _ (by omega)⟩
          if s.1 % 2 = 0 then (sh nxt, sh s) else (sh s, sh nxt)
        have hw_equiv : ∀ w : Fin (2 * p) → Fin n, shapeOf w = sh →
            ∀ s₁ s₂ : Fin (2 * p), s₁.1 % 2 = s₂.1 % 2 → (w s₁ = w s₂ ↔ sh s₁ = sh s₂) := by
          intro w hw s₁ s₂ hpar
          constructor
          · intro heq
            rw [← hw]
            have hfilt : (Finset.univ.filter fun t : Fin (2 * p) => t.1 % 2 = s₁.1 % 2 ∧ w t = w s₁) =
                (Finset.univ.filter fun t : Fin (2 * p) => t.1 % 2 = s₂.1 % 2 ∧ w t = w s₂) := by
              ext t; simp [hpar, heq]
            simp only [shapeOf, hfilt]
          · intro heq
            have h1 : w (shapeOf w s₁) = w s₁ := (hshapeOf_mem w s₁).2
            have h2 : w (shapeOf w s₂) = w s₂ := (hshapeOf_mem w s₂).2
            rw [← h1, ← h2, hw, heq]
        have hw_self : ∀ w : Fin (2 * p) → Fin n, shapeOf w = sh → ∀ s, w (sh s) = w s := by
          intro w hw s
          rw [← hw]
          exact (hshapeOf_mem w s).2
        have hstep_inj : ∀ w : Fin (2 * p) → Fin n, shapeOf w = sh →
            ∀ s₁ s₂ : Fin (2 * p), stepEdge hp w s₁ = stepEdge hp w s₂ ↔ shEdge s₁ = shEdge s₂ := by
          intro w hw s₁ s₂
          have hmod2 : ∀ a : ℕ, (a % (2 * p)) % 2 = a % 2 := fun a =>
            Nat.mod_mod_of_dvd a ⟨p, rfl⟩
          have hpar_row : ∀ s : Fin (2 * p), (shEdge s).1.1 % 2 = 1 := fun s => by
            dsimp only [shEdge]
            by_cases h0 : s.1 % 2 = 0
            · simp only [h0, ↓reduceIte, hsh_par]; rw [hmod2]; omega
            · simp only [h0, ↓reduceIte, hsh_par]; omega
          have hpar_col : ∀ s : Fin (2 * p), (shEdge s).2.1 % 2 = 0 := fun s => by
            dsimp only [shEdge]
            by_cases h0 : s.1 % 2 = 0
            · simp only [h0, ↓reduceIte, hsh_par]
            · simp only [h0, ↓reduceIte, hsh_par]; rw [hmod2]; omega
          have hstep_eq : ∀ s : Fin (2 * p),
              stepEdge hp w s = (w (shEdge s).1, w (shEdge s).2) := fun s => by
            dsimp only [stepEdge, shEdge]
            by_cases h0 : s.1 % 2 = 0 <;> simp [h0, hw_self w hw]
          rw [hstep_eq s₁, hstep_eq s₂, Prod.mk.injEq, Prod.ext_iff]
          have hr1 := hpar_row s₁; have hr2 := hpar_row s₂
          have hc1 := hpar_col s₁; have hc2 := hpar_col s₂
          have heq1 := hw_equiv w hw (shEdge s₁).1 (shEdge s₂).1 (by omega)
          have heq2 := hw_equiv w hw (shEdge s₁).2 (shEdge s₂).2 (by omega)
          have hid1 : ∀ s, sh (shEdge s).1 = (shEdge s).1 := fun s => by
            dsimp only [shEdge]; by_cases h0 : s.1 % 2 = 0 <;> simp [h0, hsh_idem]
          have hid2 : ∀ s, sh (shEdge s).2 = (shEdge s).2 := fun s => by
            dsimp only [shEdge]; by_cases h0 : s.1 % 2 = 0 <;> simp [h0, hsh_idem]
          rw [hid1 s₁, hid1 s₂] at heq1
          rw [hid2 s₁, hid2 s₂] at heq2
          exact and_congr heq1 heq2
        let mult : Fin (2 * p) × Fin (2 * p) → ℕ := fun e =>
          (Finset.univ.filter fun s : Fin (2 * p) => shEdge s = e).card
        have hwalk_exp : ∀ w ∈ Finset.univ.filter (fun w => shapeOf w = sh),
            ∑ ω : Ω, prob ω * ∏ s : Fin (2 * p), Z ω (stepEdge hp w s).1 (stepEdge hp w s).2 =
            ∏ e ∈ Finset.image shEdge Finset.univ, μ (w e.1, w e.2) (mult e) := by
          intro w hw_mem
          have hw : shapeOf w = sh := (Finset.mem_filter.mp hw_mem).2
          let cnt : Fin n × Fin n → ℕ := fun e =>
            (Finset.univ.filter fun s : Fin (2 * p) => stepEdge hp w s = e).card
          have hprod_eq : ∀ ω : Ω,
              ∏ s : Fin (2 * p), Z ω (stepEdge hp w s).1 (stepEdge hp w s).2 =
              ∏ e : Fin n × Fin n, (Z ω e.1 e.2) ^ (cnt e) := by
            intro ω
            rw [← Finset.prod_fiberwise_of_maps_to (g := stepEdge hp w) (fun _ _ => Finset.mem_univ _)]
            refine Finset.prod_congr rfl fun e _ => ?_
            have hc : ∀ s ∈ Finset.univ.filter (fun s => stepEdge hp w s = e),
                Z ω (stepEdge hp w s).1 (stepEdge hp w s).2 = Z ω e.1 e.2 := by
              intro s hs; rw [(Finset.mem_filter.mp hs).2]
            rw [Finset.prod_congr rfl hc, Finset.prod_const]
          simp_rw [hprod_eq]
          rw [hexp_prod cnt]
          have hdrop : ∏ e : Fin n × Fin n, μ e (cnt e) =
              ∏ e ∈ Finset.image (stepEdge hp w) Finset.univ, μ e (cnt e) := by
            symm
            refine Finset.prod_subset (Finset.subset_univ _) fun e _ hne => ?_
            have h0 : cnt e = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro s _ hse
              exact hne (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hse⟩)
            rw [h0, hμ0]
          rw [hdrop]
          symm
          refine Finset.prod_bij (fun e _ => (w e.1, w e.2)) ?_ ?_ ?_ ?_
          · intro e he
            rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
            refine Finset.mem_image.mpr ⟨s, Finset.mem_univ s, ?_⟩
            dsimp only [stepEdge, shEdge]
            by_cases h0 : s.1 % 2 = 0 <;> simp [h0, hw_self w hw]
          · intro e₁ he₁ e₂ he₂ heq
            rcases Finset.mem_image.mp he₁ with ⟨s₁, _, rfl⟩
            rcases Finset.mem_image.mp he₂ with ⟨s₂, _, rfl⟩
            have hst : stepEdge hp w s₁ = stepEdge hp w s₂ := by
              have h1 : stepEdge hp w s₁ = (w (shEdge s₁).1, w (shEdge s₁).2) := by
                dsimp only [stepEdge, shEdge]; by_cases h0 : s₁.1 % 2 = 0 <;> simp [h0, hw_self w hw]
              have h2 : stepEdge hp w s₂ = (w (shEdge s₂).1, w (shEdge s₂).2) := by
                dsimp only [stepEdge, shEdge]; by_cases h0 : s₂.1 % 2 = 0 <;> simp [h0, hw_self w hw]
              rw [h1, h2]; exact heq
            exact (hstep_inj w hw s₁ s₂).mp hst
          · intro e he
            rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
            refine ⟨shEdge s, Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩, ?_⟩
            dsimp only [stepEdge, shEdge]
            by_cases h0 : s.1 % 2 = 0 <;> simp [h0, hw_self w hw]
          · intro e he
            rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
            congr 1
            have hfilt : (Finset.univ.filter fun t : Fin (2 * p) => shEdge t = shEdge s) =
                (Finset.univ.filter fun t : Fin (2 * p) =>
                  stepEdge hp w t = (w (shEdge s).1, w (shEdge s).2)) := by
              ext t
              have hst : stepEdge hp w s = (w (shEdge s).1, w (shEdge s).2) := by
                dsimp only [stepEdge, shEdge]; by_cases h0 : s.1 % 2 = 0 <;> simp [h0, hw_self w hw]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hst]
              exact (hstep_inj w hw t s).symm
            simp only [mult, cnt, hfilt]
        rw [Finset.sum_congr rfl hwalk_exp]
        by_cases hdouble : ∀ e ∈ Finset.image shEdge Finset.univ, 2 ≤ mult e
        ·
          let Vsh : Finset (Fin (2 * p)) := Finset.image sh Finset.univ
          let Esh : Finset (Fin (2 * p) × Fin (2 * p)) := Finset.image shEdge Finset.univ
          have h0_mem : (⟨0, by omega⟩ : Fin (2 * p)) ∈ Vsh := by
            refine Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
            have := hsh_le ⟨0, by omega⟩
            exact Fin.ext (Nat.le_zero.mp this)
          have hVsh_ne : Vsh.Nonempty := ⟨⟨0, by omega⟩, h0_mem⟩
          have hVsh_min : Vsh.min' hVsh_ne = ⟨0, by omega⟩ := by
            apply le_antisymm (Finset.min'_le Vsh _ h0_mem)
            exact Fin.zero_le _
          let par : Fin (2 * p) → Fin (2 * p) := fun u =>
            if h : 0 < u.1 then sh ⟨u.1 - 1, by omega⟩ else ⟨0, by omega⟩
          have hpar_mem : ∀ u ∈ Vsh, u ≠ Vsh.min' hVsh_ne → par u ∈ Vsh := by
            intro u _ hne
            rw [hVsh_min] at hne
            have hpos : 0 < u.1 := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
            simp only [par, hpos, ↓reduceDIte]
            exact Finset.mem_image.mpr ⟨⟨u.1 - 1, by omega⟩, Finset.mem_univ _, rfl⟩
          have hpar_lt : ∀ u ∈ Vsh, u ≠ Vsh.min' hVsh_ne → par u < u := by
            intro u _ hne
            rw [hVsh_min] at hne
            have hpos : 0 < u.1 := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
            simp only [par, hpos, ↓reduceDIte]
            have hle := hsh_le ⟨u.1 - 1, by omega⟩
            exact lt_of_le_of_lt hle (by change u.1 - 1 < u.1; omega)
          let parEdge : Fin (2 * p) → Fin (2 * p) × Fin (2 * p) := fun u =>
            if h : 0 < u.1 then shEdge ⟨u.1 - 1, by omega⟩ else shEdge ⟨0, by omega⟩
          have hparEdge_mem : ∀ u ∈ Vsh.erase (Vsh.min' hVsh_ne), parEdge u ∈ Esh := by
            intro u hu
            have hne : u ≠ ⟨0, by omega⟩ := by rw [← hVsh_min]; exact Finset.ne_of_mem_erase hu
            have hpos : 0 < u.1 := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
            simp only [parEdge, hpos, ↓reduceDIte]
            exact Finset.mem_image.mpr ⟨⟨u.1 - 1, by omega⟩, Finset.mem_univ _, rfl⟩
          have hparEdge_eq : ∀ u ∈ Vsh.erase (Vsh.min' hVsh_ne),
              parEdge u = if u.1 % 2 = 1 then (u, par u) else (par u, u) := by
            intro u hu
            have huV : u ∈ Vsh := Finset.mem_of_mem_erase hu
            rcases Finset.mem_image.mp huV with ⟨s₀, _, rfl⟩
            have hne : sh s₀ ≠ ⟨0, by omega⟩ := by rw [← hVsh_min]; exact Finset.ne_of_mem_erase hu
            have hpos : 0 < (sh s₀).1 := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
            have hmod : (((sh s₀).1 - 1 + 1) % (2 * p)) = (sh s₀).1 := by
              rw [Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt (sh s₀).2]
            have hnxt : (⟨((sh s₀).1 - 1 + 1) % (2 * p), Nat.mod_lt _ (by omega)⟩ : Fin (2 * p)) = sh s₀ :=
              Fin.ext hmod
            simp only [parEdge, par, shEdge, hpos, ↓reduceDIte, hnxt, hsh_idem]
            by_cases hodd : (sh s₀).1 % 2 = 1
            · have hev : ((sh s₀).1 - 1) % 2 = 0 := by omega
              simp [hodd, hev]
            · have hnev : ¬(((sh s₀).1 - 1) % 2 = 0) := by omega
              simp [hodd, hnev]
          have hparEdge_inj : Set.InjOn parEdge (Vsh.erase (Vsh.min' hVsh_ne) : Set (Fin (2 * p))) := by
            intro u₁ hu₁ u₂ hu₂ heq
            have h1 := hparEdge_eq u₁ hu₁
            have h2 := hparEdge_eq u₂ hu₂
            have hlt1 := hpar_lt u₁ (Finset.mem_of_mem_erase hu₁) (Finset.ne_of_mem_erase hu₁)
            have hlt2 := hpar_lt u₂ (Finset.mem_of_mem_erase hu₂) (Finset.ne_of_mem_erase hu₂)
            have hmax1 : max (parEdge u₁).1 (parEdge u₁).2 = u₁ := by
              rw [h1]; by_cases h : u₁.1 % 2 = 1 <;> simp [h, le_of_lt hlt1]
            have hmax2 : max (parEdge u₂).1 (parEdge u₂).2 = u₂ := by
              rw [h2]; by_cases h : u₂.1 % 2 = 1 <;> simp [h, le_of_lt hlt2]
            rw [← hmax1, ← hmax2, heq]
          have hEsh_le_p : Esh.card ≤ p := by
            have hsum_mult : ∑ e ∈ Esh, mult e = 2 * p := by
              have h := Finset.card_eq_sum_card_fiberwise (f := shEdge) (s := Finset.univ) (t := Esh)
                (fun s _ => Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
              simpa [mult] using h.symm
            have h2le : 2 * Esh.card ≤ ∑ e ∈ Esh, mult e := by
              calc 2 * Esh.card = ∑ _e ∈ Esh, 2 := by simp [mul_comm]
                _ ≤ ∑ e ∈ Esh, mult e := Finset.sum_le_sum fun e he => hdouble e he
            omega
          have hVsh_le : Vsh.card - 1 ≤ p := by
            have hcard_er : (Vsh.erase (Vsh.min' hVsh_ne)).card = Vsh.card - 1 :=
              Finset.card_erase_of_mem (Finset.min'_mem Vsh hVsh_ne)
            have hle := Finset.card_le_card_of_injOn parEdge
              (fun u hu => hparEdge_mem u hu) hparEdge_inj
            omega
          let edgeWt : Fin (2 * p) → Fin (2 * p) → Fin n → Fin n → ℝ := fun u _ a b =>
            if u.1 % 2 = 1 then σSq (a, b) else σSq (b, a)
          have hwt_nn' : ∀ u v a b, 0 ≤ edgeWt u v a b := fun u v a b => by
            dsimp only [edgeWt]; by_cases h : u.1 % 2 = 1 <;> simp [h, hσ_nn]
          have hwt_row : ∀ u v b, ∑ a : Fin n, edgeWt u v a b ≤ V := fun u v b => by
            dsimp only [edgeWt]
            by_cases h : u.1 % 2 = 1
            · simp only [h, ↓reduceIte]; exact hcol_sum b
            · simp only [h, ↓reduceIte]; exact hrow_sum b
          have hwalk_le : ∀ w ∈ Finset.univ.filter (fun w => shapeOf w = sh),
              ∏ e ∈ Esh, μ (w e.1, w e.2) (mult e) ≤
              (2 : ℝ) ^ (2 * p) * ∏ u ∈ Vsh.erase (Vsh.min' hVsh_ne),
                edgeWt u (par u) (w u) (w (par u)) := by
            intro w _
            have hsum_mult : ∑ e ∈ Esh, mult e = 2 * p := by
              have h := Finset.card_eq_sum_card_fiberwise (f := shEdge) (s := Finset.univ) (t := Esh)
                (fun s _ => Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
              simpa [mult] using h.symm
            have habs : |∏ e ∈ Esh, μ (w e.1, w e.2) (mult e)| ≤
                (2 : ℝ) ^ (2 * p) * ∏ e ∈ Esh, σSq (w e.1, w e.2) := by
              rw [Finset.abs_prod]
              calc ∏ e ∈ Esh, |μ (w e.1, w e.2) (mult e)|
                  ≤ ∏ e ∈ Esh, ((2 : ℝ) ^ (mult e - 2) * σSq (w e.1, w e.2)) :=
                    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                      (fun e he => hμ_bound (w e.1, w e.2) (mult e) (hdouble e he))
                _ = (∏ e ∈ Esh, (2 : ℝ) ^ (mult e - 2)) * (∏ e ∈ Esh, σSq (w e.1, w e.2)) :=
                    Finset.prod_mul_distrib
                _ ≤ (2 : ℝ) ^ (2 * p) * ∏ e ∈ Esh, σSq (w e.1, w e.2) := by
                    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun e _ => hσ_nn _)
                    rw [Finset.prod_pow_eq_pow_sum]
                    refine pow_le_pow_right₀ (by norm_num) ?_
                    calc ∑ e ∈ Esh, (mult e - 2) ≤ ∑ e ∈ Esh, mult e :=
                          Finset.sum_le_sum fun e _ => Nat.sub_le _ _
                      _ = 2 * p := hsum_mult
            let Tedges : Finset (Fin (2 * p) × Fin (2 * p)) :=
              Finset.image parEdge (Vsh.erase (Vsh.min' hVsh_ne))
            have hTsub : Tedges ⊆ Esh := Finset.image_subset_iff.mpr hparEdge_mem
            have hdrop_tree : ∏ e ∈ Esh, σSq (w e.1, w e.2) ≤
                ∏ e ∈ Tedges, σSq (w e.1, w e.2) := by
              rw [← Finset.prod_sdiff hTsub]
              calc (∏ e ∈ Esh \ Tedges, σSq (w e.1, w e.2)) * (∏ e ∈ Tedges, σSq (w e.1, w e.2))
                  ≤ 1 * (∏ e ∈ Tedges, σSq (w e.1, w e.2)) :=
                    mul_le_mul_of_nonneg_right
                      (Finset.prod_le_one₀ (fun e _ => hσ_nn _) (fun e _ => hσ_le1 _))
                      (Finset.prod_nonneg fun e _ => hσ_nn _)
                _ = ∏ e ∈ Tedges, σSq (w e.1, w e.2) := one_mul _
            have hTprod : ∏ e ∈ Tedges, σSq (w e.1, w e.2) =
                ∏ u ∈ Vsh.erase (Vsh.min' hVsh_ne), edgeWt u (par u) (w u) (w (par u)) := by
              rw [Finset.prod_image hparEdge_inj]
              refine Finset.prod_congr rfl fun u hu => ?_
              rw [hparEdge_eq u hu]
              dsimp only [edgeWt]
              by_cases h : u.1 % 2 = 1 <;> simp [h]
            calc ∏ e ∈ Esh, μ (w e.1, w e.2) (mult e)
                ≤ |∏ e ∈ Esh, μ (w e.1, w e.2) (mult e)| := le_abs_self _
              _ ≤ (2 : ℝ) ^ (2 * p) * ∏ e ∈ Esh, σSq (w e.1, w e.2) := habs
              _ ≤ (2 : ℝ) ^ (2 * p) * ∏ u ∈ Vsh.erase (Vsh.min' hVsh_ne),
                    edgeWt u (par u) (w u) (w (par u)) := by
                  rw [← hTprod]
                  exact mul_le_mul_of_nonneg_left hdrop_tree (by positivity)
          have hfib_inj : ∀ w₁ ∈ Finset.univ.filter (fun w => shapeOf w = sh),
              ∀ w₂ ∈ Finset.univ.filter (fun w => shapeOf w = sh),
              (fun u : Vsh => w₁ u.1) = (fun u : Vsh => w₂ u.1) → w₁ = w₂ := by
            intro w₁ hw₁ w₂ hw₂ heq
            have h1 := (Finset.mem_filter.mp hw₁).2
            have h2 := (Finset.mem_filter.mp hw₂).2
            funext s
            rw [← hw_self w₁ h1 s, ← hw_self w₂ h2 s]
            exact congrFun heq ⟨sh s, Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩⟩
          have hrelax : ∑ w ∈ Finset.univ.filter (fun w => shapeOf w = sh),
              ∏ u ∈ Vsh.erase (Vsh.min' hVsh_ne), edgeWt u (par u) (w u) (w (par u)) ≤
              ∑ φ : Vsh → Fin n, ∏ u ∈ (Vsh.erase (Vsh.min' hVsh_ne)).attach,
                edgeWt u.1 (par u.1) (φ ⟨u.1, Finset.mem_of_mem_erase u.2⟩)
                  (φ ⟨par u.1, hpar_mem u.1 (Finset.mem_of_mem_erase u.2) (Finset.ne_of_mem_erase u.2)⟩) := by
            let restrict : (Fin (2 * p) → Fin n) → (Vsh → Fin n) := fun w u => w u.1
            have hsum_img :
                ∑ w ∈ Finset.univ.filter (fun w => shapeOf w = sh),
                  ∏ u ∈ Vsh.erase (Vsh.min' hVsh_ne), edgeWt u (par u) (w u) (w (par u)) =
                ∑ φ ∈ Finset.image restrict (Finset.univ.filter (fun w => shapeOf w = sh)),
                  ∏ u ∈ (Vsh.erase (Vsh.min' hVsh_ne)).attach,
                    edgeWt u.1 (par u.1) (φ ⟨u.1, Finset.mem_of_mem_erase u.2⟩)
                      (φ ⟨par u.1, hpar_mem u.1 (Finset.mem_of_mem_erase u.2) (Finset.ne_of_mem_erase u.2)⟩) := by
              rw [Finset.sum_image (fun w₁ hw₁ w₂ hw₂ h => hfib_inj w₁ hw₁ w₂ hw₂ h)]
              refine Finset.sum_congr rfl fun w _ => ?_
              exact (Finset.prod_attach (Vsh.erase (Vsh.min' hVsh_ne))
                (fun u => edgeWt u (par u) (w u) (w (par u)))).symm
            rw [hsum_img]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun φ _ _ => Finset.prod_nonneg fun u _ => hwt_nn' u.1 (par u.1) _ _
          have hpeel := tree_peeling_bound V hV_nn edgeWt hwt_nn' hwt_row Vsh par hVsh_ne hpar_mem hpar_lt
          calc ∑ w ∈ Finset.univ.filter (fun w => shapeOf w = sh),
                ∏ e ∈ Esh, μ (w e.1, w e.2) (mult e)
              ≤ ∑ w ∈ Finset.univ.filter (fun w => shapeOf w = sh),
                  (2 : ℝ) ^ (2 * p) * ∏ u ∈ Vsh.erase (Vsh.min' hVsh_ne),
                    edgeWt u (par u) (w u) (w (par u)) :=
                Finset.sum_le_sum hwalk_le
            _ = (2 : ℝ) ^ (2 * p) * ∑ w ∈ Finset.univ.filter (fun w => shapeOf w = sh),
                  ∏ u ∈ Vsh.erase (Vsh.min' hVsh_ne), edgeWt u (par u) (w u) (w (par u)) := by
                rw [← Finset.mul_sum]
            _ ≤ (2 : ℝ) ^ (2 * p) * ((n : ℝ) * V ^ (Vsh.card - 1)) :=
                mul_le_mul_of_nonneg_left (le_trans hrelax hpeel) (by positivity)
            _ ≤ (2 : ℝ) ^ (2 * p) * ((n : ℝ) * V ^ p) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
                exact pow_le_pow_right₀ hV_ge1 hVsh_le
            _ = (2 : ℝ) ^ (2 * p) * (n : ℝ) * V ^ p := by ring
        ·
          push Not at hdouble
          rcases hdouble with ⟨e₀, he₀_mem, he₀_lt2⟩
          have he₀_pos : 0 < mult e₀ := by
            rcases Finset.mem_image.mp he₀_mem with ⟨s₀, _, rfl⟩
            exact Finset.card_pos.mpr ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          have he₀_eq1 : mult e₀ = 1 := by omega
          have hzero : ∑ w ∈ Finset.univ.filter (fun w => shapeOf w = sh),
              ∏ e ∈ Finset.image shEdge Finset.univ, μ (w e.1, w e.2) (mult e) = 0 := by
            refine Finset.sum_eq_zero fun w _ => ?_
            exact Finset.prod_eq_zero he₀_mem (by rw [he₀_eq1, hμ1])
          rw [hzero]
          positivity
      ·
        rw [Finset.not_nonempty_iff_eq_empty] at hne_fib
        rw [hne_fib, Finset.sum_empty]
        positivity
    calc ∑ sh : Fin (2 * p) → Fin (2 * p),
          ∑ w ∈ Finset.univ.filter (fun w => shapeOf w = sh),
            ∑ ω : Ω, prob ω * ∏ s : Fin (2 * p), Z ω (stepEdge hp w s).1 (stepEdge hp w s).2
        ≤ ∑ _sh : Fin (2 * p) → Fin (2 * p), (2 : ℝ) ^ (2 * p) * (n : ℝ) * V ^ p :=
          Finset.sum_le_sum fun sh _ => hshape_bound sh
      _ = ((2 * p) ^ (2 * p) : ℕ) * ((2 : ℝ) ^ (2 * p) * (n : ℝ) * V ^ p) := by
          simp [Finset.sum_const, Fintype.card_fin]
      _ = ((4 * p : ℕ) : ℝ) ^ (2 * p) * (n : ℝ) * V ^ p := by
          push_cast
          have h4p : (4 * (p : ℝ)) ^ (2 * p) = (2 * (p : ℝ)) ^ (2 * p) * (2 : ℝ) ^ (2 * p) := by
            rw [← mul_pow]; congr 1; ring
          rw [h4p]; ring
  have hex_ω : ∃ ω₀ : Ω, (((Z ω₀)ᵀ * Z ω₀) ^ p).trace ≤
      ((4 * p : ℕ) : ℝ) ^ (2 * p) * (n : ℝ) * V ^ p := by
    by_contra hno
    push Not at hno
    have hgt : ((4 * p : ℕ) : ℝ) ^ (2 * p) * (n : ℝ) * V ^ p <
        ∑ ω : Ω, prob ω * (((Z ω)ᵀ * Z ω) ^ p).trace := by
      have h1 : (∑ ω : Ω, prob ω) * (((4 * p : ℕ) : ℝ) ^ (2 * p) * (n : ℝ) * V ^ p) =
          ((4 * p : ℕ) : ℝ) ^ (2 * p) * (n : ℝ) * V ^ p := by rw [hprob_sum, one_mul]
      rw [← h1, Finset.sum_mul]
      have hpos_ex : ∃ ω₁ : Ω, 0 < prob ω₁ := by
        by_contra hall
        push Not at hall
        have h0 : ∑ ω : Ω, prob ω ≤ 0 := Finset.sum_nonpos fun ω _ => hall ω
        linarith
      rcases hpos_ex with ⟨ω₁, hω₁⟩
      exact Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (le_of_lt (hno ω)) (hprob_nn ω))
        ⟨ω₁, Finset.mem_univ _, mul_lt_mul_of_pos_left (hno ω₁) hω₁⟩
    linarith
  rcases hex_ω with ⟨ω₀, htr_le⟩
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => signVal (ω₀ (i, j))
  have hX_eq : X - (1 / w) • M = Z ω₀ := by
    ext i j
    simp [X, Z, u, div_eq_mul_inv, mul_comm]
  refine ⟨X, fun i j => ?_, fun x => ?_⟩
  · cases h : ω₀ (i, j) <;> simp [X, signVal, h]
  · rw [hX_eq]
    have hspec : (vNormSq (Z ω₀ *ᵥ x)) ^ p ≤ (((Z ω₀)ᵀ * Z ω₀) ^ p).trace * (vNormSq x) ^ p :=
      vNormSq_mulVec_pow_le_trace_pow2 (r := r) (Z ω₀) x
    let B : ℝ := ((4 * p : ℕ) : ℝ) * (n : ℝ) ^ (1 / (2 * p : ℝ)) * Real.sqrt V
    have hB_nn : 0 ≤ B := by positivity
    have hB_pow : B ^ (2 * p) = ((4 * p : ℕ) : ℝ) ^ (2 * p) * (n : ℝ) * V ^ p := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have h2p_ne : (2 * p : ℝ) ≠ 0 := by positivity
      simp only [B, mul_pow]
      have hn_pow : ((n : ℝ) ^ (1 / (2 * p : ℝ))) ^ (2 * p) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nn]
        push_cast
        rw [one_div_mul_cancel h2p_ne, Real.rpow_one]
      have hV_pow : (Real.sqrt V) ^ (2 * p) = V ^ p := by
        rw [pow_mul, Real.sq_sqrt hV_nn]
      rw [hn_pow, hV_pow]
    have hpow2p : (Real.sqrt (vNormSq (Z ω₀ *ᵥ x))) ^ (2 * p) ≤ (B * Real.sqrt (vNormSq x)) ^ (2 * p) := by
      have hl : (Real.sqrt (vNormSq (Z ω₀ *ᵥ x))) ^ (2 * p) = (vNormSq (Z ω₀ *ᵥ x)) ^ p := by
        rw [pow_mul, Real.sq_sqrt (vNormSq_nonneg _)]
      have hr : (Real.sqrt (vNormSq x)) ^ (2 * p) = (vNormSq x) ^ p := by
        rw [pow_mul, Real.sq_sqrt (vNormSq_nonneg _)]
      rw [mul_pow, hB_pow, hl, hr]
      exact le_trans hspec (mul_le_mul_of_nonneg_right htr_le (pow_nonneg (vNormSq_nonneg x) p))
    exact le_of_pow_le_pow_left₀ (by omega : 2 * p ≠ 0) (mul_nonneg hB_nn (Real.sqrt_nonneg _)) hpow2p

end ApproxHadamard.RandomRound
