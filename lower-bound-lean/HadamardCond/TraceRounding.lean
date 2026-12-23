module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import HadamardCond.SpectralProps
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HadamardCond

open Matrix Constant23b


private abbrev ProbSpace (n : ℕ) := (Fin n × Fin n) → Bool

private noncomputable def edgeProb (x : ℝ) (b : Bool) : ℝ :=
  if b then (1 + x) / 2 else (1 - x) / 2

private def edgeErr (x : ℝ) (b : Bool) : ℝ :=
  (if b then (1 : ℝ) else -1) - x

private noncomputable def edgeMoment (x : ℝ) (k : ℕ) : ℝ :=
  ∑ b : Bool, edgeProb x b * (edgeErr x b) ^ k

private lemma edgeProb_nonneg {x : ℝ} (hx : |x| ≤ 1) (b : Bool) : 0 ≤ edgeProb x b := by
  have ⟨h1, h2⟩ := abs_le.mp hx
  cases b <;> dsimp [edgeProb] <;> linarith

private lemma edgeMoment_zero (x : ℝ) : edgeMoment x 0 = 1 := by
  simp only [edgeMoment, Fintype.sum_bool, edgeProb, pow_zero, mul_one, Bool.false_eq_true, ↓reduceIte]
  ring

private lemma edgeMoment_one (x : ℝ) : edgeMoment x 1 = 0 := by
  simp only [edgeMoment, Fintype.sum_bool, edgeProb, edgeErr, pow_one, Bool.false_eq_true, ↓reduceIte]
  ring

private lemma abs_edgeMoment_ge_two {x : ℝ} (hx : |x| ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    |edgeMoment x k| ≤ (2 : ℝ) ^ (k - 2) * (1 - x ^ 2) := by
  have ⟨h1, h2⟩ := abs_le.mp hx
  have hp1 : 0 ≤ (1 + x) / 2 := by linarith
  have hp2 : 0 ≤ (1 - x) / 2 := by linarith
  have he1 : |1 - x| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have he2 : |-1 - x| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpow : ∀ y : ℝ, |y| ≤ 2 → |y| ^ k ≤ (2 : ℝ) ^ (k - 2) * y ^ 2 := by
    intro y hy
    have hk_eq : k = (k - 2) + 2 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk_eq, pow_add]
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hy (k - 2)) (sq_nonneg y)
  have htri : |edgeMoment x k| ≤
      ((1 + x) / 2) * |1 - x| ^ k + ((1 - x) / 2) * |-1 - x| ^ k := by
    simp only [edgeMoment, Fintype.sum_bool, edgeProb, edgeErr, ↓reduceIte]
    calc |(1 + x) / 2 * (1 - x) ^ k + (1 - x) / 2 * (-1 - x) ^ k|
        ≤ |(1 + x) / 2 * (1 - x) ^ k| + |(1 - x) / 2 * (-1 - x) ^ k| := abs_add_le _ _
      _ = ((1 + x) / 2) * |1 - x| ^ k + ((1 - x) / 2) * |-1 - x| ^ k := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg hp2, abs_pow, abs_pow]
  have hbound : ((1 + x) / 2) * |1 - x| ^ k + ((1 - x) / 2) * |-1 - x| ^ k ≤
      (2 : ℝ) ^ (k - 2) * (((1 + x) / 2) * (1 - x) ^ 2 + ((1 - x) / 2) * (-1 - x) ^ 2) := by
    have ha := mul_le_mul_of_nonneg_left (hpow (1 - x) he1) hp1
    have hb := mul_le_mul_of_nonneg_left (hpow (-1 - x) he2) hp2
    linarith
  have hid : ((1 + x) / 2) * (1 - x) ^ 2 + ((1 - x) / 2) * (-1 - x) ^ 2 = 1 - x ^ 2 := by ring
  linarith [htri, hbound, show (2 : ℝ) ^ (k - 2) * (((1 + x) / 2) * (1 - x) ^ 2 + ((1 - x) / 2) * (-1 - x) ^ 2) =
      (2 : ℝ) ^ (k - 2) * (1 - x ^ 2) by rw [hid]]

private noncomputable def prob {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (ω : ProbSpace n) : ℝ :=
  ∏ e : Fin n × Fin n, edgeProb (P e.1 e.2) (ω e)

private def signMat {n : ℕ} (ω : ProbSpace n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if ω (i, j) then 1 else -1

private def errMat {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (ω : ProbSpace n) : Matrix (Fin n) (Fin n) ℝ :=
  signMat ω - P

private lemma signMat_isSign {n : ℕ} (ω : ProbSpace n) : isSignMatrix n (signMat ω) := by
  intro i j
  cases h : ω (i, j)
  · right; simp [signMat, h]
  · left; simp [signMat, h]

private lemma prob_nonneg {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : ∀ i j, |P i j| ≤ 1)
    (ω : ProbSpace n) : 0 ≤ prob P ω :=
  Finset.prod_nonneg fun e _ => edgeProb_nonneg (hP e.1 e.2) (ω e)

private lemma expect_prod_pow {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (m : Fin n × Fin n → ℕ) :
    (∑ ω : ProbSpace n, prob P ω * ∏ e : Fin n × Fin n, (errMat P ω e.1 e.2) ^ (m e)) =
    ∏ e : Fin n × Fin n, edgeMoment (P e.1 e.2) (m e) := by
  have h1 : ∀ ω : ProbSpace n,
      prob P ω * ∏ e : Fin n × Fin n, (errMat P ω e.1 e.2) ^ (m e) =
      ∏ e : Fin n × Fin n, edgeProb (P e.1 e.2) (ω e) * (edgeErr (P e.1 e.2) (ω e)) ^ (m e) := by
    intro ω
    unfold prob
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp [errMat, signMat, edgeErr]
  simp_rw [h1]
  exact (Fintype.prod_sum fun e b => edgeProb (P e.1 e.2) b * (edgeErr (P e.1 e.2) b) ^ (m e)).symm

private lemma sum_prob_eq_one {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    ∑ ω : ProbSpace n, prob P ω = 1 := by
  have h := expect_prod_pow P (fun _ => 0)
  simp only [pow_zero, Finset.prod_const_one, mul_one, edgeMoment_zero] at h
  exact h


private def nextIdx (p : ℕ) (hp : 1 ≤ p) (r : Fin p) : Fin p :=
  ⟨(r.1 + 1) % p, Nat.mod_lt _ (by omega)⟩

private lemma gram_pow_apply {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k : ℕ) (j0 jend : Fin n),
      ((Eᴴ * E) ^ (k + 1)) j0 jend =
      ∑ I : Fin (k + 1) → Fin n, ∑ J : Fin k → Fin n,
        ∏ r : Fin (k + 1),
          E (I r) (if h0 : r.1 = 0 then j0 else J ⟨r.1 - 1, by omega⟩) *
          E (I r) (if hk : r.1 < k then J ⟨r.1, hk⟩ else jend) := by
  intro k
  induction k with
  | zero =>
    intro j0 jend
    rw [pow_one]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    have huniq : ∀ f : (Fin 0 → Fin n) → ℝ, (∑ J : Fin 0 → Fin n, f J) = f Fin.elim0 := fun f => by
      rw [Finset.sum_eq_single Fin.elim0]
      · intro J _ hne; exact absurd (Subsingleton.elim J Fin.elim0) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [huniq]
    let e1 : (Fin 1 → Fin n) ≃ Fin n := Equiv.funUnique (Fin 1) (Fin n)
    refine (Fintype.sum_equiv e1 _ _ fun I => ?_).symm
    rw [Fin.prod_univ_one]
    simp only [Fin.val_zero, ↓reduceDIte, Nat.not_lt_zero]
    rfl
  | succ k ih =>
    intro j0 jend
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih j0]
    have hstep : ∀ jmid : Fin n,
        (∑ I : Fin (k + 1) → Fin n, ∑ J : Fin k → Fin n,
          ∏ r : Fin (k + 1),
            E (I r) (if h0 : r.1 = 0 then j0 else J ⟨r.1 - 1, by omega⟩) *
            E (I r) (if hk : r.1 < k then J ⟨r.1, hk⟩ else jmid)) *
        (Eᴴ * E) jmid jend =
        ∑ i_last : Fin n, ∑ I : Fin (k + 1) → Fin n, ∑ J : Fin k → Fin n,
          (∏ r : Fin (k + 1),
            E (I r) (if h0 : r.1 = 0 then j0 else J ⟨r.1 - 1, by omega⟩) *
            E (I r) (if hk : r.1 < k then J ⟨r.1, hk⟩ else jmid)) *
          (E i_last jmid * E i_last jend) := by
      intro jmid
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.mul_sum]
      simp only [Finset.sum_mul]
    simp_rw [hstep]
    let eI : (Fin (k + 1) → Fin n) × Fin n ≃ (Fin (k + 2) → Fin n) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last (k + 1)))
        left_inv := fun ⟨f, a⟩ => by ext i <;> simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun f => Fin.snoc_init_self f }
    let eJ : (Fin k → Fin n) × Fin n ≃ (Fin (k + 1) → Fin n) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last k))
        left_inv := fun ⟨f, a⟩ => by ext i <;> simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun f => Fin.snoc_init_self f }
    calc (∑ jmid : Fin n, ∑ i_last : Fin n, ∑ I : Fin (k + 1) → Fin n, ∑ J : Fin k → Fin n,
            (∏ r : Fin (k + 1),
              E (I r) (if h0 : r.1 = 0 then j0 else J ⟨r.1 - 1, by omega⟩) *
              E (I r) (if hk : r.1 < k then J ⟨r.1, hk⟩ else jmid)) *
            (E i_last jmid * E i_last jend))
        = ∑ pI : (Fin (k + 1) → Fin n) × Fin n, ∑ pJ : (Fin k → Fin n) × Fin n,
            (∏ r : Fin (k + 1),
              E (pI.1 r) (if h0 : r.1 = 0 then j0 else pJ.1 ⟨r.1 - 1, by omega⟩) *
              E (pI.1 r) (if hk : r.1 < k then pJ.1 ⟨r.1, hk⟩ else pJ.2)) *
            (E pI.2 pJ.2 * E pI.2 jend) := by
          simp_rw [Fintype.sum_prod_type]
          trans (∑ i_last : Fin n, ∑ I : Fin (k + 1) → Fin n, ∑ jmid : Fin n, ∑ J : Fin k → Fin n,
            (∏ r : Fin (k + 1),
              E (I r) (if h0 : r.1 = 0 then j0 else J ⟨r.1 - 1, by omega⟩) *
              E (I r) (if hk : r.1 < k then J ⟨r.1, hk⟩ else jmid)) *
            (E i_last jmid * E i_last jend))
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ I' : Fin (k + 2) → Fin n, ∑ J' : Fin (k + 1) → Fin n,
            ∏ r : Fin (k + 2),
              E (I' r) (if h0 : r.1 = 0 then j0 else J' ⟨r.1 - 1, by omega⟩) *
              E (I' r) (if hk : r.1 < k + 1 then J' ⟨r.1, hk⟩ else jend) := by
          refine Fintype.sum_equiv eI _ _ fun ⟨I, i_last⟩ => ?_
          refine Fintype.sum_equiv eJ _ _ fun ⟨J, jmid⟩ => ?_
          conv_rhs => rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun r _ => ?_
            have hI : eI (I, i_last) r.castSucc = I r := by
              simp only [eI, Equiv.coe_fn_mk, Fin.snoc_castSucc]
            rw [hI]
            congr 1
            · congr 1
              by_cases h0 : r.1 = 0
              · simp [h0]
              · simp only [Fin.val_castSucc, h0, ↓reduceDIte]
                have hlt : r.1 - 1 < k := by omega
                have hidx : (⟨r.1 - 1, by omega⟩ : Fin (k + 1)) = (⟨r.1 - 1, hlt⟩ : Fin k).castSucc := rfl
                rw [hidx]; simp only [eJ, Equiv.coe_fn_mk, Fin.snoc_castSucc]
            · congr 1
              have hlt1 : r.1 < k + 1 := r.2
              simp only [Fin.val_castSucc, hlt1, ↓reduceDIte]
              by_cases hk : r.1 < k
              · simp only [hk, ↓reduceDIte]
                have hidx : (⟨r.1, hlt1⟩ : Fin (k + 1)) = (⟨r.1, hk⟩ : Fin k).castSucc := rfl
                rw [hidx]; simp only [eJ, Equiv.coe_fn_mk, Fin.snoc_castSucc]
              · simp only [hk, ↓reduceDIte]
                have hidx : (⟨r.1, hlt1⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by dsimp; omega)
                rw [hidx]; simp only [eJ, Equiv.coe_fn_mk, Fin.snoc_last]
          · have hI : eI (I, i_last) (Fin.last (k + 1)) = i_last := by
              simp only [eI, Equiv.coe_fn_mk, Fin.snoc_last]
            rw [hI]
            have h0 : ¬ (Fin.last (k + 1)).1 = 0 := by simp
            have hk : ¬ (Fin.last (k + 1)).1 < k + 1 := by simp
            simp only [h0, hk, ↓reduceDIte]
            have hidx : (⟨(Fin.last (k + 1)).1 - 1, by simp⟩ : Fin (k + 1)) = Fin.last k :=
              Fin.ext (by simp)
            rw [hidx]; simp only [eJ, Equiv.coe_fn_mk, Fin.snoc_last]

private lemma trace_gram_pow_eq_walk_sum {n p : ℕ} (hp : 1 ≤ p) (E : Matrix (Fin n) (Fin n) ℝ) :
    ((Eᴴ * E) ^ p).trace =
    ∑ I : Fin p → Fin n, ∑ J : Fin p → Fin n,
      ∏ r : Fin p, E (I r) (J r) * E (I r) (J (nextIdx p hp r)) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [gram_pow_apply E k]
  let eJ : Fin n × (Fin k → Fin n) ≃ (Fin (k + 1) → Fin n) :=
    { toFun := fun q => Fin.cons q.1 q.2
      invFun := fun f => (f 0, Fin.tail f)
      left_inv := fun ⟨j0, J⟩ => by ext <;> simp
      right_inv := fun f => Fin.cons_self_tail f }
  calc (∑ j0 : Fin n, ∑ I : Fin (k + 1) → Fin n, ∑ J : Fin k → Fin n,
          ∏ r : Fin (k + 1),
            E (I r) (if h0 : r.1 = 0 then j0 else J ⟨r.1 - 1, by omega⟩) *
            E (I r) (if hk : r.1 < k then J ⟨r.1, hk⟩ else j0))
      = ∑ I : Fin (k + 1) → Fin n, ∑ q : Fin n × (Fin k → Fin n),
          ∏ r : Fin (k + 1),
            E (I r) (if h0 : r.1 = 0 then q.1 else q.2 ⟨r.1 - 1, by omega⟩) *
            E (I r) (if hk : r.1 < k then q.2 ⟨r.1, hk⟩ else q.1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Fintype.sum_prod_type]
    _ = ∑ I : Fin (k + 1) → Fin n, ∑ J : Fin (k + 1) → Fin n,
          ∏ r : Fin (k + 1), E (I r) (J r) * E (I r) (J (nextIdx (k + 1) hp r)) := by
        refine Finset.sum_congr rfl fun I _ => Fintype.sum_equiv eJ _ _ fun ⟨j0, J⟩ => ?_
        refine Finset.prod_congr rfl fun r _ => ?_
        congr 1
        · congr 1
          by_cases h0 : r.1 = 0
          · have hr0 : r = 0 := Fin.ext h0
            rw [hr0]
            simp only [Fin.val_zero, ↓reduceDIte, eJ, Equiv.coe_fn_mk, Fin.cons_zero]
          · simp only [h0, ↓reduceDIte]
            have hr_eq : r = (⟨r.1 - 1, by omega⟩ : Fin k).succ := Fin.ext (by dsimp; omega)
            conv_rhs => rw [hr_eq]
            simp only [eJ, Equiv.coe_fn_mk, Fin.cons_succ]
        · congr 1
          by_cases hk : r.1 < k
          · simp only [hk, ↓reduceDIte]
            have hnxt : nextIdx (k + 1) hp r = (⟨r.1, hk⟩ : Fin k).succ := by
              ext; simp [nextIdx, Nat.mod_eq_of_lt (show r.1 + 1 < k + 1 by omega)]
            rw [hnxt]
            simp only [eJ, Equiv.coe_fn_mk, Fin.cons_succ]
          · simp only [hk, ↓reduceDIte]
            have hnxt : nextIdx (k + 1) hp r = 0 := by
              ext; simp [nextIdx, show r.1 + 1 = k + 1 by omega]
            rw [hnxt]
            simp only [eJ, Equiv.coe_fn_mk, Fin.cons_zero]


private def canonize {p n : ℕ} (f : Fin p → Fin n) (r : Fin p) : Fin p :=
  (Finset.univ.filter fun s : Fin p => f s = f r).min' ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩

private lemma canonize_apply_eq {p n : ℕ} (f : Fin p → Fin n) (r : Fin p) :
    f (canonize f r) = f r := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun s : Fin p => f s = f r)
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
  exact (Finset.mem_filter.mp hmem).2

private lemma canonize_eq_iff {p n : ℕ} (f : Fin p → Fin n) (r1 r2 : Fin p) :
    canonize f r1 = canonize f r2 ↔ f r1 = f r2 := by
  constructor
  · intro h
    rw [← canonize_apply_eq f r1, ← canonize_apply_eq f r2, h]
  · intro h
    unfold canonize
    congr 1
    ext s
    simp [h]

private def walkMult {p : ℕ} (hp : 1 ≤ p) (α β : Fin p → Fin p) (e : Fin p × Fin p) : ℕ :=
  (Finset.univ.filter fun r : Fin p => (α r, β r) = e).card +
  (Finset.univ.filter fun r : Fin p => (α r, β (nextIdx p hp r)) = e).card

private def walkEdges {p : ℕ} (hp : 1 ≤ p) (α β : Fin p → Fin p) : Finset (Fin p × Fin p) :=
  Finset.univ.filter fun e : Fin p × Fin p => 0 < walkMult hp α β e

private lemma sum_walkMult {p : ℕ} (hp : 1 ≤ p) (α β : Fin p → Fin p) :
    ∑ e : Fin p × Fin p, walkMult hp α β e = 2 * p := by
  unfold walkMult
  rw [Finset.sum_add_distrib]
  have h1 : ∀ f : Fin p → Fin p × Fin p,
      (∑ e : Fin p × Fin p, (Finset.univ.filter fun r : Fin p => f r = e).card) = p := fun f => by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun r _ => Finset.mem_univ (f r))
    simpa using this.symm
  rw [h1 (fun r => (α r, β r)), h1 (fun r => (α r, β (nextIdx p hp r)))]
  ring

private def toBipEdge {p : ℕ} : (Fin p ⊕ Fin p) × (Fin p ⊕ Fin p) → Option (Fin p × Fin p)
  | (Sum.inl u, Sum.inr v) => some (u, v)
  | (Sum.inr v, Sum.inl u) => some (u, v)
  | _ => none

private def buildDiscTreeAcc {p : ℕ} :
    Fin p ⊕ Fin p → Finset (Fin p ⊕ Fin p) →
      List ((Fin p ⊕ Fin p) × (Fin p ⊕ Fin p)) → List (Fin p ⊕ Fin p) →
      Finset (Fin p ⊕ Fin p) × List ((Fin p ⊕ Fin p) × (Fin p ⊕ Fin p))
  | _, seen, acc, [] => (seen, acc)
  | prev, seen, acc, w :: rest =>
    if w ∈ seen then
      buildDiscTreeAcc w seen acc rest
    else
      buildDiscTreeAcc w (insert w seen) ((prev, w) :: acc) rest

private def ValidLeafStack {p : ℕ} (E : Finset (Fin p × Fin p)) (rootSeen : Finset (Fin p ⊕ Fin p)) :
    List ((Fin p ⊕ Fin p) × (Fin p ⊕ Fin p)) → Finset (Fin p ⊕ Fin p) → Prop
  | [], finalSeen => finalSeen = rootSeen
  | (u, w) :: rest, finalSeen =>
    ∃ prevSeen : Finset (Fin p ⊕ Fin p),
      finalSeen = insert w prevSeen ∧ w ∉ prevSeen ∧ u ∈ prevSeen ∧
      (∃ e ∈ E, toBipEdge (u, w) = some e) ∧
      ValidLeafStack E rootSeen rest prevSeen

private lemma validLeafStack_endpoints_mem {p : ℕ} {E : Finset (Fin p × Fin p)}
    {rootSeen : Finset (Fin p ⊕ Fin p)} :
    ∀ {es : List ((Fin p ⊕ Fin p) × (Fin p ⊕ Fin p))} {S : Finset (Fin p ⊕ Fin p)},
      ValidLeafStack E rootSeen es S →
      ∀ edge ∈ es, edge.1 ∈ S ∧ edge.2 ∈ S := by
  intro es
  induction es with
  | nil => intro S _ _ h; cases h
  | cons hd rest ih =>
    rcases hd with ⟨u, w⟩
    intro S ⟨prevSeen, hS, _, hu, _, hrest⟩ edge hedge
    rcases List.mem_cons.mp hedge with rfl | hmem
    · rw [hS]
      exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self w prevSeen⟩
    · obtain ⟨h1, h2⟩ := ih hrest edge hmem
      rw [hS]
      exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩

private lemma buildDiscTreeAcc_spec {p : ℕ} (E : Finset (Fin p × Fin p))
    (rootSeen : Finset (Fin p ⊕ Fin p)) :
    ∀ (rest : List (Fin p ⊕ Fin p)) (prev : Fin p ⊕ Fin p)
      (seen : Finset (Fin p ⊕ Fin p)) (acc : List ((Fin p ⊕ Fin p) × (Fin p ⊕ Fin p))),
      prev ∈ seen →
      ValidLeafStack E rootSeen acc seen →
      List.IsChain (fun x y => ∃ e ∈ E, toBipEdge (x, y) = some e) (prev :: rest) →
      ValidLeafStack E rootSeen (buildDiscTreeAcc prev seen acc rest).2
        (buildDiscTreeAcc prev seen acc rest).1 ∧
      seen ⊆ (buildDiscTreeAcc prev seen acc rest).1 ∧
      ∀ v ∈ rest, v ∈ (buildDiscTreeAcc prev seen acc rest).1 := by
  intro rest
  induction rest with
  | nil =>
    intro prev seen acc _ hacc _
    exact ⟨hacc, Finset.Subset.refl _, fun _ h => nomatch h⟩
  | cons w tail ih =>
    intro prev seen acc hprev hacc hchain
    have hstep : ∃ e ∈ E, toBipEdge (prev, w) = some e := by
      cases hchain with
      | cons_cons h _ => exact h
    have htail : List.IsChain (fun x y => ∃ e ∈ E, toBipEdge (x, y) = some e) (w :: tail) := by
      cases hchain with
      | cons_cons _ ht => exact ht
    unfold buildDiscTreeAcc
    by_cases hw : w ∈ seen
    · simp only [hw, ↓reduceIte]
      obtain ⟨hv, hsub, hmem⟩ := ih w seen acc hw hacc htail
      refine ⟨hv, hsub, ?_⟩
      intro v hv_mem
      rcases List.mem_cons.mp hv_mem with rfl | hv_tail
      · exact hsub hw
      · exact hmem v hv_tail
    · simp only [hw, ↓reduceIte]
      have hacc' : ValidLeafStack E rootSeen ((prev, w) :: acc) (insert w seen) :=
        ⟨seen, rfl, hw, hprev, hstep, hacc⟩
      obtain ⟨hv, hsub, hmem⟩ := ih w (insert w seen) ((prev, w) :: acc)
        (Finset.mem_insert_self w seen) hacc' htail
      refine ⟨hv, Finset.Subset.trans (Finset.subset_insert w seen) hsub, ?_⟩
      intro v hv_mem
      rcases List.mem_cons.mp hv_mem with rfl | hv_tail
      · exact hsub (Finset.mem_insert_self _ seen)
      · exact hmem v hv_tail

private lemma validLeafStack_edges_nodup {p : ℕ} {E : Finset (Fin p × Fin p)}
    {rootSeen : Finset (Fin p ⊕ Fin p)} :
    ∀ {es : List ((Fin p ⊕ Fin p) × (Fin p ⊕ Fin p))} {S : Finset (Fin p ⊕ Fin p)},
      ValidLeafStack E rootSeen es S →
      (es.filterMap toBipEdge).length = es.length ∧
      (es.filterMap toBipEdge).Nodup ∧
      (∀ e ∈ es.filterMap toBipEdge, e ∈ E) ∧
      (∀ e ∈ es.filterMap toBipEdge, Sum.inl e.1 ∈ S ∧ Sum.inr e.2 ∈ S) := by
  intro es
  induction es with
  | nil =>
    intro S _
    exact ⟨rfl, List.nodup_nil, by simp, by simp⟩
  | cons hd rest ih =>
    rcases hd with ⟨u, w⟩
    intro S ⟨prevSeen, hS, hw, hu, ⟨e, heE, hto⟩, hrest⟩
    obtain ⟨hlen, hnodup, hsub, hmemS⟩ := ih hrest
    have hfm : ((u, w) :: rest).filterMap toBipEdge = e :: rest.filterMap toBipEdge := by
      simp [hto]
    rw [hfm]
    have he_not : e ∉ rest.filterMap toBipEdge := by
      intro hin
      obtain ⟨h1, h2⟩ := hmemS e hin
      cases u with
      | inl u' =>
        cases w with
        | inl _ => simp [toBipEdge] at hto
        | inr w' => simp [toBipEdge] at hto; rcases hto with rfl; exact hw h2
      | inr u' =>
        cases w with
        | inl w' => simp [toBipEdge] at hto; rcases hto with rfl; exact hw h1
        | inr _ => simp [toBipEdge] at hto
    refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨he_not, hnodup⟩, ?_, ?_⟩
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | ht
      · exact heE
      · exact hsub e' ht
    · intro e' he'
      rw [hS]
      rcases List.mem_cons.mp he' with rfl | ht
      · cases u with
        | inl u' =>
          cases w with
          | inl _ => simp [toBipEdge] at hto
          | inr w' =>
            simp [toBipEdge] at hto; rcases hto with rfl
            exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self _ _⟩
        | inr u' =>
          cases w with
          | inl w' =>
            simp [toBipEdge] at hto; rcases hto with rfl
            exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu⟩
          | inr _ => simp [toBipEdge] at hto
      · obtain ⟨h1, h2⟩ := hmemS e' ht
        exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2⟩

private def bipWeight {p n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (φ : Fin p ⊕ Fin p → Fin n) (edge : (Fin p ⊕ Fin p) × (Fin p ⊕ Fin p)) : ℝ :=
  match edge with
  | (Sum.inl u, Sum.inr w) => 1 - (P (φ (Sum.inl u)) (φ (Sum.inr w))) ^ 2
  | (Sum.inr u, Sum.inl w) => 1 - (P (φ (Sum.inl w)) (φ (Sum.inr u))) ^ 2
  | _ => 1

private lemma bipWeight_nonneg {p n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : ∀ i j, |P i j| ≤ 1)
    (φ : Fin p ⊕ Fin p → Fin n) (edge : (Fin p ⊕ Fin p) × (Fin p ⊕ Fin p)) :
    0 ≤ bipWeight P φ edge := by
  have hsq : ∀ i j : Fin n, (P i j) ^ 2 ≤ 1 := fun i j => by
    have := hP i j
    rw [← sq_abs]
    nlinarith [abs_nonneg (P i j)]
  rcases edge with ⟨u, w⟩
  cases u with
  | inl u' =>
    cases w with
    | inl w' => simp [bipWeight]
    | inr w' => simp only [bipWeight]; linarith [hsq (φ (Sum.inl u')) (φ (Sum.inr w'))]
  | inr u' =>
    cases w with
    | inl w' => simp only [bipWeight]; linarith [hsq (φ (Sum.inl w')) (φ (Sum.inr u'))]
    | inr w' => simp [bipWeight]

private def extAssign {p n : ℕ} (S : Finset (Fin p ⊕ Fin p)) (d0 : Fin n) (φ : S → Fin n) :
    Fin p ⊕ Fin p → Fin n :=
  fun x => if hx : x ∈ S then φ ⟨x, hx⟩ else d0

private lemma peel_leafStack_sum {p n : ℕ} (d0 : Fin n) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ i j, |P i j| ≤ 1) (v : ℝ) (hv : 0 ≤ v)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, (1 - (P i j) ^ 2) ≤ v)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, (1 - (P i j) ^ 2) ≤ v)
    (E : Finset (Fin p × Fin p)) (rootSeen : Finset (Fin p ⊕ Fin p)) :
    ∀ (es : List ((Fin p ⊕ Fin p) × (Fin p ⊕ Fin p))) (S : Finset (Fin p ⊕ Fin p)),
      ValidLeafStack E rootSeen es S →
      (∑ φ : S → Fin n, (es.map (bipWeight P (extAssign S d0 φ))).prod) ≤
        (n : ℝ) ^ rootSeen.card * v ^ es.length := by
  intro es
  induction es with
  | nil =>
    intro S hS
    have hEq : S = rootSeen := hS
    subst hEq
    simp only [List.map_nil, List.prod_nil, List.length_nil, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, mul_one, pow_zero,
      Nat.cast_pow, le_refl]
  | cons hd rest ih =>
    rcases hd with ⟨u, w⟩
    intro S ⟨prevSeen, hS, hw, hu, ⟨e, _, hto⟩, hrest⟩
    subst hS
    let splitE : (prevSeen → Fin n) × Fin n ≃ (↑(insert w prevSeen) → Fin n) :=
      { toFun := fun q x =>
          if hx : x.1 = w then q.2
          else q.1 ⟨x.1, by
            have hmem := x.2
            rw [Finset.mem_insert] at hmem
            exact hmem.resolve_left hx⟩
        invFun := fun φ =>
          (fun y => φ ⟨y.1, Finset.mem_insert_of_mem y.2⟩, φ ⟨w, Finset.mem_insert_self w prevSeen⟩)
        left_inv := fun ⟨ψ, c⟩ => by
          ext y
          · have hyw : y.1 ≠ w := fun hc => hw (hc ▸ y.2)
            simp [hyw]
          · simp
        right_inv := fun φ => by
          ext ⟨x, hx⟩
          by_cases hxw : x = w
          · subst hxw; simp
          · simp [hxw] }
    rw [← Fintype.sum_equiv splitE _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hrest_indep : ∀ (ψ : prevSeen → Fin n) (c : Fin n),
        (rest.map (bipWeight P (extAssign (insert w prevSeen) d0 (splitE (ψ, c))))).prod =
        (rest.map (bipWeight P (extAssign prevSeen d0 ψ))).prod := by
      intro ψ c
      congr 1
      refine List.map_congr_left fun edge hedge => ?_
      obtain ⟨h1, h2⟩ := validLeafStack_endpoints_mem hrest edge hedge
      have heq_on : ∀ z : Fin p ⊕ Fin p, z ∈ prevSeen →
          extAssign (insert w prevSeen) d0 (splitE (ψ, c)) z = extAssign prevSeen d0 ψ z := by
        intro z hz
        have hzw : z ≠ w := fun hc => hw (hc ▸ hz)
        simp [extAssign, hz, Finset.mem_insert_of_mem hz, splitE, hzw]
      rcases edge with ⟨a, b⟩
      cases a <;> cases b <;> simp [bipWeight, heq_on _ h1, heq_on _ h2]
    have hhd_sum : ∀ (ψ : prevSeen → Fin n),
        (∑ c : Fin n, bipWeight P (extAssign (insert w prevSeen) d0 (splitE (ψ, c))) (u, w)) ≤ v := by
      intro ψ
      have huw : u ≠ w := fun hc => hw (hc ▸ hu)
      have hu_eq : ∀ c : Fin n,
          extAssign (insert w prevSeen) d0 (splitE (ψ, c)) u = ψ ⟨u, hu⟩ := fun c => by
        simp [extAssign, Finset.mem_insert_of_mem hu, splitE, huw]
      have hw_eq : ∀ c : Fin n,
          extAssign (insert w prevSeen) d0 (splitE (ψ, c)) w = c := fun c => by
        simp [extAssign, Finset.mem_insert_self w prevSeen, splitE]
      cases u with
      | inl u' =>
        cases w with
        | inl _ => simp [toBipEdge] at hto
        | inr w' =>
          simp only [bipWeight, hu_eq, hw_eq]
          exact hrow (ψ ⟨Sum.inl u', hu⟩)
      | inr u' =>
        cases w with
        | inl w' =>
          simp only [bipWeight, hu_eq, hw_eq]
          exact hcol (ψ ⟨Sum.inr u', hu⟩)
        | inr _ => simp [toBipEdge] at hto
    have hstep_sum : ∀ ψ : prevSeen → Fin n,
        (∑ c : Fin n, (((u, w) :: rest).map (bipWeight P (extAssign (insert w prevSeen) d0 (splitE (ψ, c))))).prod) ≤
        (rest.map (bipWeight P (extAssign prevSeen d0 ψ))).prod * v := by
      intro ψ
      simp only [List.map_cons, List.prod_cons]
      simp_rw [hrest_indep ψ, mul_comm (bipWeight _ _ (u, w)), ← Finset.mul_sum]
      have hprod_nn : 0 ≤ (rest.map (bipWeight P (extAssign prevSeen d0 ψ))).prod :=
        List.prod_nonneg fun x hx => by
          obtain ⟨edge, _, rfl⟩ := List.mem_map.mp hx
          exact bipWeight_nonneg hP _ edge
      exact mul_le_mul_of_nonneg_left (hhd_sum ψ) hprod_nn
    calc (∑ ψ : prevSeen → Fin n, ∑ c : Fin n,
            (((u, w) :: rest).map (bipWeight P (extAssign (insert w prevSeen) d0 (splitE (ψ, c))))).prod)
        ≤ ∑ ψ : prevSeen → Fin n, (rest.map (bipWeight P (extAssign prevSeen d0 ψ))).prod * v :=
          Finset.sum_le_sum fun ψ _ => hstep_sum ψ
      _ = (∑ ψ : prevSeen → Fin n, (rest.map (bipWeight P (extAssign prevSeen d0 ψ))).prod) * v := by
          rw [← Finset.sum_mul]
      _ ≤ ((n : ℝ) ^ rootSeen.card * v ^ rest.length) * v :=
          mul_le_mul_of_nonneg_right (ih prevSeen hrest) hv
      _ = (n : ℝ) ^ rootSeen.card * v ^ ((u, w) :: rest).length := by
          simp only [List.length_cons, pow_succ]; ring

private def walkSeq {p : ℕ} (hp : 1 ≤ p) (α β : Fin p → Fin p) : List (Fin p ⊕ Fin p) :=
  (List.finRange p).flatMap fun r => [Sum.inl (α r), Sum.inr (β (nextIdx p hp r))]

private lemma walkSeq_chain {p : ℕ} (hp : 1 ≤ p) (α β : Fin p → Fin p) :
    List.IsChain (fun x y => ∃ e ∈ walkEdges hp α β, toBipEdge (x, y) = some e)
      (Sum.inr (β ⟨0, hp⟩) :: walkSeq hp α β) := by
  have hmem1 : ∀ r : Fin p, (α r, β r) ∈ walkEdges hp α β := fun r => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hpos : 0 < (Finset.univ.filter fun s : Fin p => (α s, β s) = (α r, β r)).card :=
      Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
    exact Nat.add_pos_left hpos _
  have hmem2 : ∀ r : Fin p, (α r, β (nextIdx p hp r)) ∈ walkEdges hp α β := fun r => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hpos : 0 < (Finset.univ.filter fun s : Fin p => (α s, β (nextIdx p hp s)) = (α r, β (nextIdx p hp r))).card :=
      Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
    exact Nat.add_pos_right _ hpos
  have hgen : ∀ (k : ℕ) (hk : k ≤ p),
      List.IsChain (fun x y => ∃ e ∈ walkEdges hp α β, toBipEdge (x, y) = some e)
        (Sum.inr (β ⟨k % p, Nat.mod_lt _ (by omega)⟩) ::
          ((List.finRange p).drop k).flatMap fun r => [Sum.inl (α r), Sum.inr (β (nextIdx p hp r))]) := by
    intro k
    induction hdiff : p - k generalizing k with
    | zero =>
      intro hk
      have hkp : k = p := by omega
      rw [hkp]
      have hdrop : (List.finRange p).drop p = [] := by
        rw [List.drop_eq_nil_iff, List.length_finRange]
      rw [hdrop, List.flatMap_nil]
      exact List.IsChain.singleton _
    | succ d ih =>
      intro hk
      have hklt : k < p := by omega
      let rk : Fin p := ⟨k, hklt⟩
      have hdrop : (List.finRange p).drop k = rk :: (List.finRange p).drop (k + 1) := by
        have hlen : k < (List.finRange p).length := by simp [hklt]
        rw [← List.cons_getElem_drop_succ (h := hlen)]
        congr 1
        simp [rk]
      rw [hdrop, List.flatMap_cons]
      simp only [List.cons_append, List.nil_append]
      have hmodk : (⟨k % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = rk := Fin.ext (by dsimp [rk]; exact Nat.mod_eq_of_lt hklt)
      have hmodk1 : nextIdx p hp rk = ⟨(k + 1) % p, Nat.mod_lt _ (by omega)⟩ := rfl
      rw [hmodk, hmodk1]
      refine List.IsChain.cons_cons ⟨(α rk, β rk), hmem1 rk, rfl⟩ ?_
      refine List.IsChain.cons_cons ⟨(α rk, β (nextIdx p hp rk)), hmem2 rk, rfl⟩ ?_
      rw [← hmodk1]
      exact ih (k + 1) (by omega) (by omega)
  have h0 := hgen 0 (Nat.zero_le p)
  simpa [walkSeq] using h0

private def concMult {n p : ℕ} (hp : 1 ≤ p) (w : (Fin p → Fin n) × (Fin p → Fin n))
    (e : Fin n × Fin n) : ℕ :=
  (Finset.univ.filter fun r : Fin p => (w.1 r, w.2 r) = e).card +
  (Finset.univ.filter fun r : Fin p => (w.1 r, w.2 (nextIdx p hp r)) = e).card

private def walkPat {n p : ℕ} (w : (Fin p → Fin n) × (Fin p → Fin n)) :
    (Fin p → Fin p) × (Fin p → Fin p) :=
  (canonize w.1, canonize w.2)

private lemma fiber_expect_bound {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : ∀ i j, |P i j| ≤ 1)
    (v : ℝ) (hv1 : 1 ≤ v)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, (1 - (P i j) ^ 2) ≤ v)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, (1 - (P i j) ^ 2) ≤ v)
    (ab : (Fin p → Fin p) × (Fin p → Fin p)) :
    (∑ w ∈ Finset.univ.filter (fun w => walkPat w = ab),
      ∏ e : Fin n × Fin n, edgeMoment (P e.1 e.2) (concMult hp w e)) ≤
    (4 : ℝ) ^ p * (n : ℝ) * v ^ p := by
  let d0 : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩
  have hv0 : 0 ≤ v := le_trans (by norm_num) hv1
  rcases ab with ⟨α, β⟩
  by_cases hmult2 : ∀ e ∈ walkEdges hp α β, 2 ≤ walkMult hp α β e
  ·
        let r0 : Fin p ⊕ Fin p := Sum.inr (β ⟨0, hp⟩)
        let res := buildDiscTreeAcc r0 {r0} [] (walkSeq hp α β)
        set S := res.1
        set es := res.2
        have hspec := buildDiscTreeAcc_spec (walkEdges hp α β) {r0} (walkSeq hp α β) r0 {r0} []
          (Finset.mem_singleton_self r0) rfl (walkSeq_chain hp α β)
        have hvalid : ValidLeafStack (walkEdges hp α β) {r0} es S := hspec.1
        have hS_sub : ∀ r : Fin p, Sum.inl (α r) ∈ S ∧ Sum.inr (β r) ∈ S := by
          intro r
          have hmem_l : Sum.inl (α r) ∈ walkSeq hp α β := by
            unfold walkSeq
            rw [List.mem_flatMap]
            exact ⟨r, List.mem_finRange r, by simp⟩
          have hmem_r : Sum.inr (β r) ∈ S := by
            by_cases hr0 : r.1 = 0
            · have hreq : r = ⟨0, hp⟩ := Fin.ext hr0
              rw [hreq]
              exact hspec.2.1 (Finset.mem_singleton_self r0)
            · let prev : Fin p := ⟨r.1 - 1, by omega⟩
              have hnxt : nextIdx p hp prev = r := by
                ext; dsimp [nextIdx, prev]
                rw [show r.1 - 1 + 1 = r.1 by omega, Nat.mod_eq_of_lt r.2]
              have hmem : Sum.inr (β r) ∈ walkSeq hp α β := by
                unfold walkSeq
                rw [List.mem_flatMap]
                exact ⟨prev, List.mem_finRange prev, by simp [hnxt]⟩
              exact hspec.2.2 _ hmem
          exact ⟨hspec.2.2 _ hmem_l, hmem_r⟩
        obtain ⟨hfm_len, hfm_nodup, hfm_sub, _⟩ := validLeafStack_edges_nodup hvalid
        have hE_card : (walkEdges hp α β).card ≤ p := by
          have h1 : 2 * (walkEdges hp α β).card ≤ ∑ e ∈ walkEdges hp α β, walkMult hp α β e := by
            calc 2 * (walkEdges hp α β).card
                = ∑ _e ∈ walkEdges hp α β, 2 := by simp [mul_comm]
              _ ≤ ∑ e ∈ walkEdges hp α β, walkMult hp α β e :=
                  Finset.sum_le_sum fun e he => hmult2 e he
          have h2 : ∑ e ∈ walkEdges hp α β, walkMult hp α β e ≤ ∑ e : Fin p × Fin p, walkMult hp α β e :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          rw [sum_walkMult] at h2
          omega
        have hes_le_p : es.length ≤ p := by
          have hcard : (es.filterMap toBipEdge).length ≤ (walkEdges hp α β).card := by
            rw [← List.toFinset_card_of_nodup hfm_nodup]
            exact Finset.card_le_card fun e he => hfm_sub e (List.mem_toFinset.mp he)
          omega
        let toPhi : (Fin p → Fin n) × (Fin p → Fin n) → (S → Fin n) := fun w x =>
          match x.1 with
          | Sum.inl u => w.1 u
          | Sum.inr v => w.2 v
        have htoPhi_inj : Set.InjOn toPhi ↑(Finset.univ.filter fun w : (Fin p → Fin n) × (Fin p → Fin n) => walkPat w = (α, β)) := by
          intro w1 hw1 w2 hw2 heq
          have h1 : canonize w1.1 = α ∧ canonize w1.2 = β := Prod.mk.inj (Finset.mem_filter.mp hw1).2
          have h2 : canonize w2.1 = α ∧ canonize w2.2 = β := Prod.mk.inj (Finset.mem_filter.mp hw2).2
          refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
          · have hm := (hS_sub r).1
            have hval := congrFun heq ⟨Sum.inl (α r), hm⟩
            dsimp [toPhi] at hval
            rw [← canonize_apply_eq w1.1 r, h1.1, ← canonize_apply_eq w2.1 r, h2.1]
            exact hval
          · have hm := (hS_sub r).2
            have hval := congrFun heq ⟨Sum.inr (β r), hm⟩
            dsimp [toPhi] at hval
            rw [← canonize_apply_eq w1.2 r, h1.2, ← canonize_apply_eq w2.2 r, h2.2]
            exact hval
        have hwalk_le : ∀ w ∈ Finset.univ.filter (fun w => walkPat w = (α, β)),
            (∏ e : Fin n × Fin n, edgeMoment (P e.1 e.2) (concMult hp w e)) ≤
            (4 : ℝ) ^ p * (es.map (bipWeight P (extAssign S d0 (toPhi w)))).prod := by
          intro w hw
          have hw_pat : canonize w.1 = α ∧ canonize w.2 = β := Prod.mk.inj (Finset.mem_filter.mp hw).2
          let mapE : Fin p × Fin p → Fin n × Fin n := fun e => (w.1 e.1, w.2 e.2)
          have hmapE_inj : Set.InjOn mapE (walkEdges hp α β) := by
            intro e1 he1 e2 he2 heq
            have hpair := Prod.mk.inj heq
            have he1_ex : ∃ r1 s1 : Fin p, e1.1 = α r1 ∧ e1.2 = β s1 := by
              have hpos := (Finset.mem_filter.mp he1).2
              unfold walkMult at hpos
              by_cases hA : 0 < (Finset.univ.filter fun r : Fin p => (α r, β r) = e1).card
              · obtain ⟨r, hr⟩ := Finset.card_pos.mp hA
                have hmk := Prod.mk.inj (Finset.mem_filter.mp hr).2
                exact ⟨r, r, hmk.1.symm, hmk.2.symm⟩
              · have hB : 0 < (Finset.univ.filter fun r : Fin p => (α r, β (nextIdx p hp r)) = e1).card := by omega
                obtain ⟨r, hr⟩ := Finset.card_pos.mp hB
                have hmk := Prod.mk.inj (Finset.mem_filter.mp hr).2
                exact ⟨r, nextIdx p hp r, hmk.1.symm, hmk.2.symm⟩
            have he2_ex : ∃ r2 s2 : Fin p, e2.1 = α r2 ∧ e2.2 = β s2 := by
              have hpos := (Finset.mem_filter.mp he2).2
              unfold walkMult at hpos
              by_cases hA : 0 < (Finset.univ.filter fun r : Fin p => (α r, β r) = e2).card
              · obtain ⟨r, hr⟩ := Finset.card_pos.mp hA
                have hmk := Prod.mk.inj (Finset.mem_filter.mp hr).2
                exact ⟨r, r, hmk.1.symm, hmk.2.symm⟩
              · have hB : 0 < (Finset.univ.filter fun r : Fin p => (α r, β (nextIdx p hp r)) = e2).card := by omega
                obtain ⟨r, hr⟩ := Finset.card_pos.mp hB
                have hmk := Prod.mk.inj (Finset.mem_filter.mp hr).2
                exact ⟨r, nextIdx p hp r, hmk.1.symm, hmk.2.symm⟩
            obtain ⟨r1, s1, h1a, h1b⟩ := he1_ex
            obtain ⟨r2, s2, h2a, h2b⟩ := he2_ex
            have hL : e1.1 = e2.1 := by
              have h1 : w.1 r1 = w.1 r2 := by
                rw [← canonize_apply_eq w.1 r1, ← canonize_apply_eq w.1 r2, hw_pat.1, ← h1a, ← h2a]
                exact hpair.1
              have h2 := (canonize_eq_iff w.1 r1 r2).mpr h1
              rw [hw_pat.1] at h2
              rw [h1a, h2a, h2]
            have hR : e1.2 = e2.2 := by
              have h1 : w.2 s1 = w.2 s2 := by
                rw [← canonize_apply_eq w.2 s1, ← canonize_apply_eq w.2 s2, hw_pat.2, ← h1b, ← h2b]
                exact hpair.2
              have h2 := (canonize_eq_iff w.2 s1 s2).mpr h1
              rw [hw_pat.2] at h2
              rw [h1b, h2b, h2]
            exact Prod.ext hL hR
          have hmult_eq : ∀ e ∈ walkEdges hp α β, concMult hp w (mapE e) = walkMult hp α β e := by
            intro e he
            have he_ex : ∃ r0 s0 : Fin p, e.1 = α r0 ∧ e.2 = β s0 := by
              have hpos := (Finset.mem_filter.mp he).2
              unfold walkMult at hpos
              by_cases hA : 0 < (Finset.univ.filter fun r : Fin p => (α r, β r) = e).card
              · obtain ⟨r, hr⟩ := Finset.card_pos.mp hA
                have hmk := Prod.mk.inj (Finset.mem_filter.mp hr).2
                exact ⟨r, r, hmk.1.symm, hmk.2.symm⟩
              · have hB : 0 < (Finset.univ.filter fun r : Fin p => (α r, β (nextIdx p hp r)) = e).card := by omega
                obtain ⟨r, hr⟩ := Finset.card_pos.mp hB
                have hmk := Prod.mk.inj (Finset.mem_filter.mp hr).2
                exact ⟨r, nextIdx p hp r, hmk.1.symm, hmk.2.symm⟩
            obtain ⟨r0, s0, hr0, hs0⟩ := he_ex
            have hiff1 : ∀ r : Fin p, (w.1 r, w.2 r) = mapE e ↔ (α r, β r) = e := fun r => by
              simp only [mapE, Prod.ext_iff]
              constructor
              · rintro ⟨ha, hb⟩
                have ha' : w.1 r = w.1 r0 := by
                  rw [← canonize_apply_eq w.1 r0, hw_pat.1, ← hr0]; exact ha
                have hb' : w.2 r = w.2 s0 := by
                  rw [← canonize_apply_eq w.2 s0, hw_pat.2, ← hs0]; exact hb
                exact ⟨by rw [hr0, ← hw_pat.1]; exact (canonize_eq_iff w.1 r r0).mpr ha',
                       by rw [hs0, ← hw_pat.2]; exact (canonize_eq_iff w.2 r s0).mpr hb'⟩
              · rintro ⟨ha, hb⟩
                exact ⟨by rw [← canonize_apply_eq w.1 r, hw_pat.1, ha],
                       by rw [← canonize_apply_eq w.2 r, hw_pat.2, hb]⟩
            have hiff2 : ∀ r : Fin p, (w.1 r, w.2 (nextIdx p hp r)) = mapE e ↔ (α r, β (nextIdx p hp r)) = e := fun r => by
              simp only [mapE, Prod.ext_iff]
              constructor
              · rintro ⟨ha, hb⟩
                have ha' : w.1 r = w.1 r0 := by
                  rw [← canonize_apply_eq w.1 r0, hw_pat.1, ← hr0]; exact ha
                have hb' : w.2 (nextIdx p hp r) = w.2 s0 := by
                  rw [← canonize_apply_eq w.2 s0, hw_pat.2, ← hs0]; exact hb
                exact ⟨by rw [hr0, ← hw_pat.1]; exact (canonize_eq_iff w.1 r r0).mpr ha',
                       by rw [hs0, ← hw_pat.2]; exact (canonize_eq_iff w.2 (nextIdx p hp r) s0).mpr hb'⟩
              · rintro ⟨ha, hb⟩
                exact ⟨by rw [← canonize_apply_eq w.1 r, hw_pat.1, ha],
                       by rw [← canonize_apply_eq w.2 (nextIdx p hp r), hw_pat.2, hb]⟩
            simp only [concMult, walkMult, hiff1, hiff2]
          have houtside : ∀ c : Fin n × Fin n, c ∉ (walkEdges hp α β).image mapE → concMult hp w c = 0 := by
            intro c hc
            by_contra hne
            have hpos : 0 < concMult hp w c := Nat.pos_of_ne_zero hne
            unfold concMult at hpos
            apply hc
            by_cases hA : 0 < (Finset.univ.filter fun r : Fin p => (w.1 r, w.2 r) = c).card
            · obtain ⟨r, hr⟩ := Finset.card_pos.mp hA
              have hrc : (w.1 r, w.2 r) = c := (Finset.mem_filter.mp hr).2
              refine Finset.mem_image.mpr ⟨(α r, β r), ?_, ?_⟩
              · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have hpos : 0 < (Finset.univ.filter fun s : Fin p => (α s, β s) = (α r, β r)).card :=
                  Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
                exact Nat.add_pos_left hpos _
              · simp only [mapE, ← hw_pat.1, ← hw_pat.2, canonize_apply_eq, hrc]
            · have hB : 0 < (Finset.univ.filter fun r : Fin p => (w.1 r, w.2 (nextIdx p hp r)) = c).card := by omega
              obtain ⟨r, hr⟩ := Finset.card_pos.mp hB
              have hrc : (w.1 r, w.2 (nextIdx p hp r)) = c := (Finset.mem_filter.mp hr).2
              refine Finset.mem_image.mpr ⟨(α r, β (nextIdx p hp r)), ?_, ?_⟩
              · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have hpos : 0 < (Finset.univ.filter fun s : Fin p => (α s, β (nextIdx p hp s)) = (α r, β (nextIdx p hp r))).card :=
                  Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
                exact Nat.add_pos_right _ hpos
              · simp only [mapE, ← hw_pat.1, ← hw_pat.2, canonize_apply_eq, hrc]
          have hprod_eq : (∏ c : Fin n × Fin n, edgeMoment (P c.1 c.2) (concMult hp w c)) =
              ∏ e ∈ walkEdges hp α β, edgeMoment (P (mapE e).1 (mapE e).2) (walkMult hp α β e) := by
            rw [← Finset.prod_subset (Finset.subset_univ ((walkEdges hp α β).image mapE))]
            · rw [Finset.prod_image hmapE_inj]
              exact Finset.prod_congr rfl fun e he => by rw [hmult_eq e he]
            · intro c _ hc; rw [houtside c hc, edgeMoment_zero]
          rw [hprod_eq]
          have habs_le : |∏ e ∈ walkEdges hp α β, edgeMoment (P (mapE e).1 (mapE e).2) (walkMult hp α β e)| ≤
              (4 : ℝ) ^ p * ∏ e ∈ walkEdges hp α β, (1 - (P (mapE e).1 (mapE e).2) ^ 2) := by
            rw [Finset.abs_prod]
            calc (∏ e ∈ walkEdges hp α β, |edgeMoment (P (mapE e).1 (mapE e).2) (walkMult hp α β e)|)
                ≤ ∏ e ∈ walkEdges hp α β, ((2 : ℝ) ^ (walkMult hp α β e - 2) * (1 - (P (mapE e).1 (mapE e).2) ^ 2)) :=
                  Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                    fun e he => abs_edgeMoment_ge_two (hP _ _) (hmult2 e he)
              _ = (∏ e ∈ walkEdges hp α β, (2 : ℝ) ^ (walkMult hp α β e - 2)) *
                    ∏ e ∈ walkEdges hp α β, (1 - (P (mapE e).1 (mapE e).2) ^ 2) :=
                  Finset.prod_mul_distrib
              _ ≤ (4 : ℝ) ^ p * ∏ e ∈ walkEdges hp α β, (1 - (P (mapE e).1 (mapE e).2) ^ 2) := by
                  have hnn : 0 ≤ ∏ e ∈ walkEdges hp α β, (1 - (P (mapE e).1 (mapE e).2) ^ 2) :=
                    Finset.prod_nonneg fun e _ => by
                      have := hP (mapE e).1 (mapE e).2; rw [← sq_abs]; nlinarith [abs_nonneg (P (mapE e).1 (mapE e).2)]
                  refine mul_le_mul_of_nonneg_right ?_ hnn
                  rw [Finset.prod_pow_eq_pow_sum]
                  have hexp : ∑ e ∈ walkEdges hp α β, (walkMult hp α β e - 2) ≤ 2 * p := by
                    calc ∑ e ∈ walkEdges hp α β, (walkMult hp α β e - 2)
                        ≤ ∑ e ∈ walkEdges hp α β, walkMult hp α β e :=
                          Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
                      _ ≤ ∑ e : Fin p × Fin p, walkMult hp α β e :=
                          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                      _ = 2 * p := sum_walkMult hp α β
                  have h4 : (4 : ℝ) ^ p = (2 : ℝ) ^ (2 * p) := by rw [pow_mul]; norm_num
                  rw [h4]
                  exact pow_le_pow_right₀ (by norm_num) hexp
          have htree_prod_eq :
              (es.map (bipWeight P (extAssign S d0 (toPhi w)))).prod =
              ∏ e ∈ (es.filterMap toBipEdge).toFinset, (1 - (P (mapE e).1 (mapE e).2) ^ 2) := by
            rw [List.prod_toFinset _ hfm_nodup]
            have hmatch : ∀ (l : List ((Fin p ⊕ Fin p) × (Fin p ⊕ Fin p))),
                (∀ edge ∈ l, edge.1 ∈ S ∧ edge.2 ∈ S ∧ ∃ e, toBipEdge edge = some e) →
                (l.map (bipWeight P (extAssign S d0 (toPhi w)))).prod =
                ((l.filterMap toBipEdge).map fun e => 1 - (P (mapE e).1 (mapE e).2) ^ 2).prod := by
              intro l
              induction l with
              | nil => intro _; simp
              | cons edge tl ihl =>
                intro hl
                obtain ⟨h1, h2, e, hto⟩ := hl edge List.mem_cons_self
                simp only [List.map_cons, List.prod_cons, List.filterMap_cons, hto]
                congr 1
                · rcases edge with ⟨u, v'⟩
                  cases u with
                  | inl u' =>
                    cases v' with
                    | inl _ => simp [toBipEdge] at hto
                    | inr v'' =>
                      simp [toBipEdge] at hto; rcases hto with rfl
                      simp [bipWeight, extAssign, h1, h2, toPhi, mapE]
                  | inr u' =>
                    cases v' with
                    | inl v'' =>
                      simp [toBipEdge] at hto; rcases hto with rfl
                      simp [bipWeight, extAssign, h1, h2, toPhi, mapE]
                    | inr _ => simp [toBipEdge] at hto
                · exact ihl fun x hx => hl x (List.mem_cons_of_mem _ hx)
            refine hmatch es fun edge hedge => ?_
            obtain ⟨h1, h2⟩ := validLeafStack_endpoints_mem hvalid edge hedge
            have hbip : ∃ e, toBipEdge edge = some e := by
              have haux : ∀ {l : List ((Fin p ⊕ Fin p) × (Fin p ⊕ Fin p))} {T : Finset (Fin p ⊕ Fin p)},
                  ValidLeafStack (walkEdges hp α β) {r0} l T →
                  ∀ x ∈ l, ∃ e, toBipEdge x = some e := by
                intro l
                induction l with
                | nil => intro _ _ _ hx; cases hx
                | cons hd tl ihl =>
                  rcases hd with ⟨a, b⟩
                  intro T ⟨_, _, _, _, ⟨e, _, hto⟩, htl⟩ x hx
                  rcases List.mem_cons.mp hx with rfl | hmem
                  · exact ⟨e, hto⟩
                  · exact ihl htl x hmem
              exact haux hvalid edge hedge
            exact ⟨h1, h2, hbip⟩
          have hdrop_le : (∏ e ∈ walkEdges hp α β, (1 - (P (mapE e).1 (mapE e).2) ^ 2)) ≤
              (es.map (bipWeight P (extAssign S d0 (toPhi w)))).prod := by
            rw [htree_prod_eq]
            have hsub : (es.filterMap toBipEdge).toFinset ⊆ walkEdges hp α β :=
              fun e he => hfm_sub e (List.mem_toFinset.mp he)
            rw [← Finset.prod_sdiff hsub]
            have h1 : ∏ e ∈ walkEdges hp α β \ (es.filterMap toBipEdge).toFinset,
                (1 - (P (mapE e).1 (mapE e).2) ^ 2) ≤ 1 :=
              Finset.prod_le_one₀
                (fun e _ => by have := hP (mapE e).1 (mapE e).2; rw [← sq_abs]; nlinarith [abs_nonneg (P (mapE e).1 (mapE e).2)])
                (fun e _ => by linarith [sq_nonneg (P (mapE e).1 (mapE e).2)])
            have h2 : 0 ≤ ∏ e ∈ (es.filterMap toBipEdge).toFinset, (1 - (P (mapE e).1 (mapE e).2) ^ 2) :=
              Finset.prod_nonneg fun e _ => by
                have := hP (mapE e).1 (mapE e).2; rw [← sq_abs]; nlinarith [abs_nonneg (P (mapE e).1 (mapE e).2)]
            nlinarith
          calc (∏ e ∈ walkEdges hp α β, edgeMoment (P (mapE e).1 (mapE e).2) (walkMult hp α β e))
              ≤ |∏ e ∈ walkEdges hp α β, edgeMoment (P (mapE e).1 (mapE e).2) (walkMult hp α β e)| := le_abs_self _
            _ ≤ (4 : ℝ) ^ p * ∏ e ∈ walkEdges hp α β, (1 - (P (mapE e).1 (mapE e).2) ^ 2) := habs_le
            _ ≤ (4 : ℝ) ^ p * (es.map (bipWeight P (extAssign S d0 (toPhi w)))).prod :=
                mul_le_mul_of_nonneg_left hdrop_le (by positivity)
        calc (∑ w ∈ Finset.univ.filter (fun w => walkPat w = (α, β)),
                ∏ e : Fin n × Fin n, edgeMoment (P e.1 e.2) (concMult hp w e))
            ≤ ∑ w ∈ Finset.univ.filter (fun w => walkPat w = (α, β)),
                (4 : ℝ) ^ p * (es.map (bipWeight P (extAssign S d0 (toPhi w)))).prod :=
              Finset.sum_le_sum fun w hw => hwalk_le w hw
          _ = (4 : ℝ) ^ p * ∑ w ∈ Finset.univ.filter (fun w => walkPat w = (α, β)),
                (es.map (bipWeight P (extAssign S d0 (toPhi w)))).prod := by rw [← Finset.mul_sum]
          _ = (4 : ℝ) ^ p * ∑ φ ∈ (Finset.univ.filter (fun w => walkPat w = (α, β))).image toPhi,
                (es.map (bipWeight P (extAssign S d0 φ))).prod := by
              congr 1
              exact (Finset.sum_image (f := fun φ => (es.map (bipWeight P (extAssign S d0 φ))).prod)
                (fun x hx y hy heq => htoPhi_inj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) heq)).symm
          _ ≤ (4 : ℝ) ^ p * ∑ φ : S → Fin n, (es.map (bipWeight P (extAssign S d0 φ))).prod := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun φ _ _ => List.prod_nonneg fun x hx => by
                  obtain ⟨edge, _, rfl⟩ := List.mem_map.mp hx
                  exact bipWeight_nonneg hP _ edge
          _ ≤ (4 : ℝ) ^ p * ((n : ℝ) ^ ({r0} : Finset (Fin p ⊕ Fin p)).card * v ^ es.length) :=
              mul_le_mul_of_nonneg_left (peel_leafStack_sum d0 P hP v hv0 hrow hcol (walkEdges hp α β) {r0} es S hvalid)
                (by positivity)
          _ ≤ (4 : ℝ) ^ p * (n : ℝ) * v ^ p := by
              simp only [Finset.card_singleton, pow_one]
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact pow_le_pow_right₀ hv1 hes_le_p
  ·
        push Not at hmult2
        obtain ⟨e₀, he₀_mem, he₀_lt⟩ := hmult2
        have he₀_pos : 0 < walkMult hp α β e₀ := (Finset.mem_filter.mp he₀_mem).2
        have he₀_one : walkMult hp α β e₀ = 1 := by omega
        have hzero : ∀ w ∈ Finset.univ.filter (fun w => walkPat w = (α, β)),
            (∏ e : Fin n × Fin n, edgeMoment (P e.1 e.2) (concMult hp w e)) = 0 := by
          intro w hw
          have hw_pat : canonize w.1 = α ∧ canonize w.2 = β := Prod.mk.inj (Finset.mem_filter.mp hw).2
          have he₀_ex : ∃ r0 s0 : Fin p, e₀.1 = α r0 ∧ e₀.2 = β s0 := by
            unfold walkMult at he₀_pos
            by_cases hA : 0 < (Finset.univ.filter fun r : Fin p => (α r, β r) = e₀).card
            · obtain ⟨r, hr⟩ := Finset.card_pos.mp hA
              have hmk := Prod.mk.inj (Finset.mem_filter.mp hr).2
              exact ⟨r, r, hmk.1.symm, hmk.2.symm⟩
            · have hB : 0 < (Finset.univ.filter fun r : Fin p => (α r, β (nextIdx p hp r)) = e₀).card := by omega
              obtain ⟨r, hr⟩ := Finset.card_pos.mp hB
              have hmk := Prod.mk.inj (Finset.mem_filter.mp hr).2
              exact ⟨r, nextIdx p hp r, hmk.1.symm, hmk.2.symm⟩
          obtain ⟨r0, s0, hr0, hs0⟩ := he₀_ex
          let c₀ : Fin n × Fin n := (w.1 e₀.1, w.2 e₀.2)
          have hconc1 : concMult hp w c₀ = 1 := by
            have hiff1 : ∀ r : Fin p, (w.1 r, w.2 r) = c₀ ↔ (α r, β r) = e₀ := fun r => by
              simp only [c₀, Prod.ext_iff]
              constructor
              · rintro ⟨ha, hb⟩
                have ha' : w.1 r = w.1 r0 := by rw [← canonize_apply_eq w.1 r0, hw_pat.1, ← hr0]; exact ha
                have hb' : w.2 r = w.2 s0 := by rw [← canonize_apply_eq w.2 s0, hw_pat.2, ← hs0]; exact hb
                exact ⟨by rw [hr0, ← hw_pat.1]; exact (canonize_eq_iff w.1 r r0).mpr ha',
                       by rw [hs0, ← hw_pat.2]; exact (canonize_eq_iff w.2 r s0).mpr hb'⟩
              · rintro ⟨ha, hb⟩
                exact ⟨by rw [← canonize_apply_eq w.1 r, hw_pat.1, ha],
                       by rw [← canonize_apply_eq w.2 r, hw_pat.2, hb]⟩
            have hiff2 : ∀ r : Fin p, (w.1 r, w.2 (nextIdx p hp r)) = c₀ ↔ (α r, β (nextIdx p hp r)) = e₀ := fun r => by
              simp only [c₀, Prod.ext_iff]
              constructor
              · rintro ⟨ha, hb⟩
                have ha' : w.1 r = w.1 r0 := by rw [← canonize_apply_eq w.1 r0, hw_pat.1, ← hr0]; exact ha
                have hb' : w.2 (nextIdx p hp r) = w.2 s0 := by rw [← canonize_apply_eq w.2 s0, hw_pat.2, ← hs0]; exact hb
                exact ⟨by rw [hr0, ← hw_pat.1]; exact (canonize_eq_iff w.1 r r0).mpr ha',
                       by rw [hs0, ← hw_pat.2]; exact (canonize_eq_iff w.2 (nextIdx p hp r) s0).mpr hb'⟩
              · rintro ⟨ha, hb⟩
                exact ⟨by rw [← canonize_apply_eq w.1 r, hw_pat.1, ha],
                       by rw [← canonize_apply_eq w.2 (nextIdx p hp r), hw_pat.2, hb]⟩
            have : concMult hp w c₀ = walkMult hp α β e₀ := by simp only [concMult, walkMult, hiff1, hiff2]
            rw [this, he₀_one]
          exact Finset.prod_eq_zero (Finset.mem_univ c₀) (by rw [hconc1, edgeMoment_one])
        rw [Finset.sum_eq_zero hzero]
        positivity

theorem exists_signMatrix_trace_rounding {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : ∀ i j, |P i j| ≤ 1)
    (v : ℝ) (hv1 : 1 ≤ v)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, (1 - (P i j) ^ 2) ≤ v)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, (1 - (P i j) ^ 2) ≤ v) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, isSignMatrix n X ∧
      sigmaMax n hn (X - P) ≤ (2 * (p : ℝ)) * (n : ℝ) ^ (1 / (2 * (p : ℝ))) * Real.sqrt v := by
  have hv0 : 0 ≤ v := le_trans (by norm_num) hv1
  have hexp_bound :
      (∑ ω : ProbSpace n, prob P ω * (((errMat P ω)ᴴ * errMat P ω) ^ p).trace) ≤
        (2 * (p : ℝ)) ^ (2 * p) * (n : ℝ) * v ^ p := by
    have hswap :
        (∑ ω : ProbSpace n, prob P ω * (((errMat P ω)ᴴ * errMat P ω) ^ p).trace) =
        ∑ w : (Fin p → Fin n) × (Fin p → Fin n),
          ∑ ω : ProbSpace n, prob P ω *
            ∏ r : Fin p, errMat P ω (w.1 r) (w.2 r) * errMat P ω (w.1 r) (w.2 (nextIdx p hp r)) := by
      simp_rw [trace_gram_pow_eq_walk_sum hp, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcomm : (∑ I : Fin p → Fin n, ∑ ω : ProbSpace n, ∑ J : Fin p → Fin n,
            prob P ω * ∏ r : Fin p, errMat P ω (I r) (J r) * errMat P ω (I r) (J (nextIdx p hp r))) =
          ∑ I : Fin p → Fin n, ∑ J : Fin p → Fin n, ∑ ω : ProbSpace n,
            prob P ω * ∏ r : Fin p, errMat P ω (I r) (J r) * errMat P ω (I r) (J (nextIdx p hp r)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hcomm]
      symm
      exact Fintype.sum_prod_type _
    rw [hswap]
    have hprod_conc : ∀ (ω : ProbSpace n) (w : (Fin p → Fin n) × (Fin p → Fin n)),
        (∏ r : Fin p, errMat P ω (w.1 r) (w.2 r) * errMat P ω (w.1 r) (w.2 (nextIdx p hp r))) =
        ∏ e : Fin n × Fin n, (errMat P ω e.1 e.2) ^ (concMult hp w e) := by
      intro ω w
      rw [Finset.prod_mul_distrib]
      have hfib : ∀ f : Fin p → Fin n × Fin n,
          (∏ r : Fin p, errMat P ω (f r).1 (f r).2) =
          ∏ e : Fin n × Fin n, (errMat P ω e.1 e.2) ^ (Finset.univ.filter fun r : Fin p => f r = e).card := fun f => by
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun e _ => ?_
        have heq : ∀ r ∈ Finset.univ.filter (fun r : Fin p => f r = e),
            errMat P ω (f r).1 (f r).2 = errMat P ω e.1 e.2 := by
          intro r hr; rw [(Finset.mem_filter.mp hr).2]
        rw [Finset.prod_congr rfl heq, Finset.prod_const]
      rw [hfib (fun r => (w.1 r, w.2 r)), hfib (fun r => (w.1 r, w.2 (nextIdx p hp r))),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      simp only [concMult, pow_add]
    simp_rw [hprod_conc, expect_prod_pow]
    rw [← Finset.sum_fiberwise_of_maps_to (g := walkPat) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    calc (∑ ab : (Fin p → Fin p) × (Fin p → Fin p),
            ∑ w ∈ Finset.univ.filter (fun w => walkPat w = ab),
              ∏ e : Fin n × Fin n, edgeMoment (P e.1 e.2) (concMult hp w e))
        ≤ ∑ _ab : (Fin p → Fin p) × (Fin p → Fin p), ((4 : ℝ) ^ p * (n : ℝ) * v ^ p) :=
          Finset.sum_le_sum fun ab _ => fiber_expect_bound hn hp P hP v hv1 hrow hcol ab
      _ = (2 * (p : ℝ)) ^ (2 * p) * (n : ℝ) * v ^ p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
          have hpow : ((p : ℝ) ^ p * (p : ℝ) ^ p) * (4 : ℝ) ^ p = (2 * (p : ℝ)) ^ (2 * p) := by
            calc ((p : ℝ) ^ p * (p : ℝ) ^ p) * (4 : ℝ) ^ p
                = (p : ℝ) ^ (p + p) * ((2 : ℝ) ^ 2) ^ p := by rw [← pow_add]; norm_num
              _ = (p : ℝ) ^ (2 * p) * (2 : ℝ) ^ (2 * p) := by rw [← pow_mul, show p + p = 2 * p by ring]
              _ = (2 * (p : ℝ)) ^ (2 * p) := by rw [← mul_pow, mul_comm]
          calc (p : ℝ) ^ p * (p : ℝ) ^ p * ((4 : ℝ) ^ p * (n : ℝ) * v ^ p)
              = (((p : ℝ) ^ p * (p : ℝ) ^ p) * (4 : ℝ) ^ p) * (n : ℝ) * v ^ p := by ring
            _ = (2 * (p : ℝ)) ^ (2 * p) * (n : ℝ) * v ^ p := by rw [hpow]
  have hex_ω : ∃ ω : ProbSpace n,
      (((errMat P ω)ᴴ * errMat P ω) ^ p).trace ≤ (2 * (p : ℝ)) ^ (2 * p) * (n : ℝ) * v ^ p := by
    by_contra hall
    push Not at hall
    have hgt : (2 * (p : ℝ)) ^ (2 * p) * (n : ℝ) * v ^ p <
        ∑ ω : ProbSpace n, prob P ω * (((errMat P ω)ᴴ * errMat P ω) ^ p).trace := by
      have hne : ∃ ω₀ : ProbSpace n, 0 < prob P ω₀ := by
        by_contra h0
        push Not at h0
        have hsum0 : ∑ ω : ProbSpace n, prob P ω = 0 :=
          Finset.sum_eq_zero fun ω _ => le_antisymm (h0 ω) (prob_nonneg hP ω)
        linarith [sum_prob_eq_one P]
      obtain ⟨ω₀, hω₀⟩ := hne
      have hsum_eq : (2 * (p : ℝ)) ^ (2 * p) * (n : ℝ) * v ^ p =
          ∑ ω : ProbSpace n, prob P ω * ((2 * (p : ℝ)) ^ (2 * p) * (n : ℝ) * v ^ p) := by
        rw [← Finset.sum_mul, sum_prob_eq_one P, one_mul]
      rw [hsum_eq]
      exact Finset.sum_lt_sum
        (fun ω _ => mul_le_mul_of_nonneg_left (le_of_lt (hall ω)) (prob_nonneg hP ω))
        ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (hall ω₀) hω₀⟩
    linarith
  obtain ⟨ω, hω⟩ := hex_ω
  refine ⟨signMat ω, signMat_isSign ω, ?_⟩
  have hpow_le : (sigmaMax n hn (signMat ω - P)) ^ (2 * p) ≤
      ((2 * (p : ℝ)) * (n : ℝ) ^ (1 / (2 * (p : ℝ))) * Real.sqrt v) ^ (2 * p) := by
    have h1 := sigmaMax_pow_le_trace_pow n hn (signMat ω - P) p
    have hrhs_eq : ((2 * (p : ℝ)) * (n : ℝ) ^ (1 / (2 * (p : ℝ))) * Real.sqrt v) ^ (2 * p) =
        (2 * (p : ℝ)) ^ (2 * p) * (n : ℝ) * v ^ p := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h2p_pos : (0 : ℝ) < 2 * (p : ℝ) := by positivity
      rw [mul_pow, mul_pow]
      have hnr : ((n : ℝ) ^ (1 / (2 * (p : ℝ)))) ^ (2 * p) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
        push_cast
        rw [one_div_mul_cancel (ne_of_gt h2p_pos), Real.rpow_one]
      have hvr : (Real.sqrt v) ^ (2 * p) = v ^ p := by
        rw [pow_mul, Real.sq_sqrt hv0]
      rw [hnr, hvr]
    rw [hrhs_eq]
    exact le_trans h1 hω
  have h2p_pos : 0 < 2 * p := by omega
  have hL_nn : 0 ≤ sigmaMax n hn (signMat ω - P) := sigmaMax_nonneg n hn _
  have hR_nn : 0 ≤ (2 * (p : ℝ)) * (n : ℝ) ^ (1 / (2 * (p : ℝ))) * Real.sqrt v := by positivity
  by_contra hgt
  push Not at hgt
  have hpow_lt := pow_lt_pow_left₀ hgt hR_nn (Nat.ne_of_gt h2p_pos)
  linarith

end HadamardCond
