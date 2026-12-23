module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import HadamardCond.Statement
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace HadamardCond

open Matrix Constant23b

def HasHadamard (n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℝ, isSignMatrix n H ∧ H * Hᵀ = (n : ℝ) • 1

lemma hasHadamard_of_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (e : Fin n ≃ ι) (H : Matrix ι ι ℤ)
    (hsign : ∀ i j : ι, H i j = 1 ∨ H i j = -1)
    (horth : H * Hᵀ = (n : ℤ) • 1) : HasHadamard n := by
  let HR : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (H (e i) (e j) : ℝ)
  refine ⟨HR, ?_, ?_⟩
  · intro i j
    rcases hsign (e i) (e j) with h | h
    · left; simp [HR, h]
    · right; simp [HR, h]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, HR, Matrix.of_apply]
    have hsum : ∑ k : Fin n, (H (e i) (e k) : ℝ) * (H (e j) (e k) : ℝ) =
        ((∑ k : ι, H (e i) k * H (e j) k : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      refine Fintype.sum_equiv e _ _ fun k => ?_
      simp
    rw [hsum]
    have hZ := congrArg (fun M : Matrix ι ι ℤ => M (e i) (e j)) horth
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hZ
    rw [hZ]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e i ≠ e j := fun h => hij (e.injective h)
      simp [hij, hne]

lemma hasHadamard_one : HasHadamard 1 := by
  refine hasHadamard_of_int 1 (Equiv.refl (Fin 1)) (Matrix.of fun _ _ => 1) ?_ ?_
  · intro _ _; left; rfl
  · decide

lemma hasHadamard_two : HasHadamard 2 := by
  let H2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => if i.1 = 1 ∧ j.1 = 1 then -1 else 1
  refine hasHadamard_of_int 2 (Equiv.refl (Fin 2)) H2 ?_ ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp [H2]
  · decide

lemma hasHadamard_kronecker {m n : ℕ} (hm : HasHadamard m) (hn : HasHadamard n) :
    HasHadamard (m * n) := by
  obtain ⟨A, hAs, hAo⟩ := hm
  obtain ⟨B, hBs, hBo⟩ := hn
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  let K : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ := Matrix.kroneckerMap (· * ·) A B
  let H : Matrix (Fin (m * n)) (Fin (m * n)) ℝ := Matrix.of fun i j => K (e i) (e j)
  refine ⟨H, ?_, ?_⟩
  · intro i j
    simp only [H, K, Matrix.of_apply, Matrix.kroneckerMap_apply]
    rcases hAs (e i).1 (e j).1 with h1 | h1 <;> rcases hBs (e i).2 (e j).2 with h2 | h2 <;>
      simp [h1, h2]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, H, Matrix.of_apply]
    have hsum : ∑ k : Fin (m * n), K (e i) (e k) * K (e j) (e k) = (K * Kᵀ) (e i) (e j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hsum]
    have hK : K * Kᵀ = ((m * n : ℕ) : ℝ) • 1 := by
      have h1 : Kᵀ = Matrix.kroneckerMap (· * ·) Aᵀ Bᵀ := (Matrix.kroneckerMap_transpose _ A B).symm
      rw [h1]
      have h2 : Matrix.kroneckerMap (· * ·) A B * Matrix.kroneckerMap (· * ·) Aᵀ Bᵀ =
          Matrix.kroneckerMap (· * ·) (A * Aᵀ) (B * Bᵀ) :=
        (Matrix.mul_kronecker_mul A Aᵀ B Bᵀ).symm
      rw [h2, hAo, hBo]
      ext p q
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Nat.cast_mul]
      by_cases hp1 : p.1 = q.1 <;> by_cases hp2 : p.2 = q.2
      · have hpq : p = q := Prod.ext hp1 hp2
        subst hpq; simp
      · have hpq : p ≠ q := fun h => hp2 (congrArg Prod.snd h)
        simp only [hp2, hpq, ↓reduceIte, mul_zero]
      · have hpq : p ≠ q := fun h => hp1 (congrArg Prod.fst h)
        simp only [hp1, hpq, ↓reduceIte, zero_mul, mul_zero]
      · have hpq : p ≠ q := fun h => hp1 (congrArg Prod.fst h)
        simp only [hp1, hpq, ↓reduceIte, zero_mul, mul_zero]
    rw [hK]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e i ≠ e j := fun h => hij (e.injective h)
      simp [hij, hne]

lemma hasHadamard_pow2_mul {n : ℕ} (k : ℕ) (hn : HasHadamard n) :
    HasHadamard (2 ^ k * n) := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    have h : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
    rw [h]
    exact hasHadamard_kronecker hasHadamard_two ih


def apAuto (g : ℕ) (a : Fin g → ℤ) (s : ℕ) : ℤ :=
  ∑ i : Fin g, if h : i.1 + s < g then a i * a ⟨i.1 + s, h⟩ else 0

def IsGolayPair (g : ℕ) (a b : Fin g → ℤ) : Prop :=
  (∀ i : Fin g, a i = 1 ∨ a i = -1) ∧
  (∀ i : Fin g, b i = 1 ∨ b i = -1) ∧
  (∀ s : ℕ, 1 ≤ s → s < g → apAuto g a s + apAuto g b s = 0)

lemma golay_1 : ∃ a b : Fin 1 → ℤ, IsGolayPair 1 a b := by
  refine ⟨fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩
  · intro _; left; rfl
  · intro _; left; rfl
  · intro s h1 h2; omega

lemma golay_2 : ∃ a b : Fin 2 → ℤ, IsGolayPair 2 a b := by
  let a : Fin 2 → ℤ := ![1, 1]
  let b : Fin 2 → ℤ := ![1, -1]
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [a]
  · intro i; fin_cases i <;> simp [b]
  · intro s h1 h2
    have hs : s = 1 := by omega
    subst hs
    decide

lemma golay_10 : ∃ a b : Fin 10 → ℤ, IsGolayPair 10 a b := by
  let a : Fin 10 → ℤ := ![1, 1, -1, 1, -1, 1, -1, -1, 1, 1]
  let b : Fin 10 → ℤ := ![1, 1, -1, 1, 1, 1, 1, 1, -1, -1]
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [a]
  · intro i; fin_cases i <;> simp [b]
  · intro s h1 h2
    have : ∀ s' : Fin 10, 1 ≤ s'.1 → apAuto 10 a s'.1 + apAuto 10 b s'.1 = 0 := by decide +kernel
    exact this ⟨s, h2⟩ h1

lemma apAuto_zero_of_sign {g : ℕ} {a : Fin g → ℤ} (ha : ∀ i, a i = 1 ∨ a i = -1) :
    apAuto g a 0 = g := by
  unfold apAuto
  have hterm : ∀ i : Fin g, (if h : i.1 + 0 < g then a i * a ⟨i.1 + 0, h⟩ else 0) = 1 := by
    intro i
    have hi : i.1 + 0 < g := by omega
    simp only [hi, ↓reduceDIte]
    have hidx : (⟨i.1 + 0, hi⟩ : Fin g) = i := Fin.ext (by dsimp)
    rw [hidx]
    rcases ha i with h | h <;> simp [h]
  simp_rw [hterm]
  simp

private lemma sum_rev_shift (g r : ℕ) (f1 f2 : Fin g → ℤ) :
    (∑ j : Fin g, if h : j.1 + r < g then
      f1 ⟨g - 1 - j.1, by omega⟩ * f2 ⟨g - 1 - (j.1 + r), by omega⟩ else 0) =
    (∑ j : Fin g, if h : j.1 + r < g then f2 j * f1 ⟨j.1 + r, h⟩ else 0) := by
  have h1 : (∑ j : Fin g, if h : j.1 + r < g then
        f1 ⟨g - 1 - j.1, by omega⟩ * f2 ⟨g - 1 - (j.1 + r), by omega⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin g => j.1 + r < g),
        f1 ⟨g - 1 - j.1, by omega⟩ * f2 ⟨g - 1 - (j.1 + r), by omega⟩ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.1 + r < g <;> simp [hj]
  have h2 : (∑ j : Fin g, if h : j.1 + r < g then f2 j * f1 ⟨j.1 + r, h⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin g => j.1 + r < g),
        if h : j.1 + r < g then f2 j * f1 ⟨j.1 + r, h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.1 + r < g <;> simp [hj]
  rw [h1, h2]
  refine Finset.sum_bij (fun j _ => ⟨g - 1 - (j.1 + r), by omega⟩) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' : j.1 + r < g := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro j1 hj1 j2 hj2 heq
    have h1' : j1.1 + r < g := (Finset.mem_filter.mp hj1).2
    have h2' : j2.1 + r < g := (Finset.mem_filter.mp hj2).2
    have hval : g - 1 - (j1.1 + r) = g - 1 - (j2.1 + r) := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro j hj
    have hj' : j.1 + r < g := (Finset.mem_filter.mp hj).2
    refine ⟨⟨g - 1 - (j.1 + r), by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
  · intro j hj
    have hj' : j.1 + r < g := (Finset.mem_filter.mp hj).2
    have hlt : g - 1 - (j.1 + r) + r < g := by omega
    simp only [hlt, ↓reduceDIte]
    have hidx : (⟨g - 1 - (j.1 + r) + r, hlt⟩ : Fin g) = ⟨g - 1 - j.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, mul_comm]

lemma golay_mul {g h : ℕ} (hg : 0 < g) (_hh : 0 < h)
    {a b : Fin g → ℤ} {c d : Fin h → ℤ}
    (hab : IsGolayPair g a b) (hcd : IsGolayPair h c d) :
    ∃ A B : Fin (g * h) → ℤ, IsGolayPair (g * h) A B := by
  obtain ⟨ha, hb, hauto_ab⟩ := hab
  obtain ⟨hc, hd, hauto_cd⟩ := hcd
  let u : Fin h → ℤ := fun k => (c k + d k) / 2
  let v : Fin h → ℤ := fun k => (c k - d k) / 2
  have huv_cases : ∀ k : Fin h, (u k = c k ∧ v k = 0) ∨ (u k = 0 ∧ v k = c k) := by
    intro k
    rcases hc k with h1 | h1 <;> rcases hd k with h2 | h2 <;> simp [u, v, h1, h2]
  have huv_sum : ∀ k1 k2 : Fin h, 2 * (u k1 * u k2 + v k1 * v k2) = c k1 * c k2 + d k1 * d k2 := by
    intro k1 k2
    rcases hc k1 with h1 | h1 <;> rcases hd k1 with h2 | h2 <;>
      rcases hc k2 with h3 | h3 <;> rcases hd k2 with h4 | h4 <;>
      simp [u, v, h1, h2, h3, h4]
  have div_lt_h : ∀ idx : Fin (g * h), idx.1 / g < h := fun idx =>
    Nat.div_lt_of_lt_mul (by have := idx.2; nlinarith)
  let A : Fin (g * h) → ℤ := fun idx =>
    let j : Fin g := ⟨idx.1 % g, Nat.mod_lt _ hg⟩
    let k : Fin h := ⟨idx.1 / g, div_lt_h idx⟩
    a j * u k + b j * v k
  let B : Fin (g * h) → ℤ := fun idx =>
    let j : Fin g := ⟨idx.1 % g, Nat.mod_lt _ hg⟩
    let k : Fin h := ⟨idx.1 / g, div_lt_h idx⟩
    b ⟨g - 1 - j.1, by omega⟩ * u k - a ⟨g - 1 - j.1, by omega⟩ * v k
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro idx
    dsimp only [A]
    set j : Fin g := ⟨idx.1 % g, Nat.mod_lt _ hg⟩
    set k : Fin h := ⟨idx.1 / g, div_lt_h idx⟩
    rcases huv_cases k with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv]; rcases ha j with h1 | h1 <;> rcases hc k with h2 | h2 <;>
        (rw [h1, h2]; simp only [mul_zero, add_zero]; decide)
    · rw [hu, hv]; rcases hb j with h1 | h1 <;> rcases hc k with h2 | h2 <;>
        (rw [h1, h2]; simp only [mul_zero, zero_add]; decide)
  · intro idx
    dsimp only [B]
    set j : Fin g := ⟨idx.1 % g, Nat.mod_lt _ hg⟩
    set j' : Fin g := ⟨g - 1 - j.1, by omega⟩
    set k : Fin h := ⟨idx.1 / g, div_lt_h idx⟩
    rcases huv_cases k with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv]
      rcases hb j' with h1 | h1 <;> rcases hc k with h2 | h2 <;>
        (rw [h1, h2]; simp only [mul_zero, sub_zero]; decide)
    · rw [hu, hv]
      rcases ha j' with h1 | h1 <;> rcases hc k with h2 | h2 <;>
        (rw [h1, h2]; simp only [mul_zero, zero_sub]; decide)
  · intro s hs1 hslt
    set q : ℕ := s / g
    set r : ℕ := s % g
    have hr_lt : r < g := Nat.mod_lt s hg
    have hs_eq : s = q * g + r := by
      have := Nat.div_add_mod s g
      dsimp only [q, r]; nlinarith
    let e : Fin h × Fin g ≃ Fin (g * h) :=
      { toFun := fun p => ⟨p.1.1 * g + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
        invFun := fun idx => (⟨idx.1 / g, div_lt_h idx⟩, ⟨idx.1 % g, Nat.mod_lt _ hg⟩)
        left_inv := fun ⟨k, j⟩ => by
          ext
          · dsimp
            rw [mul_comm k.1 g, Nat.mul_add_div hg, Nat.div_eq_of_lt j.2, add_zero]
          · dsimp
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
        right_inv := fun idx => by
          ext; dsimp
          have := Nat.div_add_mod idx.1 g
          nlinarith }
    have hA_e : ∀ (k : Fin h) (j : Fin g), A (e (k, j)) = a j * u k + b j * v k := by
      intro k j
      have hd : (e (k, j)).1 / g = k.1 := by
        dsimp [e]; rw [mul_comm k.1 g, Nat.mul_add_div hg, Nat.div_eq_of_lt j.2, add_zero]
      have hm : (e (k, j)).1 % g = j.1 := by
        dsimp [e]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
      dsimp only [A]
      congr 1
      · congr 1
        · exact congrArg a (Fin.ext hm)
        · exact congrArg u (Fin.ext hd)
      · congr 1
        · exact congrArg b (Fin.ext hm)
        · exact congrArg v (Fin.ext hd)
    have hB_e : ∀ (k : Fin h) (j : Fin g),
        B (e (k, j)) = b ⟨g - 1 - j.1, by omega⟩ * u k - a ⟨g - 1 - j.1, by omega⟩ * v k := by
      intro k j
      have hd : (e (k, j)).1 / g = k.1 := by
        dsimp [e]; rw [mul_comm k.1 g, Nat.mul_add_div hg, Nat.div_eq_of_lt j.2, add_zero]
      have hm : (e (k, j)).1 % g = j.1 := by
        dsimp [e]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
      dsimp only [B]
      congr 1
      · congr 1
        · exact congrArg b (Fin.ext (by dsimp; omega))
        · exact congrArg u (Fin.ext hd)
      · congr 1
        · exact congrArg a (Fin.ext (by dsimp; omega))
        · exact congrArg v (Fin.ext hd)
    have hinner : ∀ (k1 k2 : Fin h) (t : ℕ), t < g →
        (∑ j : Fin g, if hj : j.1 + t < g then
          A (e (k1, j)) * A (e (k2, ⟨j.1 + t, hj⟩)) +
          B (e (k1, j)) * B (e (k2, ⟨j.1 + t, hj⟩)) else 0) =
        (apAuto g a t + apAuto g b t) * (u k1 * u k2 + v k1 * v k2) := by
      intro k1 k2 t _
      have hexp : ∀ j : Fin g,
          (if hj : j.1 + t < g then
            A (e (k1, j)) * A (e (k2, ⟨j.1 + t, hj⟩)) +
            B (e (k1, j)) * B (e (k2, ⟨j.1 + t, hj⟩)) else 0) =
          (if hj : j.1 + t < g then a j * a ⟨j.1 + t, hj⟩ else 0) * (u k1 * u k2) +
          (if hj : j.1 + t < g then b ⟨g - 1 - j.1, by omega⟩ * b ⟨g - 1 - (j.1 + t), by omega⟩ else 0) * (u k1 * u k2) +
          (if hj : j.1 + t < g then b j * b ⟨j.1 + t, hj⟩ else 0) * (v k1 * v k2) +
          (if hj : j.1 + t < g then a ⟨g - 1 - j.1, by omega⟩ * a ⟨g - 1 - (j.1 + t), by omega⟩ else 0) * (v k1 * v k2) +
          ((if hj : j.1 + t < g then a j * b ⟨j.1 + t, hj⟩ else 0) -
           (if hj : j.1 + t < g then b ⟨g - 1 - j.1, by omega⟩ * a ⟨g - 1 - (j.1 + t), by omega⟩ else 0)) * (u k1 * v k2) +
          ((if hj : j.1 + t < g then b j * a ⟨j.1 + t, hj⟩ else 0) -
           (if hj : j.1 + t < g then a ⟨g - 1 - j.1, by omega⟩ * b ⟨g - 1 - (j.1 + t), by omega⟩ else 0)) * (v k1 * u k2) := by
        intro j
        by_cases hj : j.1 + t < g
        · simp only [hj, ↓reduceDIte, hA_e, hB_e]
          ring
        · simp [hj]
      simp_rw [hexp]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [sum_rev_shift g t b b, sum_rev_shift g t a a,
          sum_rev_shift g t b a, sum_rev_shift g t a b]
      dsimp only [apAuto]
      ring
    have hinner_wrap : ∀ (k1 k2 : Fin h), 0 < r →
        (∑ j : Fin g, if g ≤ j.1 + r then
          A (e (k1, j)) * A (e (k2, ⟨j.1 + r - g, by have := j.2; omega⟩)) +
          B (e (k1, j)) * B (e (k2, ⟨j.1 + r - g, by have := j.2; omega⟩)) else 0) =
        (apAuto g a (g - r) + apAuto g b (g - r)) * (u k2 * u k1 + v k2 * v k1) := by
      intro k1 k2 hrpos
      have hgr : g - r < g := by omega
      rw [← hinner k2 k1 (g - r) hgr]
      rw [← Finset.sum_filter]
      have hR : (∑ j : Fin g, if hj : j.1 + (g - r) < g then
            A (e (k2, j)) * A (e (k1, ⟨j.1 + (g - r), hj⟩)) +
            B (e (k2, j)) * B (e (k1, ⟨j.1 + (g - r), hj⟩)) else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin g => j.1 + (g - r) < g),
            if hj : j.1 + (g - r) < g then
              A (e (k2, j)) * A (e (k1, ⟨j.1 + (g - r), hj⟩)) +
              B (e (k2, j)) * B (e (k1, ⟨j.1 + (g - r), hj⟩)) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by by_cases hj : j.1 + (g - r) < g <;> simp [hj]
      rw [hR]
      refine Finset.sum_bij (fun j _ => ⟨j.1 + r - g, by have := j.2; omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' : g ≤ j.1 + r := (Finset.mem_filter.mp hj).2
        have := j.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro j1 hj1 j2 hj2 heq
        have h1' : g ≤ j1.1 + r := (Finset.mem_filter.mp hj1).2
        have h2' : g ≤ j2.1 + r := (Finset.mem_filter.mp hj2).2
        have hv : j1.1 + r - g = j2.1 + r - g := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro j hj
        have hj' : j.1 + (g - r) < g := (Finset.mem_filter.mp hj).2
        refine ⟨⟨j.1 + (g - r), hj'⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro j hj
        have hj' : g ≤ j.1 + r := (Finset.mem_filter.mp hj).2
        have := j.2
        have hlt : j.1 + r - g + (g - r) < g := by omega
        simp only [hlt, ↓reduceDIte]
        have hidx : (⟨j.1 + r - g + (g - r), hlt⟩ : Fin g) = j := Fin.ext (by dsimp; omega)
        rw [hidx]; ring
    unfold apAuto
    rw [← Finset.sum_add_distrib]
    rw [← Fintype.sum_equiv e _ _ (fun p => rfl), Fintype.sum_prod_type]
    have hsplit : ∀ k : Fin h,
        (∑ j : Fin g,
          ((if h1 : (e (k, j)).1 + s < g * h then A (e (k, j)) * A ⟨(e (k, j)).1 + s, h1⟩ else 0) +
           (if h1 : (e (k, j)).1 + s < g * h then B (e (k, j)) * B ⟨(e (k, j)).1 + s, h1⟩ else 0))) =
        (if hk1 : k.1 + q < h then
          ∑ j : Fin g, if hj : j.1 + r < g then
            A (e (k, j)) * A (e (⟨k.1 + q, hk1⟩, ⟨j.1 + r, hj⟩)) +
            B (e (k, j)) * B (e (⟨k.1 + q, hk1⟩, ⟨j.1 + r, hj⟩)) else 0 else 0) +
        (if hk2 : k.1 + q + 1 < h then
          ∑ j : Fin g, if g ≤ j.1 + r then
            A (e (k, j)) * A (e (⟨k.1 + q + 1, hk2⟩, ⟨j.1 + r - g, by have := j.2; omega⟩)) +
            B (e (k, j)) * B (e (⟨k.1 + q + 1, hk2⟩, ⟨j.1 + r - g, by have := j.2; omega⟩)) else 0 else 0) := by
      intro k
      have h1_eq : (if hk1 : k.1 + q < h then
          ∑ j : Fin g, if hj : j.1 + r < g then
            A (e (k, j)) * A (e (⟨k.1 + q, hk1⟩, ⟨j.1 + r, hj⟩)) +
            B (e (k, j)) * B (e (⟨k.1 + q, hk1⟩, ⟨j.1 + r, hj⟩)) else 0 else 0) =
          ∑ j : Fin g, if hk1 : k.1 + q < h then if hj : j.1 + r < g then
            A (e (k, j)) * A (e (⟨k.1 + q, hk1⟩, ⟨j.1 + r, hj⟩)) +
            B (e (k, j)) * B (e (⟨k.1 + q, hk1⟩, ⟨j.1 + r, hj⟩)) else 0 else 0 := by
        split_ifs <;> simp
      have h2_eq : (if hk2 : k.1 + q + 1 < h then
          ∑ j : Fin g, if g ≤ j.1 + r then
            A (e (k, j)) * A (e (⟨k.1 + q + 1, hk2⟩, ⟨j.1 + r - g, by have := j.2; omega⟩)) +
            B (e (k, j)) * B (e (⟨k.1 + q + 1, hk2⟩, ⟨j.1 + r - g, by have := j.2; omega⟩)) else 0 else 0) =
          ∑ j : Fin g, if hk2 : k.1 + q + 1 < h then if g ≤ j.1 + r then
            A (e (k, j)) * A (e (⟨k.1 + q + 1, hk2⟩, ⟨j.1 + r - g, by have := j.2; omega⟩)) +
            B (e (k, j)) * B (e (⟨k.1 + q + 1, hk2⟩, ⟨j.1 + r - g, by have := j.2; omega⟩)) else 0 else 0 := by
        split_ifs <;> simp
      rw [h1_eq, h2_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hval : (e (k, j)).1 + s = (k.1 + q) * g + (j.1 + r) := by
        dsimp [e]; rw [hs_eq]; ring
      by_cases hj : j.1 + r < g
      · have hnot : ¬ g ≤ j.1 + r := by omega
        have hlt_iff : (e (k, j)).1 + s < g * h ↔ k.1 + q < h := by
          rw [hval]
          constructor
          · intro hlt; by_contra hge; push Not at hge; nlinarith
          · intro hk1; nlinarith
        by_cases hk1 : k.1 + q < h
        · have hlt : (e (k, j)).1 + s < g * h := hlt_iff.mpr hk1
          have hidx : (⟨(e (k, j)).1 + s, hlt⟩ : Fin (g * h)) =
              e (⟨k.1 + q, hk1⟩, ⟨j.1 + r, hj⟩) := Fin.ext (by dsimp [e]; exact hval)
          simp only [hlt, hk1, hj, hnot, ↓reduceDIte, ↓reduceIte, hidx]
          by_cases hk2 : k.1 + q + 1 < h <;> simp [hk2]
        · have hnotlt : ¬ (e (k, j)).1 + s < g * h := fun hlt => hk1 (hlt_iff.mp hlt)
          simp only [hnotlt, hk1, hnot, ↓reduceDIte, ↓reduceIte]
          by_cases hk2 : k.1 + q + 1 < h <;> simp [hk2]
      · have hge : g ≤ j.1 + r := by omega
        have hval2 : (e (k, j)).1 + s = (k.1 + q + 1) * g + (j.1 + r - g) := by
          rw [hval]
          have hadd : (k.1 + q + 1) * g = (k.1 + q) * g + g := by ring
          omega
        have hlt_iff : (e (k, j)).1 + s < g * h ↔ k.1 + q + 1 < h := by
          rw [hval2]
          constructor
          · intro hlt; by_contra hge2; push Not at hge2; nlinarith
          · intro hk2
            have hsub : j.1 + r - g < g := by have := j.2; omega
            nlinarith
        by_cases hk2 : k.1 + q + 1 < h
        · have hlt : (e (k, j)).1 + s < g * h := hlt_iff.mpr hk2
          have hidx : (⟨(e (k, j)).1 + s, hlt⟩ : Fin (g * h)) =
              e (⟨k.1 + q + 1, hk2⟩, ⟨j.1 + r - g, by have := j.2; omega⟩) :=
            Fin.ext (by dsimp [e]; exact hval2)
          simp only [hlt, hk2, hge, hj, ↓reduceDIte, ↓reduceIte, hidx]
          by_cases hk1 : k.1 + q < h <;> simp [hk1]
        · have hnotlt : ¬ (e (k, j)).1 + s < g * h := fun hlt => hk2 (hlt_iff.mp hlt)
          simp only [hnotlt, hk2, hj, ↓reduceDIte]
          by_cases hk1 : k.1 + q < h <;> simp [hk1]
    simp_rw [hsplit, Finset.sum_add_distrib]
    by_cases hr0 : r = 0
    · have hq1 : 1 ≤ q := by
        by_contra hq0
        have hqeq : q = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hq0)
        rw [hqeq, hr0, zero_mul, add_zero] at hs_eq
        omega
      have hq_lt : q < h := by
        rw [hr0, add_zero] at hs_eq
        nlinarith
      have hwrap0 : ∀ k : Fin h,
          (if hk2 : k.1 + q + 1 < h then
            ∑ j : Fin g, if g ≤ j.1 + r then
              A (e (k, j)) * A (e (⟨k.1 + q + 1, hk2⟩, ⟨j.1 + r - g, by have := j.2; omega⟩)) +
              B (e (k, j)) * B (e (⟨k.1 + q + 1, hk2⟩, ⟨j.1 + r - g, by have := j.2; omega⟩)) else 0 else 0) = 0 := by
        intro k
        split_ifs with hk2
        · refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : ¬ g ≤ j.1 + r := by have := j.2; omega
          simp [hnot]
        · rfl
      simp_rw [hwrap0, Finset.sum_const_zero, add_zero]
      have hterm1 : ∀ k : Fin h,
          (if hk1 : k.1 + q < h then
            ∑ j : Fin g, if hj : j.1 + r < g then
              A (e (k, j)) * A (e (⟨k.1 + q, hk1⟩, ⟨j.1 + r, hj⟩)) +
              B (e (k, j)) * B (e (⟨k.1 + q, hk1⟩, ⟨j.1 + r, hj⟩)) else 0 else 0) =
          (g : ℤ) * (if hk1 : k.1 + q < h then c k * c ⟨k.1 + q, hk1⟩ + d k * d ⟨k.1 + q, hk1⟩ else 0) := by
        intro k
        by_cases hk1 : k.1 + q < h
        · simp only [hk1, ↓reduceDIte]
          rw [hinner k ⟨k.1 + q, hk1⟩ r hr_lt, hr0,
            apAuto_zero_of_sign ha, apAuto_zero_of_sign hb]
          have h2 := huv_sum k ⟨k.1 + q, hk1⟩
          nlinarith
        · simp [hk1]
      simp_rw [hterm1, ← Finset.mul_sum]
      have hcd0 : (∑ k : Fin h,
          if hk1 : k.1 + q < h then c k * c ⟨k.1 + q, hk1⟩ + d k * d ⟨k.1 + q, hk1⟩ else 0) = 0 := by
        have := hauto_cd q hq1 hq_lt
        unfold apAuto at this
        rw [← Finset.sum_add_distrib] at this
        convert this using 1
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk1 : k.1 + q < h <;> simp [hk1]
      rw [hcd0, mul_zero]
    · have hrpos : 0 < r := by omega
      have h1_0 : apAuto g a r + apAuto g b r = 0 := hauto_ab r (by omega) hr_lt
      have h2_0 : apAuto g a (g - r) + apAuto g b (g - r) = 0 := hauto_ab (g - r) (by omega) (by omega)
      have hp1 : ∀ k : Fin h,
          (if hk1 : k.1 + q < h then
            ∑ j : Fin g, if hj : j.1 + r < g then
              A (e (k, j)) * A (e (⟨k.1 + q, hk1⟩, ⟨j.1 + r, hj⟩)) +
              B (e (k, j)) * B (e (⟨k.1 + q, hk1⟩, ⟨j.1 + r, hj⟩)) else 0 else 0) = 0 := by
        intro k
        by_cases hk1 : k.1 + q < h
        · simp only [hk1, ↓reduceDIte]
          rw [hinner k ⟨k.1 + q, hk1⟩ r hr_lt, h1_0, zero_mul]
        · simp [hk1]
      have hp2 : ∀ k : Fin h,
          (if hk2 : k.1 + q + 1 < h then
            ∑ j : Fin g, if g ≤ j.1 + r then
              A (e (k, j)) * A (e (⟨k.1 + q + 1, hk2⟩, ⟨j.1 + r - g, by have := j.2; omega⟩)) +
              B (e (k, j)) * B (e (⟨k.1 + q + 1, hk2⟩, ⟨j.1 + r - g, by have := j.2; omega⟩)) else 0 else 0) = 0 := by
        intro k
        by_cases hk2 : k.1 + q + 1 < h
        · simp only [hk2, ↓reduceDIte]
          rw [hinner_wrap k ⟨k.1 + q + 1, hk2⟩ hrpos, h2_0, zero_mul]
        · simp [hk2]
      simp_rw [hp1, hp2, Finset.sum_const_zero, add_zero]

lemma golay_pow2_pow10 (a b : ℕ) :
    ∃ u v : Fin (2 ^ a * 10 ^ b) → ℤ, IsGolayPair (2 ^ a * 10 ^ b) u v := by
  have hp2 : ∀ k : ℕ, ∃ u v : Fin (2 ^ k) → ℤ, IsGolayPair (2 ^ k) u v := by
    intro k
    induction k with
    | zero => exact golay_1
    | succ k ih =>
      obtain ⟨u, v, huv⟩ := ih
      obtain ⟨u2, v2, hu2⟩ := golay_2
      rw [pow_succ]
      exact golay_mul (by positivity : 0 < 2 ^ k) (by omega : 0 < 2) huv hu2
  have hp10 : ∀ k : ℕ, ∃ u v : Fin (10 ^ k) → ℤ, IsGolayPair (10 ^ k) u v := by
    intro k
    induction k with
    | zero => exact golay_1
    | succ k ih =>
      obtain ⟨u, v, huv⟩ := ih
      obtain ⟨u10, v10, hu10⟩ := golay_10
      rw [pow_succ]
      exact golay_mul (by positivity : 0 < 10 ^ k) (by omega : 0 < 10) huv hu10
  obtain ⟨u1, v1, h1⟩ := hp2 a
  obtain ⟨u2, v2, h2⟩ := hp10 b
  exact golay_mul (by positivity) (by positivity) h1 h2


def flipBelow {k : ℕ} (a : Fin k) (x : Fin k → Bool) : Fin k → Bool :=
  fun i => if i < a then !x i else x i

lemma flipBelow_invol {k : ℕ} (a : Fin k) (x : Fin k → Bool) :
    flipBelow a (flipBelow a x) = x := by
  ext i
  unfold flipBelow
  split_ifs <;> simp

lemma flipBelow_eq_iff {k : ℕ} (a : Fin k) (x y : Fin k → Bool) :
    y = flipBelow a x ↔ x = flipBelow a y := by
  constructor <;> intro h <;> subst h <;> exact (flipBelow_invol a _).symm

def cliffordSym (k : ℕ) (a : Fin k) : Matrix (Fin k → Bool) (Fin k → Bool) ℤ :=
  Matrix.of fun x y => if y = flipBelow a x then (if x a then -1 else 1) else 0

def sylvesterMat (k : ℕ) : Matrix (Fin k → Bool) (Fin k → Bool) ℤ :=
  Matrix.of fun x y => ∏ i : Fin k, if x i && y i then -1 else 1

lemma sylvesterMat_sign (k : ℕ) (x y : Fin k → Bool) :
    sylvesterMat k x y = 1 ∨ sylvesterMat k x y = -1 := by
  unfold sylvesterMat
  simp only [Matrix.of_apply]
  suffices h : ∀ s : Finset (Fin k),
      (∏ i ∈ s, if x i && y i then (-1 : ℤ) else 1) = 1 ∨
      (∏ i ∈ s, if x i && y i then (-1 : ℤ) else 1) = -1 from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases ih with h | h <;> cases x a <;> cases y a <;> (simp only [h]; decide)

lemma sylvesterMat_mul_transpose (k : ℕ) :
    sylvesterMat k * (sylvesterMat k)ᵀ = (2 ^ k : ℤ) • 1 := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, sylvesterMat, Matrix.of_apply]
  have hprod : ∑ y : Fin k → Bool,
      (∏ i : Fin k, if x i && y i then (-1 : ℤ) else 1) *
      (∏ i : Fin k, if z i && y i then (-1 : ℤ) else 1) =
      ∏ i : Fin k, ∑ b : Bool,
        (if x i && b then (-1 : ℤ) else 1) * (if z i && b then (-1 : ℤ) else 1) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.prod_mul_distrib]
  rw [hprod]
  by_cases hxz : x = z
  · subst hxz
    have h2 : ∀ i : Fin k,
        (∑ b : Bool, (if x i && b then (-1 : ℤ) else 1) * (if x i && b then (-1 : ℤ) else 1)) = 2 := by
      intro i; cases x i <;> decide
    simp_rw [h2]
    simp
  · simp only [hxz, ↓reduceIte, mul_zero]
    have hex : ∃ i : Fin k, x i ≠ z i := by
      by_contra hall
      push Not at hall
      exact hxz (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hx : x i₀ <;> cases hz : z i₀
    · exact absurd (hx.trans hz.symm) hi₀
    · decide
    · decide
    · exact absurd (hx.trans hz.symm) hi₀

lemma cliffordSym_transpose (k : ℕ) (a : Fin k) :
    (cliffordSym k a)ᵀ = cliffordSym k a := by
  ext x y
  simp only [Matrix.transpose_apply, cliffordSym, Matrix.of_apply]
  by_cases h : x = flipBelow a y
  · have h' : y = flipBelow a x := (flipBelow_eq_iff a x y).mpr h
    have hxa : x a = y a := by rw [h]; simp [flipBelow]
    have hL : (if x = flipBelow a y then (if y a then (-1 : ℤ) else 1) else 0) =
        if y a then -1 else 1 := by simp only [h, ↓reduceIte]
    have hR : (if y = flipBelow a x then (if x a then (-1 : ℤ) else 1) else 0) =
        if x a then -1 else 1 := by simp only [h', ↓reduceIte]
    rw [hL, hR, hxa]
  · have h' : y ≠ flipBelow a x := fun hc => h ((flipBelow_eq_iff a x y).mp hc)
    simp only [h, h', ↓reduceIte]

lemma cliffordSym_mul_self (k : ℕ) (a : Fin k) :
    cliffordSym k a * cliffordSym k a = 1 := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.one_apply, cliffordSym, Matrix.of_apply]
  rw [Finset.sum_eq_single (flipBelow a x)]
  · have hxa : (flipBelow a x) a = x a := by simp [flipBelow]
    simp only [↓reduceIte, hxa]
    by_cases hxz : x = z
    · subst hxz
      simp only [flipBelow_invol, ↓reduceIte]
      cases x a <;> decide
    · have hne : z ≠ flipBelow a (flipBelow a x) := by rw [flipBelow_invol]; exact Ne.symm hxz
      simp only [hne, hxz, ↓reduceIte, mul_zero]
  · intro y _ hy
    simp only [hy, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma cliffordSym_anticomm (k : ℕ) {a b : Fin k} (hab : a ≠ b) :
    cliffordSym k a * cliffordSym k b + cliffordSym k b * cliffordSym k a = 0 := by
  ext x z
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, cliffordSym, Matrix.of_apply]
  rw [Finset.sum_eq_single (flipBelow a x), Finset.sum_eq_single (flipBelow b x)]
  · simp only [↓reduceIte]
    have hcomm : flipBelow b (flipBelow a x) = flipBelow a (flipBelow b x) := by
      ext i; unfold flipBelow
      by_cases ha : i < a <;> by_cases hb : i < b <;> simp [ha, hb]
    rw [← hcomm]
    by_cases hz : z = flipBelow b (flipBelow a x)
    · simp only [hz, ↓reduceIte]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have h1 : (flipBelow a x) b = x b := by
          unfold flipBelow; simp only [not_lt.mpr (le_of_lt hlt), ↓reduceIte]
        have h2 : (flipBelow b x) a = !x a := by
          unfold flipBelow; simp only [hlt, ↓reduceIte]
        rw [h1, h2]
        cases x a <;> cases x b <;> decide
      · have h1 : (flipBelow a x) b = !x b := by
          unfold flipBelow; simp only [hgt, ↓reduceIte]
        have h2 : (flipBelow b x) a = x a := by
          unfold flipBelow; simp only [not_lt.mpr (le_of_lt hgt), ↓reduceIte]
        rw [h1, h2]
        cases x a <;> cases x b <;> decide
    · simp only [hz, ↓reduceIte]; simp
  · intro y _ hy; simp only [hy, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy; simp only [hy, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

def cliffordHadamard (k : ℕ) (a : Fin k) : Matrix (Fin k → Bool) (Fin k → Bool) ℤ :=
  cliffordSym k a * sylvesterMat k

lemma cliffordHadamard_sign (k : ℕ) (a : Fin k) (x z : Fin k → Bool) :
    cliffordHadamard k a x z = 1 ∨ cliffordHadamard k a x z = -1 := by
  unfold cliffordHadamard
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipBelow a x)]
  · simp only [cliffordSym, Matrix.of_apply, ↓reduceIte]
    rcases sylvesterMat_sign k (flipBelow a x) z with h | h <;> cases x a <;>
      (simp only [h]; decide)
  · intro y _ hy; simp [cliffordSym, hy]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma cliffordHadamard_mul_transpose_self (k : ℕ) (a : Fin k) :
    cliffordHadamard k a * (cliffordHadamard k a)ᵀ = (2 ^ k : ℤ) • 1 := by
  unfold cliffordHadamard
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (sylvesterMat k),
    sylvesterMat_mul_transpose, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    cliffordSym_transpose, cliffordSym_mul_self]

lemma cliffordHadamard_anti_amicable (k : ℕ) {a b : Fin k} (hab : a ≠ b) :
    cliffordHadamard k a * (cliffordHadamard k b)ᵀ +
    cliffordHadamard k b * (cliffordHadamard k a)ᵀ = 0 := by
  unfold cliffordHadamard
  rw [Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.mul_assoc (cliffordSym k a), ← Matrix.mul_assoc (sylvesterMat k),
    Matrix.mul_assoc (cliffordSym k b), ← Matrix.mul_assoc (sylvesterMat k),
    sylvesterMat_mul_transpose, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_smul, ← smul_add,
    cliffordSym_transpose, cliffordSym_transpose, cliffordSym_anticomm k hab, smul_zero]


def circMat (m : ℕ) (v : ZMod m → ℤ) : Matrix (ZMod m) (ZMod m) ℤ :=
  Matrix.of fun i j => v (j - i)

lemma circMat_mul (m : ℕ) [NeZero m] (u v : ZMod m → ℤ) :
    circMat m u * circMat m v = circMat m (fun d => ∑ x : ZMod m, u x * v (d - x)) := by
  ext i j
  simp only [Matrix.mul_apply, circMat, Matrix.of_apply]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k => ?_
  have hsub : j - k = (j - i) - (k - i) := by ring
  rw [hsub]
  rfl

lemma circMat_comm (m : ℕ) [NeZero m] (u v : ZMod m → ℤ) :
    circMat m u * circMat m v = circMat m v * circMat m u := by
  rw [circMat_mul, circMat_mul]
  congr 1; ext d
  refine Fintype.sum_equiv (Equiv.subLeft d) _ _ fun x => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

lemma circMat_transpose (m : ℕ) (v : ZMod m → ℤ) :
    (circMat m v)ᵀ = circMat m (fun d => v (-d)) := by
  ext i j
  simp [Matrix.transpose_apply, circMat, neg_sub]

lemma circMat_transpose_of_palin (m : ℕ) [NeZero m] (v : ZMod m → ℤ) (ε : ℤ)
    (hpal : ∀ d : ZMod m, v (-d - 1) = ε * v d) :
    (circMat m v)ᵀ = ε • (circMat m (fun d => if d = 1 then 1 else 0) * circMat m v) := by
  rw [circMat_transpose, circMat_mul]
  ext i j
  simp only [circMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (1 : ZMod m)]
  · simp only [↓reduceIte, one_mul]
    have := hpal (j - i - 1)
    have heq : -(j - i - 1) - 1 = -(j - i) := by ring
    rwa [heq] at this
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma circMat_palin_comm_transpose (m : ℕ) [NeZero m]
    (u v : ZMod m → ℤ) (ε₁ ε₂ : ℤ) (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hu : ∀ d : ZMod m, u (-d - 1) = ε₁ * u d)
    (hv : ∀ d : ZMod m, v (-d - 1) = ε₂ * v d) :
    circMat m u * (circMat m v)ᵀ = (ε₁ * ε₂) • (circMat m v * (circMat m u)ᵀ) := by
  let sVec : ZMod m → ℤ := fun d => if d = 1 then 1 else 0
  rw [circMat_transpose_of_palin m v ε₂ hv, circMat_transpose_of_palin m u ε₁ hu,
    Matrix.mul_smul, Matrix.mul_smul, smul_smul]
  have hsq : ε₁ * ε₁ = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
  have hS : circMat m u * (circMat m sVec * circMat m v) =
      circMat m v * (circMat m sVec * circMat m u) := by
    rw [← Matrix.mul_assoc, circMat_comm m u sVec, Matrix.mul_assoc, circMat_comm m u v,
      ← Matrix.mul_assoc, circMat_comm m sVec v, Matrix.mul_assoc]
  rw [hS]
  have hcoef : ε₂ = ε₁ * ε₂ * ε₁ := by
    calc ε₂ = 1 * ε₂ := (one_mul _).symm
      _ = (ε₁ * ε₁) * ε₂ := by rw [hsq]
      _ = ε₁ * ε₂ * ε₁ := by ring
  conv_lhs => rw [hcoef]

def kBlock : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | ⟨0, _⟩ => Matrix.of ![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]]
  | ⟨1, _⟩ => Matrix.of ![![0,1,0,0], ![1,0,0,0], ![0,0,0,1], ![0,0,1,0]]
  | ⟨2, _⟩ => Matrix.of ![![0,0,1,0], ![0,0,0,1], ![-1,0,0,0], ![0,-1,0,0]]
  | ⟨3, _⟩ => Matrix.of ![![0,0,0,1], ![0,0,1,0], ![0,-1,0,0], ![-1,0,0,0]]

def kSign (α : Fin 4) : ℤ := if α.1 < 2 then 1 else -1

lemma kBlock_mul_transpose_self : ∀ α : Fin 4, kBlock α * (kBlock α)ᵀ = 1 := by decide +kernel

lemma kBlock_comm_transpose : ∀ α β : Fin 4,
    kBlock α * (kBlock β)ᵀ = (kSign α * kSign β) • (kBlock β * (kBlock α)ᵀ) := by decide +kernel

lemma kBlock_disjoint_cover : ∀ i j : Fin 4,
    ∃ α : Fin 4, (kBlock α i j = 1 ∨ kBlock α i j = -1) ∧
      ∀ β : Fin 4, β ≠ α → kBlock β i j = 0 := by decide +kernel

private lemma dite_of_pos {c : Prop} [Decidable c] {α : Sort*} {t : c → α} {e : ¬ c → α}
    (h : c) : dite c t e = t h := by
  cases ‹Decidable c› with
  | isTrue h' => rfl
  | isFalse h' => exact absurd h h'

private lemma dite_of_neg {c : Prop} [Decidable c] {α : Sort*} {t : c → α} {e : ¬ c → α}
    (h : ¬ c) : dite c t e = e h := by
  cases ‹Decidable c› with
  | isTrue h' => exact absurd h' h
  | isFalse h' => rfl

private lemma palin_circ_sum_sq {p g off : ℕ} [NeZero (2 * p)] (hp : 0 < p) (hoff : off + g ≤ p)
    (a : Fin g → ℤ) :
    let up : ZMod (2 * p) → ℤ := fun x =>
      if h1 : off ≤ x.val ∧ x.val < off + g then a ⟨x.val - off, by omega⟩
      else if h2 : off ≤ 2 * p - 1 - x.val ∧ 2 * p - 1 - x.val < off + g then
        a ⟨2 * p - 1 - x.val - off, by omega⟩
      else 0
    let um : ZMod (2 * p) → ℤ := fun x =>
      if h1 : off ≤ x.val ∧ x.val < off + g then a ⟨x.val - off, by omega⟩
      else if h2 : off ≤ 2 * p - 1 - x.val ∧ 2 * p - 1 - x.val < off + g then
        -(a ⟨2 * p - 1 - x.val - off, by omega⟩)
      else 0
    ∀ d : ZMod (2 * p),
      (∑ x : ZMod (2 * p), up x * up (x - d)) + (∑ x : ZMod (2 * p), um x * um (x - d)) =
      if d.val = 0 then 4 * apAuto g a 0
      else if d.val < p then 4 * apAuto g a d.val
      else if d.val = p then 0
      else 4 * apAuto g a (2 * p - d.val) := by
  intro up um d
  let α : ZMod (2 * p) → ℤ := fun x =>
    if h1 : off ≤ x.val ∧ x.val < off + g then a ⟨x.val - off, by omega⟩ else 0
  let β : ZMod (2 * p) → ℤ := fun x =>
    if h2 : off ≤ 2 * p - 1 - x.val ∧ 2 * p - 1 - x.val < off + g then
      a ⟨2 * p - 1 - x.val - off, by omega⟩ else 0
  have hup_eq : ∀ x : ZMod (2 * p), up x = α x + β x := by
    intro x
    have hxlt : x.val < 2 * p := ZMod.val_lt x
    by_cases h1 : off ≤ x.val ∧ x.val < off + g
    · have h2 : ¬ (off ≤ 2 * p - 1 - x.val ∧ 2 * p - 1 - x.val < off + g) := by omega
      simp [up, α, β, h1, h2]
    · simp [up, α, β, h1]
  have hum_eq : ∀ x : ZMod (2 * p), um x = α x - β x := by
    intro x
    have hxlt : x.val < 2 * p := ZMod.val_lt x
    by_cases h1 : off ≤ x.val ∧ x.val < off + g
    · have h2 : ¬ (off ≤ 2 * p - 1 - x.val ∧ 2 * p - 1 - x.val < off + g) := by omega
      simp [um, α, β, h1, h2]
    · by_cases h2 : off ≤ 2 * p - 1 - x.val ∧ 2 * p - 1 - x.val < off + g
      · simp [um, α, β, h1, h2]
      · simp [um, α, β, h1, h2]
  have hcancel : (∑ x : ZMod (2 * p), up x * up (x - d)) + (∑ x : ZMod (2 * p), um x * um (x - d)) =
      2 * (∑ x : ZMod (2 * p), α x * α (x - d)) + 2 * (∑ x : ZMod (2 * p), β x * β (x - d)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hup_eq x, hup_eq (x - d), hum_eq x, hum_eq (x - d)]
    ring
  have hβ_eq : ∀ x : ZMod (2 * p), β x = α (-x - 1) := by
    intro x
    have hval : (-x - 1).val = 2 * p - 1 - x.val := by
      have hxlt : x.val < 2 * p := ZMod.val_lt x
      have h1 : (-x - 1 : ZMod (2 * p)) = ((2 * p - 1 - x.val : ℕ) : ZMod (2 * p)) := by
        have hsum : (2 * p - 1 - x.val) + x.val + 1 = 2 * p := by omega
        have hcast : ((2 * p - 1 - x.val : ℕ) : ZMod (2 * p)) + (x.val : ZMod (2 * p)) + 1 = 0 := by
          have : ((2 * p - 1 - x.val + x.val + 1 : ℕ) : ZMod (2 * p)) = ((2 * p : ℕ) : ZMod (2 * p)) :=
            congrArg Nat.cast hsum
          simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at this
          exact this
        rw [ZMod.natCast_zmod_val] at hcast
        linear_combination -hcast
      rw [h1, ZMod.val_natCast_of_lt (by omega)]
    simp only [α, β, hval]
  have hsum_β : (∑ x : ZMod (2 * p), β x * β (x - d)) = ∑ x : ZMod (2 * p), α x * α (x - d) := by
    let invE : ZMod (2 * p) ≃ ZMod (2 * p) :=
      { toFun := fun x => -x - 1
        invFun := fun y => -y - 1
        left_inv := fun x => by ring
        right_inv := fun y => by ring }
    have h1 : (∑ x : ZMod (2 * p), β x * β (x - d)) =
        ∑ y : ZMod (2 * p), α y * α (y + d) := by
      refine Fintype.sum_equiv invE _ _ fun x => ?_
      dsimp only [invE, Equiv.coe_fn_mk]
      rw [hβ_eq x, hβ_eq (x - d)]
      congr 2; ring
    rw [h1]
    refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun y => ?_
    simp [mul_comm]
  rw [hcancel, hsum_β]
  have hα_eval : ∀ s : ℕ, s < p →
      (∑ x : ZMod (2 * p), α x * α (x - (s : ZMod (2 * p)))) = apAuto g a s := by
    intro s hs
    have hsum_fin : (∑ x : ZMod (2 * p), α x * α (x - (s : ZMod (2 * p)))) =
        ∑ i : Fin g, if hi : i.1 + s < g then a i * a ⟨i.1 + s, hi⟩ else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun i : Fin g => ((off + i.1 + s : ℕ) : ZMod (2 * p)))))]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun i _ => ?_
          set x : ZMod (2 * p) := ((off + i.1 + s : ℕ) : ZMod (2 * p))
          have hx_val : x.val = off + i.1 + s := ZMod.val_natCast_of_lt (by omega)
          have hxs_eq : x - (s : ZMod (2 * p)) = ((off + i.1 : ℕ) : ZMod (2 * p)) := by
            simp only [x, Nat.cast_add]; ring
          have hxs_val : (x - (s : ZMod (2 * p))).val = off + i.1 := by
            rw [hxs_eq, ZMod.val_natCast_of_lt (by omega)]
          by_cases hi : i.1 + s < g
          · simp only [hi, ↓reduceDIte]
            have hc1 : off ≤ x.val ∧ x.val < off + g := by omega
            have hc2 : off ≤ (x - (s : ZMod (2 * p))).val ∧ (x - (s : ZMod (2 * p))).val < off + g := by omega
            have h1 : α x = a ⟨i.1 + s, hi⟩ := by
              dsimp only [α]
              rw [dite_of_pos hc1]
              exact congrArg a (Fin.ext (by dsimp; omega))
            have h2 : α (x - (s : ZMod (2 * p))) = a i := by
              dsimp only [α]
              rw [dite_of_pos hc2]
              exact congrArg a (Fin.ext (by dsimp; omega))
            rw [h1, h2, mul_comm]
          · simp only [hi, ↓reduceDIte]
            have hc1 : ¬ (off ≤ x.val ∧ x.val < off + g) := by omega
            simp [α, hc1]
        · intro i _ j _ heq
          have hvi : ((off + i.1 + s : ℕ) : ZMod (2 * p)).val = off + i.1 + s :=
            ZMod.val_natCast_of_lt (by omega)
          have hvj : ((off + j.1 + s : ℕ) : ZMod (2 * p)).val = off + j.1 + s :=
            ZMod.val_natCast_of_lt (by omega)
          have hval_eq : ((off + i.1 + s : ℕ) : ZMod (2 * p)).val =
              ((off + j.1 + s : ℕ) : ZMod (2 * p)).val := congrArg ZMod.val heq
          exact Fin.ext (by omega)
      · intro x _ hnot
        have hxlt : x.val < 2 * p := ZMod.val_lt x
        by_cases hc1 : off ≤ x.val ∧ x.val < off + g
        · by_cases hc2 : off ≤ (x - (s : ZMod (2 * p))).val ∧ (x - (s : ZMod (2 * p))).val < off + g
          · exfalso
            have hval_sub : (x - (s : ZMod (2 * p))).val =
                if s ≤ x.val then x.val - s else x.val + 2 * p - s := by
              by_cases hle : s ≤ x.val
              · simp only [hle, ↓reduceIte]
                have heq : x - (s : ZMod (2 * p)) = ((x.val - s : ℕ) : ZMod (2 * p)) := by
                  have hsum : (x.val - s) + s = x.val := by omega
                  have hcast : ((x.val - s : ℕ) : ZMod (2 * p)) + (s : ZMod (2 * p)) = x := by
                    rw [← Nat.cast_add, hsum, ZMod.natCast_zmod_val]
                  exact (eq_sub_of_add_eq hcast).symm
                rw [heq, ZMod.val_natCast_of_lt (by omega)]
              · simp only [hle, ↓reduceIte]
                have heq : x - (s : ZMod (2 * p)) = ((x.val + 2 * p - s : ℕ) : ZMod (2 * p)) := by
                  have hsum : (x.val + 2 * p - s) + s = x.val + 2 * p := by omega
                  have hcast : ((x.val + 2 * p - s : ℕ) : ZMod (2 * p)) + (s : ZMod (2 * p)) = x := by
                    rw [← Nat.cast_add, hsum, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
                  exact (eq_sub_of_add_eq hcast).symm
                rw [heq, ZMod.val_natCast_of_lt (by omega)]
            by_cases hle : s ≤ x.val
            · simp only [hle, ↓reduceIte] at hval_sub
              apply hnot
              refine Finset.mem_image.mpr ⟨⟨x.val - s - off, by omega⟩, Finset.mem_univ _, ?_⟩
              have : off + (x.val - s - off) + s = x.val := by omega
              rw [this, ZMod.natCast_zmod_val]
            · simp only [hle, ↓reduceIte] at hval_sub
              omega
          · simp [α, hc2]
        · simp [α, hc1]
    exact hsum_fin
  have hd_lt : d.val < 2 * p := ZMod.val_lt d
  by_cases hd0 : d.val = 0
  · simp only [hd0, ↓reduceIte]
    have hd_eq : d = ((0 : ℕ) : ZMod (2 * p)) := by
      rw [← ZMod.natCast_zmod_val d, hd0]
    rw [hd_eq, hα_eval 0 hp]; ring
  · simp only [hd0, ↓reduceIte]
    by_cases hdp : d.val < p
    · simp only [hdp, ↓reduceIte]
      have hd_eq : d = (d.val : ZMod (2 * p)) := (ZMod.natCast_zmod_val d).symm
      conv_lhs => rw [hd_eq]
      rw [hα_eval d.val hdp]; ring
    · simp only [hdp, ↓reduceIte]
      by_cases hdeq : d.val = p
      · simp only [hdeq, ↓reduceIte]
        have hzero : ∀ x : ZMod (2 * p), α x * α (x - d) = 0 := by
          intro x
          by_cases hc1 : off ≤ x.val ∧ x.val < off + g
          · have hsub_val : (x - d).val = x.val + p := by
              have hxlt : x.val < 2 * p := ZMod.val_lt x
              have heq : x - d = ((x.val + p : ℕ) : ZMod (2 * p)) := by
                have h1 : d = (p : ZMod (2 * p)) := by rw [← ZMod.natCast_zmod_val d, hdeq]
                have h2 : ((x.val + p : ℕ) : ZMod (2 * p)) + (p : ZMod (2 * p)) = x := by
                  have : x.val + p + p = x.val + 2 * p := by omega
                  rw [← Nat.cast_add, this, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
                rw [h1]; exact (eq_sub_of_add_eq h2).symm
              rw [heq, ZMod.val_natCast_of_lt (by omega)]
            have hc2 : ¬ (off ≤ (x - d).val ∧ (x - d).val < off + g) := by omega
            simp [α, hc2]
          · simp [α, hc1]
        simp [hzero]
      · simp only [hdeq, ↓reduceIte]
        have hneg : ∑ x : ZMod (2 * p), α x * α (x - d) =
            ∑ x : ZMod (2 * p), α x * α (x - (-d)) := by
          refine Fintype.sum_equiv (Equiv.subRight d) _ _ fun x => ?_
          simp [mul_comm, sub_neg_eq_add]
        have hneg_val : (-d : ZMod (2 * p)) = ((2 * p - d.val : ℕ) : ZMod (2 * p)) := by
          have hsum : (2 * p - d.val) + d.val = 2 * p := by omega
          have hcast : ((2 * p - d.val : ℕ) : ZMod (2 * p)) + ((d.val : ℕ) : ZMod (2 * p)) = 0 := by
            rw [← Nat.cast_add, hsum, ZMod.natCast_self]
          rw [ZMod.natCast_zmod_val] at hcast
          exact (eq_neg_of_add_eq_zero_left hcast).symm
        rw [hneg, hneg_val, hα_eval (2 * p - d.val) (by omega)]
        ring

theorem hasHadamard_of_golay_sum (t : ℕ) (g : Fin t → ℕ)
    (hg : ∀ r : Fin t, 0 < g r ∧ ∃ a b : Fin (g r) → ℤ, IsGolayPair (g r) a b)
    (hp : 0 < ∑ r : Fin t, g r) :
    HasHadamard (2 ^ (4 * t + 3) * ∑ r : Fin t, g r) := by
  set p : ℕ := ∑ r : Fin t, g r
  have : NeZero (2 * p) := ⟨by omega⟩
  have hchoice : ∀ r : Fin t, ∃ ab : (Fin (g r) → ℤ) × (Fin (g r) → ℤ), IsGolayPair (g r) ab.1 ab.2 := by
    intro r; obtain ⟨_, a, b, hab⟩ := hg r; exact ⟨(a, b), hab⟩
  choose ab hab using hchoice
  let off : Fin t → ℕ := fun r => ∑ s ∈ Finset.univ.filter (fun s : Fin t => s.1 < r.1), g s
  have hoff_le : ∀ r : Fin t, off r + g r ≤ p := by
    intro r
    have hdisj : r ∉ Finset.univ.filter (fun s : Fin t => s.1 < r.1) := by simp
    have hsub : insert r (Finset.univ.filter (fun s : Fin t => s.1 < r.1)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset (f := g) hsub
    rw [Finset.sum_insert hdisj] at hsum
    dsimp only [off, p]; omega
  have hpart_exists : ∀ m : ℕ, m < p → ∃ r : Fin t, off r ≤ m ∧ m < off r + g r := by
    intro m hm
    have hprefix : ∀ k : ℕ, (hk : k ≤ t) →
        m < ∑ s ∈ Finset.univ.filter (fun s : Fin t => s.1 < k), g s →
        ∃ r : Fin t, r.1 < k ∧ off r ≤ m ∧ m < off r + g r := by
      intro k
      induction k with
      | zero => intro _ hlt; simp at hlt
      | succ k ih =>
        intro hk hlt
        have hk' : k < t := by omega
        let rk : Fin t := ⟨k, hk'⟩
        have hstep : Finset.univ.filter (fun s : Fin t => s.1 < k + 1) =
            insert rk (Finset.univ.filter (fun s : Fin t => s.1 < k)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, rk]; omega
        have hnot : rk ∉ Finset.univ.filter (fun s : Fin t => s.1 < k) := by simp [rk]
        rw [hstep, Finset.sum_insert hnot] at hlt
        by_cases hlt_prev : m < ∑ s ∈ Finset.univ.filter (fun s : Fin t => s.1 < k), g s
        · obtain ⟨r, hr1, hr2, hr3⟩ := ih (by omega) hlt_prev
          exact ⟨r, by omega, hr2, hr3⟩
        · have hoff_rk : off rk = ∑ s ∈ Finset.univ.filter (fun s : Fin t => s.1 < k), g s := rfl
          refine ⟨rk, by simp [rk], ?_, ?_⟩
          · rw [hoff_rk]; omega
          · rw [hoff_rk]; omega
    have hall : Finset.univ.filter (fun s : Fin t => s.1 < t) = Finset.univ := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s.2]
    have hlt' : m < ∑ s ∈ Finset.univ.filter (fun s : Fin t => s.1 < t), g s := by
      rw [hall]; exact hm
    obtain ⟨r, _, h1, h2⟩ := hprefix t le_rfl hlt'
    exact ⟨r, h1, h2⟩
  have hpart_unique : ∀ (m : ℕ) (r₁ r₂ : Fin t),
      off r₁ ≤ m → m < off r₁ + g r₁ → off r₂ ≤ m → m < off r₂ + g r₂ → r₁ = r₂ := by
    intro m r₁ r₂ h1a h1b h2a h2b
    by_contra hne
    have hlt_imp : ∀ (a b : Fin t), a.1 < b.1 → off a + g a ≤ off b := by
      intro a b hab_lt
      have hsub : insert a (Finset.univ.filter (fun s : Fin t => s.1 < a.1)) ⊆
          Finset.univ.filter (fun s : Fin t => s.1 < b.1) := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        rcases hs with rfl | hs <;> omega
      have hnot : a ∉ Finset.univ.filter (fun s : Fin t => s.1 < a.1) := by simp
      have hle := Finset.sum_le_sum_of_subset (f := g) hsub
      rw [Finset.sum_insert hnot] at hle
      dsimp only [off]; linarith
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have := hlt_imp r₁ r₂ hlt; omega
    · have := hlt_imp r₂ r₁ hgt; omega
  let seq : Fin t × Fin 4 → ZMod (2 * p) → ℤ := fun ⟨r, α⟩ x =>
    let f : Fin (g r) → ℤ := if α.1 = 0 ∨ α.1 = 2 then (ab r).1 else (ab r).2
    let ε : ℤ := kSign α
    if h1 : off r ≤ x.val ∧ x.val < off r + g r then f ⟨x.val - off r, by omega⟩
    else if h2 : off r ≤ 2 * p - 1 - x.val ∧ 2 * p - 1 - x.val < off r + g r then
      ε * f ⟨2 * p - 1 - x.val - off r, by omega⟩
    else 0
  have hseq_palin : ∀ (r : Fin t) (α : Fin 4) (d : ZMod (2 * p)),
      seq (r, α) (-d - 1) = kSign α * seq (r, α) d := by
    intro r α d
    have hval : (-d - 1).val = 2 * p - 1 - d.val := by
      have hdlt : d.val < 2 * p := ZMod.val_lt d
      have h1 : (-d - 1 : ZMod (2 * p)) = ((2 * p - 1 - d.val : ℕ) : ZMod (2 * p)) := by
        have hsum : (2 * p - 1 - d.val) + d.val + 1 = 2 * p := by omega
        have hcast : ((2 * p - 1 - d.val : ℕ) : ZMod (2 * p)) + (d.val : ZMod (2 * p)) + 1 = 0 := by
          have : ((2 * p - 1 - d.val + d.val + 1 : ℕ) : ZMod (2 * p)) = ((2 * p : ℕ) : ZMod (2 * p)) :=
            congrArg Nat.cast hsum
          simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at this
          exact this
        rw [ZMod.natCast_zmod_val] at hcast
        linear_combination -hcast
      rw [h1, ZMod.val_natCast_of_lt (by omega)]
    have hdlt : d.val < 2 * p := ZMod.val_lt d
    have hksq : kSign α * kSign α = 1 := by fin_cases α <;> decide
    have hbound := hoff_le r
    dsimp only [seq]
    by_cases h1 : off r ≤ d.val ∧ d.val < off r + g r
    · have h1' : ¬ (off r ≤ (-d - 1).val ∧ (-d - 1).val < off r + g r) := by omega
      have h2' : off r ≤ 2 * p - 1 - (-d - 1).val ∧ 2 * p - 1 - (-d - 1).val < off r + g r := by omega
      rw [dite_of_neg h1', dite_of_pos h2', dite_of_pos h1]
      exact congrArg (fun idx => kSign α * (if α.1 = 0 ∨ α.1 = 2 then (ab r).1 else (ab r).2) idx)
        (Fin.ext (by dsimp; omega))
    · by_cases h2 : off r ≤ 2 * p - 1 - d.val ∧ 2 * p - 1 - d.val < off r + g r
      · have h1' : off r ≤ (-d - 1).val ∧ (-d - 1).val < off r + g r := by omega
        rw [dite_of_pos h1', dite_of_neg h1, dite_of_pos h2]
        have heq_f : (if α.1 = 0 ∨ α.1 = 2 then (ab r).1 else (ab r).2) ⟨(-d - 1).val - off r, by omega⟩ =
            (if α.1 = 0 ∨ α.1 = 2 then (ab r).1 else (ab r).2) ⟨2 * p - 1 - d.val - off r, by omega⟩ :=
          congrArg _ (Fin.ext (by dsimp; omega))
        rw [heq_f]
        set val := (if α.1 = 0 ∨ α.1 = 2 then (ab r).1 else (ab r).2) ⟨2 * p - 1 - d.val - off r, by omega⟩
        calc val = 1 * val := (one_mul val).symm
          _ = (kSign α * kSign α) * val := by rw [hksq]
          _ = kSign α * (kSign α * val) := by ring
      · have h1' : ¬ (off r ≤ (-d - 1).val ∧ (-d - 1).val < off r + g r) := by omega
        have h2' : ¬ (off r ≤ 2 * p - 1 - (-d - 1).val ∧ 2 * p - 1 - (-d - 1).val < off r + g r) := by omega
        rw [dite_of_neg h1', dite_of_neg h2', dite_of_neg h1, dite_of_neg h2, mul_zero]
  let W : Fin t × Fin 4 → Matrix (Fin 4 × ZMod (2 * p)) (Fin 4 × ZMod (2 * p)) ℤ :=
    fun ra => Matrix.kroneckerMap (· * ·) (kBlock ra.2) (circMat (2 * p) (seq ra))
  have hW_cover : ∀ p1 p2 : Fin 4 × ZMod (2 * p),
      ∃ ra : Fin t × Fin 4, (W ra p1 p2 = 1 ∨ W ra p1 p2 = -1) ∧
        ∀ ra' : Fin t × Fin 4, ra' ≠ ra → W ra' p1 p2 = 0 := by
    intro ⟨i1, x1⟩ ⟨i2, x2⟩
    obtain ⟨α, hα_sign, hα_zero⟩ := kBlock_disjoint_cover i1 i2
    set d : ZMod (2 * p) := x2 - x1
    have hdlt : d.val < 2 * p := ZMod.val_lt d
    let m : ℕ := if d.val < p then d.val else 2 * p - 1 - d.val
    have hm_lt : m < p := by dsimp [m]; split_ifs <;> omega
    obtain ⟨r, hr1, hr2⟩ := hpart_exists m hm_lt
    refine ⟨(r, α), ?_, ?_⟩
    · have hseq_sign : seq (r, α) d = 1 ∨ seq (r, α) d = -1 := by
        have hsign_f : ∀ idx : Fin (g r),
            (if α.1 = 0 ∨ α.1 = 2 then (ab r).1 else (ab r).2) idx = 1 ∨
            (if α.1 = 0 ∨ α.1 = 2 then (ab r).1 else (ab r).2) idx = -1 := by
          intro idx
          split_ifs
          · exact (hab r).1 idx
          · exact (hab r).2.1 idx
        have hks : kSign α = 1 ∨ kSign α = -1 := by fin_cases α <;> simp [kSign]
        dsimp only [seq]
        by_cases hlt : d.val < p
        · have hm_eq : m = d.val := by simp [m, hlt]
          have hc1 : off r ≤ d.val ∧ d.val < off r + g r := ⟨by omega, by omega⟩
          rw [dite_of_pos hc1]
          exact hsign_f _
        · have hm_eq : m = 2 * p - 1 - d.val := by simp [m, hlt]
          have hbound := hoff_le r
          have hc1 : ¬ (off r ≤ d.val ∧ d.val < off r + g r) := by omega
          have hc2 : off r ≤ 2 * p - 1 - d.val ∧ 2 * p - 1 - d.val < off r + g r := ⟨by omega, by omega⟩
          rw [dite_of_neg hc1, dite_of_pos hc2]
          rcases hks with h1 | h1 <;> rcases hsign_f ⟨2 * p - 1 - d.val - off r, by omega⟩ with h2 | h2 <;>
            (rw [h1, h2]; decide)
      simp only [W, Matrix.kroneckerMap_apply, circMat, Matrix.of_apply]
      rcases hα_sign with h1 | h1 <;> rcases hseq_sign with h2 | h2 <;>
        (simp only [d, h1, h2]; decide)
    · intro ⟨r', α'⟩ hne
      simp only [W, Matrix.kroneckerMap_apply, circMat, Matrix.of_apply]
      by_cases hαeq : α' = α
      · subst hαeq
        have hrne : r' ≠ r := fun h => hne (by rw [h])
        have hseq0 : seq (r', α') d = 0 := by
          dsimp only [seq]
          have hbound := hoff_le r'
          by_cases hlt : d.val < p
          · have hm_eq : m = d.val := by simp [m, hlt]
            have hc1 : ¬ (off r' ≤ d.val ∧ d.val < off r' + g r') := by
              rintro ⟨ha, hb⟩
              exact hrne (hpart_unique m r' r (by omega) (by omega) hr1 hr2)
            have hc2 : ¬ (off r' ≤ 2 * p - 1 - d.val ∧ 2 * p - 1 - d.val < off r' + g r') := by omega
            simp [hc1, hc2]
          · have hm_eq : m = 2 * p - 1 - d.val := by simp [m, hlt]
            have hc1 : ¬ (off r' ≤ d.val ∧ d.val < off r' + g r') := by omega
            have hc2 : ¬ (off r' ≤ 2 * p - 1 - d.val ∧ 2 * p - 1 - d.val < off r' + g r') := by
              rintro ⟨ha, hb⟩
              exact hrne (hpart_unique m r' r (by omega) (by omega) hr1 hr2)
            simp [hc1, hc2]
        rw [show x2 - x1 = d from rfl, hseq0, mul_zero]
      · rw [hα_zero α' hαeq, zero_mul]
  have hW_comm : ∀ a b : Fin t × Fin 4, W a * (W b)ᵀ = W b * (W a)ᵀ := by
    intro ⟨r₁, α₁⟩ ⟨r₂, α₂⟩
    dsimp only [W]
    rw [← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      kBlock_comm_transpose α₁ α₂]
    have hks1 : kSign α₁ = 1 ∨ kSign α₁ = -1 := by fin_cases α₁ <;> simp [kSign]
    have hks2 : kSign α₂ = 1 ∨ kSign α₂ = -1 := by fin_cases α₂ <;> simp [kSign]
    rw [circMat_palin_comm_transpose (2 * p) (seq (r₁, α₁)) (seq (r₂, α₂))
      (kSign α₁) (kSign α₂) hks1 (hseq_palin r₁ α₁) (hseq_palin r₂ α₂)]
    ext p1 p2
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    have hsq : (kSign α₁ * kSign α₂) * (kSign α₁ * kSign α₂) = 1 := by
      rcases hks1 with h1 | h1 <;> rcases hks2 with h2 | h2 <;> simp [h1, h2]
    set s1 : ℤ := kSign α₁ * kSign α₂
    set v1 : ℤ := (kBlock α₂ * (kBlock α₁)ᵀ) p1.1 p2.1
    set v2 : ℤ := (circMat (2 * p) (seq (r₂, α₂)) * (circMat (2 * p) (seq (r₁, α₁)))ᵀ) p1.2 p2.2
    calc (s1 * v1) * (s1 * v2) = (s1 * s1) * (v1 * v2) := by ring
      _ = v1 * v2 := by rw [hsq, one_mul]
  have hW_sum_sq : ∑ ra : Fin t × Fin 4, W ra * (W ra)ᵀ = (8 * p : ℤ) • 1 := by
    have hterm : ∀ ra : Fin t × Fin 4,
        W ra * (W ra)ᵀ = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 4) (Fin 4) ℤ)
          (circMat (2 * p) (seq ra) * (circMat (2 * p) (seq ra))ᵀ) := by
      intro ⟨r, α⟩
      dsimp only [W]
      rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, kBlock_mul_transpose_self]
    simp_rw [hterm]
    ext ⟨i1, x1⟩ ⟨i2, x2⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    by_cases hi : i1 = i2
    · subst hi
      simp only [↓reduceIte, one_mul]
      rw [Fintype.sum_prod_type]
      set d : ZMod (2 * p) := x2 - x1
      have hdiag_mat : ∀ (r : Fin t) (α : Fin 4),
          (circMat (2 * p) (seq (r, α)) * (circMat (2 * p) (seq (r, α)))ᵀ) x1 x2 =
          ∑ y : ZMod (2 * p), seq (r, α) y * seq (r, α) (y - d) := by
        intro r α
        simp only [Matrix.mul_apply, Matrix.transpose_apply, circMat, Matrix.of_apply]
        refine Fintype.sum_equiv (Equiv.subRight x1) _ _ fun k => ?_
        have hsub : k - x2 = (k - x1) - d := by simp only [d]; ring
        rw [hsub]; rfl
      have hgolay_zero : ∀ (r : Fin t) (s : ℕ), 1 ≤ s →
          apAuto (g r) (ab r).1 s + apAuto (g r) (ab r).2 s = 0 := by
        intro r s hs1
        by_cases hlt : s < g r
        · exact (hab r).2.2 s hs1 hlt
        · have hz : ∀ f : Fin (g r) → ℤ, apAuto (g r) f s = 0 := fun f => by
            unfold apAuto
            refine Finset.sum_eq_zero fun i _ => ?_
            have hnot : ¬ i.1 + s < g r := by omega
            simp [hnot]
          rw [hz, hz, add_zero]
      have hpair : ∀ r : Fin t,
          (∑ α : Fin 4, (circMat (2 * p) (seq (r, α)) * (circMat (2 * p) (seq (r, α)))ᵀ) x1 x2) =
          if d.val = 0 then 8 * (g r : ℤ) else 0 := by
        intro r
        simp_rw [hdiag_mat r]
        rw [Fin.sum_univ_four]
        have h1 := palin_circ_sum_sq hp (hoff_le r) (ab r).1 d
        have h2 := palin_circ_sum_sq hp (hoff_le r) (ab r).2 d
        have hseq0 : seq (r, 0) = fun x =>
            if h1 : off r ≤ x.val ∧ x.val < off r + g r then (ab r).1 ⟨x.val - off r, by omega⟩
            else if h2 : off r ≤ 2 * p - 1 - x.val ∧ 2 * p - 1 - x.val < off r + g r then
              (ab r).1 ⟨2 * p - 1 - x.val - off r, by omega⟩
            else 0 := by
          ext x; dsimp only [seq, kSign]; simp
        have hseq2 : seq (r, 2) = fun x =>
            if h1 : off r ≤ x.val ∧ x.val < off r + g r then (ab r).1 ⟨x.val - off r, by omega⟩
            else if h2 : off r ≤ 2 * p - 1 - x.val ∧ 2 * p - 1 - x.val < off r + g r then
              -((ab r).1 ⟨2 * p - 1 - x.val - off r, by omega⟩)
            else 0 := by
          ext x; dsimp only [seq, kSign]; simp
        have hseq1 : seq (r, 1) = fun x =>
            if h1 : off r ≤ x.val ∧ x.val < off r + g r then (ab r).2 ⟨x.val - off r, by omega⟩
            else if h2 : off r ≤ 2 * p - 1 - x.val ∧ 2 * p - 1 - x.val < off r + g r then
              (ab r).2 ⟨2 * p - 1 - x.val - off r, by omega⟩
            else 0 := by
          ext x; dsimp only [seq, kSign]; simp
        have hseq3 : seq (r, 3) = fun x =>
            if h1 : off r ≤ x.val ∧ x.val < off r + g r then (ab r).2 ⟨x.val - off r, by omega⟩
            else if h2 : off r ≤ 2 * p - 1 - x.val ∧ 2 * p - 1 - x.val < off r + g r then
              -((ab r).2 ⟨2 * p - 1 - x.val - off r, by omega⟩)
            else 0 := by
          ext x; dsimp only [seq, kSign]; simp
        rw [show (∑ y : ZMod (2 * p), seq (r, 0) y * seq (r, 0) (y - d)) +
              (∑ y : ZMod (2 * p), seq (r, 1) y * seq (r, 1) (y - d)) +
              (∑ y : ZMod (2 * p), seq (r, 2) y * seq (r, 2) (y - d)) +
              (∑ y : ZMod (2 * p), seq (r, 3) y * seq (r, 3) (y - d)) =
            ((∑ y : ZMod (2 * p), seq (r, 0) y * seq (r, 0) (y - d)) +
              (∑ y : ZMod (2 * p), seq (r, 2) y * seq (r, 2) (y - d))) +
            ((∑ y : ZMod (2 * p), seq (r, 1) y * seq (r, 1) (y - d)) +
              (∑ y : ZMod (2 * p), seq (r, 3) y * seq (r, 3) (y - d))) by ring]
        rw [hseq0, hseq2, hseq1, hseq3, h1, h2]
        have hdlt : d.val < 2 * p := ZMod.val_lt d
        by_cases hd0 : d.val = 0
        · simp only [hd0, ↓reduceIte,
            apAuto_zero_of_sign (hab r).1, apAuto_zero_of_sign (hab r).2.1]
          ring
        · simp only [hd0, ↓reduceIte]
          by_cases hdp : d.val < p
          · simp only [hdp, ↓reduceIte]
            have hz := hgolay_zero r d.val (by omega)
            linarith
          · simp only [hdp, ↓reduceIte]
            by_cases hdeq : d.val = p
            · simp only [hdeq, ↓reduceIte]; norm_num
            · simp only [hdeq, ↓reduceIte]
              have hz := hgolay_zero r (2 * p - d.val) (by omega)
              linarith
      have htot : (∑ r : Fin t, ∑ α : Fin 4,
            (circMat (2 * p) (seq (r, α)) * (circMat (2 * p) (seq (r, α)))ᵀ) x1 x2) =
          ∑ r : Fin t, if d.val = 0 then 8 * (g r : ℤ) else 0 :=
        Finset.sum_congr rfl fun r _ => hpair r
      rw [htot]
      have hd_iff : d.val = 0 ↔ x1 = x2 := by
        constructor
        · intro hv
          have hd0 : d = 0 := by rw [← ZMod.natCast_zmod_val d, hv]; simp
          have : x2 - x1 = 0 := hd0
          exact (sub_eq_zero.mp this).symm
        · intro heq
          have hd0 : d = 0 := by simp [d, heq]
          rw [hd0, ZMod.val_zero]
      by_cases hx : x1 = x2
      · subst hx
        have hv0 : d.val = 0 := hd_iff.mpr rfl
        simp only [hv0, ↓reduceIte, mul_one, ← Finset.mul_sum, ← Nat.cast_sum]
        rfl
      · have hne : d.val ≠ 0 := fun hv => hx (hd_iff.mp hv)
        have hpair_ne : (i1, x1) ≠ (i1, x2) := fun hc => hx (congrArg Prod.snd hc)
        simp [hne, hpair_ne]
    · have hpair_ne : (i1, x1) ≠ (i2, x2) := fun hc => hi (congrArg Prod.fst hc)
      simp [hi, hpair_ne]
  let eIdx : Fin (4 * t) ≃ Fin t × Fin 4 :=
    (finProdFinEquiv.trans (Equiv.cast (by rw [mul_comm]))).symm
  let H : Matrix ((Fin (4 * t) → Bool) × (Fin 4 × ZMod (2 * p)))
                 ((Fin (4 * t) → Bool) × (Fin 4 × ZMod (2 * p))) ℤ :=
    ∑ a : Fin (4 * t), Matrix.kroneckerMap (· * ·) (cliffordHadamard (4 * t) a) (W (eIdx a))
  have hH_sign : ∀ i j, H i j = 1 ∨ H i j = -1 := by
    intro ⟨u1, p1⟩ ⟨u2, p2⟩
    obtain ⟨ra, hra_sign, hra_zero⟩ := hW_cover p1 p2
    let a₀ : Fin (4 * t) := eIdx.symm ra
    simp only [H, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    rw [Finset.sum_eq_single a₀]
    · have ha₀ : eIdx a₀ = ra := eIdx.apply_symm_apply ra
      rw [ha₀]
      rcases cliffordHadamard_sign (4 * t) a₀ u1 u2 with h1 | h1 <;>
        rcases hra_sign with h2 | h2 <;> simp [h1, h2]
    · intro a _ ha
      have hne : eIdx a ≠ ra := fun hc => ha (eIdx.injective (hc.trans (eIdx.apply_symm_apply ra).symm))
      rw [hra_zero (eIdx a) hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hH_orth : H * Hᵀ = ((2 ^ (4 * t + 3) * p : ℕ) : ℤ) • 1 := by
    have hH_trans : Hᵀ = ∑ b : Fin (4 * t),
        Matrix.kroneckerMap (· * ·) (cliffordHadamard (4 * t) b)ᵀ (W (eIdx b))ᵀ := by
      simp only [H, Matrix.transpose_sum, Matrix.kroneckerMap_transpose]
    rw [hH_trans, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, ← Matrix.mul_kronecker_mul]
    have hdiag_off :
        (∑ a : Fin (4 * t), ∑ b : Fin (4 * t),
          Matrix.kroneckerMap (· * ·)
            (cliffordHadamard (4 * t) a * (cliffordHadamard (4 * t) b)ᵀ)
            (W (eIdx a) * (W (eIdx b))ᵀ)) =
        (∑ a : Fin (4 * t),
          Matrix.kroneckerMap (· * ·)
            (cliffordHadamard (4 * t) a * (cliffordHadamard (4 * t) a)ᵀ)
            (W (eIdx a) * (W (eIdx a))ᵀ)) +
        (∑ a : Fin (4 * t), ∑ b ∈ Finset.univ.erase a,
          Matrix.kroneckerMap (· * ·)
            (cliffordHadamard (4 * t) a * (cliffordHadamard (4 * t) b)ᵀ)
            (W (eIdx a) * (W (eIdx b))ᵀ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    rw [hdiag_off]
    have hoff_zero :
        (∑ a : Fin (4 * t), ∑ b ∈ Finset.univ.erase a,
          Matrix.kroneckerMap (· * ·)
            (cliffordHadamard (4 * t) a * (cliffordHadamard (4 * t) b)ᵀ)
            (W (eIdx a) * (W (eIdx b))ᵀ)) = 0 := by
      set S := ∑ a : Fin (4 * t), ∑ b ∈ Finset.univ.erase a,
        Matrix.kroneckerMap (· * ·)
          (cliffordHadamard (4 * t) a * (cliffordHadamard (4 * t) b)ᵀ)
          (W (eIdx a) * (W (eIdx b))ᵀ)
      have h2S : S + S = 0 := by
        have hswap : S = ∑ a : Fin (4 * t), ∑ b ∈ Finset.univ.erase a,
            Matrix.kroneckerMap (· * ·)
              (cliffordHadamard (4 * t) b * (cliffordHadamard (4 * t) a)ᵀ)
              (W (eIdx a) * (W (eIdx b))ᵀ) := by
          dsimp only [S]
          have h1 : ∀ F : Fin (4 * t) → Fin (4 * t) →
              Matrix ((Fin (4 * t) → Bool) × Fin 4 × ZMod (2 * p))
                ((Fin (4 * t) → Bool) × Fin 4 × ZMod (2 * p)) ℤ,
              (∑ a : Fin (4 * t), ∑ b ∈ Finset.univ.erase a, F a b) =
              ∑ a : Fin (4 * t), ∑ b : Fin (4 * t), if b ≠ a then F a b else 0 := fun F => by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_filter]
            congr 1; ext b; simp [Finset.mem_erase]
          rw [h1, h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases h1 : a = b
          · subst h1; simp
          · have h2 : b ≠ a := Ne.symm h1
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
              hW_comm (eIdx b) (eIdx a)]
        calc S + S
            = (∑ a : Fin (4 * t), ∑ b ∈ Finset.univ.erase a,
                Matrix.kroneckerMap (· * ·)
                  (cliffordHadamard (4 * t) a * (cliffordHadamard (4 * t) b)ᵀ)
                  (W (eIdx a) * (W (eIdx b))ᵀ)) +
              (∑ a : Fin (4 * t), ∑ b ∈ Finset.univ.erase a,
                Matrix.kroneckerMap (· * ·)
                  (cliffordHadamard (4 * t) b * (cliffordHadamard (4 * t) a)ᵀ)
                  (W (eIdx a) * (W (eIdx b))ᵀ)) := by conv_lhs => rhs; rw [hswap]
          _ = ∑ a : Fin (4 * t), ∑ b ∈ Finset.univ.erase a,
                Matrix.kroneckerMap (· * ·)
                  (cliffordHadamard (4 * t) a * (cliffordHadamard (4 * t) b)ᵀ +
                   cliffordHadamard (4 * t) b * (cliffordHadamard (4 * t) a)ᵀ)
                  (W (eIdx a) * (W (eIdx b))ᵀ) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b _ => ?_
              ext p1 p2
              simp [Matrix.kroneckerMap_apply, add_mul]
          _ = 0 := by
              refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
              have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
              rw [cliffordHadamard_anti_amicable (4 * t) hab]
              ext p1 p2; simp [Matrix.kroneckerMap_apply]
      ext p1 p2
      have h2entry : S p1 p2 + S p1 p2 = 0 := congrArg (fun M => M p1 p2) h2S
      change S p1 p2 = 0
      omega
    rw [hoff_zero, add_zero]
    have hdiag_simp :
        (∑ a : Fin (4 * t),
          Matrix.kroneckerMap (· * ·)
            (cliffordHadamard (4 * t) a * (cliffordHadamard (4 * t) a)ᵀ)
            (W (eIdx a) * (W (eIdx a))ᵀ)) =
        Matrix.kroneckerMap (· * ·) ((2 ^ (4 * t) : ℤ) • (1 : Matrix (Fin (4 * t) → Bool) _ ℤ))
          (∑ ra : Fin t × Fin 4, W ra * (W ra)ᵀ) := by
      simp_rw [cliffordHadamard_mul_transpose_self]
      ext p1 p2
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv eIdx _ _ fun _ => rfl
    rw [hdiag_simp, hW_sum_sq]
    ext ⟨u1, p1⟩ ⟨u2, p2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    by_cases hu : u1 = u2 <;> by_cases hp' : p1 = p2
    · subst hu; subst hp'
      simp only [↓reduceIte, mul_one]
      rw [pow_add]; ring
    · have hprod : (u1, p1) ≠ (u2, p2) := fun h => hp' (congrArg Prod.snd h)
      simp [hp', hprod]
    · have hprod : (u1, p1) ≠ (u2, p2) := fun h => hu (congrArg Prod.fst h)
      simp [hu, hprod]
    · have hprod : (u1, p1) ≠ (u2, p2) := fun h => hu (congrArg Prod.fst h)
      simp [hu, hprod]
  have hcard : Fintype.card ((Fin (4 * t) → Bool) × (Fin 4 × ZMod (2 * p))) =
      2 ^ (4 * t + 3) * p := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ZMod.card]
    rw [pow_add]; ring
  let eFinal : Fin (2 ^ (4 * t + 3) * p) ≃ (Fin (4 * t) → Bool) × (Fin 4 × ZMod (2 * p)) :=
    (Fintype.equivFinOfCardEq hcard).symm
  exact hasHadamard_of_int (2 ^ (4 * t + 3) * p) eFinal H hH_sign hH_orth

end HadamardCond
