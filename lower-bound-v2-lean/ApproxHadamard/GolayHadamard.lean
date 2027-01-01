module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring


namespace ApproxHadamard.GolayHadamard

open scoped Matrix Kronecker


public abbrev IsHadamardOn {α : Type*} [Fintype α] [DecidableEq α] (H : Matrix α α ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (Fintype.card α : ℤ) • (1 : Matrix α α ℤ)

public def ExistsHadamard (n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℤ, IsHadamardOn H

public theorem ExistsHadamard_def (n : ℕ) :
    ExistsHadamard n ↔ ∃ H : Matrix (Fin n) (Fin n) ℤ, IsHadamardOn H := by rfl

public theorem existsHadamard_of_equiv {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hcard : Fintype.card α = n) (H : Matrix α α ℤ) (hH : IsHadamardOn H) :
    ExistsHadamard n := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hcard
  refine ⟨Matrix.reindex e e H, ?_, ?_⟩
  · intro i j
    simpa [Matrix.reindex_apply] using hH.1 (e.symm i) (e.symm j)
  · have htr : (Matrix.reindex e e H)ᵀ = Matrix.reindex e e Hᵀ := by
      ext i j; rfl
    rw [htr]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hH.2]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hcard]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
      simp [hij, hne]

def sylvesterH (m : ℕ) : Matrix (Fin m → Bool) (Fin m → Bool) ℤ :=
  Matrix.of fun x y => ∏ j : Fin m, if x j && y j then (-1 : ℤ) else 1

private theorem sylvesterH_entries (m : ℕ) (x y : Fin m → Bool) :
    sylvesterH m x y = 1 ∨ sylvesterH m x y = -1 := by
  change (∏ j : Fin m, if x j && y j then (-1 : ℤ) else 1) = 1 ∨ _
  have hmem : ∀ S : Finset (Fin m),
      (∏ j ∈ S, if x j && y j then (-1 : ℤ) else 1) = 1 ∨
      (∏ j ∈ S, if x j && y j then (-1 : ℤ) else 1) = -1 := by
    intro S
    induction S using Finset.cons_induction with
    | empty => left; simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      rcases ih with h | h <;> cases hx : (x a && y a) <;> (rw [h]; simp)
  exact hmem Finset.univ

private theorem sylvesterH_mul_transpose (m : ℕ) :
    sylvesterH m * (sylvesterH m)ᵀ = ((2 ^ m : ℕ) : ℤ) • (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℤ) := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    sylvesterH, Matrix.of_apply, smul_eq_mul]
  have hprod :
      ∑ y : Fin m → Bool,
        (∏ j : Fin m, if x j && y j then (-1 : ℤ) else 1) *
        (∏ j : Fin m, if z j && y j then (-1 : ℤ) else 1) =
      ∏ j : Fin m, ∑ b : Bool,
        (if x j && b then (-1 : ℤ) else 1) * (if z j && b then (-1 : ℤ) else 1) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.prod_mul_distrib]
  rw [hprod]
  by_cases hxz : x = z
  · subst hxz
    simp only [↓reduceIte, mul_one]
    have hterm : ∀ j : Fin m,
        ∑ b : Bool, (if x j && b then (-1 : ℤ) else 1) * (if x j && b then (-1 : ℤ) else 1) = 2 := by
      intro j; cases x j <;> decide
    simp_rw [hterm]
    simp
  · simp only [hxz, ↓reduceIte, mul_zero]
    have hex : ∃ j : Fin m, x j ≠ z j := by
      by_contra h
      push Not at h
      exact hxz (funext h)
    rcases hex with ⟨j₀, hj₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    cases hx : x j₀ <;> cases hz : z j₀ <;> simp_all

public theorem existsHadamard_pow_two (m : ℕ) : ExistsHadamard (2 ^ m) := by
  apply existsHadamard_of_equiv (α := Fin m → Bool) (by simp) (sylvesterH m)
  refine ⟨sylvesterH_entries m, ?_⟩
  rw [sylvesterH_mul_transpose m]
  simp

public theorem existsHadamard_mul {m n : ℕ} (hm : ExistsHadamard m) (hn : ExistsHadamard n) :
    ExistsHadamard (m * n) := by
  rcases hm with ⟨H₁, h1e, h1m⟩
  rcases hn with ⟨H₂, h2e, h2m⟩
  let K : Matrix (Fin m × Fin n) (Fin m × Fin n) ℤ := H₁ ⊗ₖ H₂
  apply existsHadamard_of_equiv (α := Fin m × Fin n) (by simp) K
  refine ⟨?_, ?_⟩
  · intro i j
    change H₁ i.1 j.1 * H₂ i.2 j.2 = 1 ∨ H₁ i.1 j.1 * H₂ i.2 j.2 = -1
    rcases h1e i.1 j.1 with h1 | h1 <;> rcases h2e i.2 j.2 with h2 | h2 <;> simp [h1, h2]
  · change (H₁ ⊗ₖ H₂) * (H₁ ⊗ₖ H₂)ᵀ = _
    rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, h1m, h2m]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff,
      Fintype.card_fin, Fintype.card_prod, smul_eq_mul]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]


public def aCorr (m : ℕ) (f g : ℤ → ℤ) (s : ℤ) : ℤ :=
  ∑ i ∈ Finset.Ico (0 : ℤ) (m : ℤ), f i * g (i + s)

public def IsGolayPair (m : ℕ) (a b : ℤ → ℤ) : Prop :=
  (∀ i : ℤ, (0 ≤ i ∧ i < m) → (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧
  (∀ i : ℤ, ¬(0 ≤ i ∧ i < m) → a i = 0 ∧ b i = 0) ∧
  (∀ s : ℤ, aCorr m a a s + aCorr m b b s = if s = 0 then (2 * m : ℤ) else 0)

public theorem IsGolayPair_def (m : ℕ) (a b : ℤ → ℤ) :
    IsGolayPair m a b ↔
      (∀ i : ℤ, (0 ≤ i ∧ i < m) → (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧
      (∀ i : ℤ, ¬(0 ≤ i ∧ i < m) → a i = 0 ∧ b i = 0) ∧
      (∀ s : ℤ, aCorr m a a s + aCorr m b b s = if s = 0 then (2 * m : ℤ) else 0) := by rfl

public def IsGolayLen (m : ℕ) : Prop :=
  0 < m ∧ ∃ a b : ℤ → ℤ, IsGolayPair m a b

public theorem IsGolayLen_def (m : ℕ) :
    IsGolayLen m ↔ 0 < m ∧ ∃ a b : ℤ → ℤ, IsGolayPair m a b := by rfl

private theorem aCorr_zero_of_ge {m : ℕ} {f g : ℤ → ℤ}
    (hg : ∀ i : ℤ, ¬(0 ≤ i ∧ i < m) → g i = 0) {s : ℤ} (hs : (m : ℤ) ≤ s ∨ s ≤ -(m : ℤ)) :
    aCorr m f g s = 0 := by
  unfold aCorr
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  have hnot : ¬(0 ≤ i + s ∧ i + s < m) := by omega
  rw [hg (i + s) hnot, mul_zero]

private theorem aCorr_rev {m : ℕ} (f g : ℤ → ℤ) (s : ℤ) :
    aCorr m (fun i => f ((m : ℤ) - 1 - i)) (fun i => g ((m : ℤ) - 1 - i)) s =
      aCorr m f g (-s) := by
  unfold aCorr
  refine Finset.sum_bij (fun i _ => (m : ℤ) - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
  · intro i₁ _ i₂ _ h; omega
  · intro j hj; refine ⟨(m : ℤ) - 1 - j, ?_, by omega⟩; rw [Finset.mem_Ico] at hj ⊢; omega
  · intro i _; dsimp only; congr 2; omega

private theorem aCorr_cross_cancel {m : ℕ} (a b : ℤ → ℤ) (s : ℤ)
    (ha0 : ∀ i : ℤ, ¬(0 ≤ i ∧ i < m) → a i = 0)
    (hb0 : ∀ i : ℤ, ¬(0 ≤ i ∧ i < m) → b i = 0) :
    aCorr m a (fun i => b ((m : ℤ) - 1 - i)) s -
    aCorr m b (fun i => a ((m : ℤ) - 1 - i)) s = 0 := by
  unfold aCorr
  rw [sub_eq_zero]
  by_cases hs : (m : ℤ) ≤ s ∨ s ≤ -(m : ℤ)
  · have h1 : ∑ i ∈ Finset.Ico (0 : ℤ) m, a i * b ((m : ℤ) - 1 - (i + s)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [hb0 _ (by omega), mul_zero]
    have h2 : ∑ i ∈ Finset.Ico (0 : ℤ) m, b i * a ((m : ℤ) - 1 - (i + s)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [ha0 _ (by omega), mul_zero]
    rw [h1, h2]
  · push Not at hs
    have hsum1 :
        ∑ i ∈ Finset.Ico (0 : ℤ) m, a i * b ((m : ℤ) - 1 - (i + s)) =
        ∑ i ∈ Finset.Ico (max (0 : ℤ) (-s)) (min (m : ℤ) ((m : ℤ) - s)),
          a i * b ((m : ℤ) - 1 - (i + s)) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
      · intro i hi hni
        rw [Finset.mem_Ico] at hi hni
        have hbad : ¬(0 ≤ (m : ℤ) - 1 - (i + s) ∧ (m : ℤ) - 1 - (i + s) < m) := by omega
        rw [hb0 _ hbad, mul_zero]
    have hsum2 :
        ∑ i ∈ Finset.Ico (0 : ℤ) m, b i * a ((m : ℤ) - 1 - (i + s)) =
        ∑ i ∈ Finset.Ico (max (0 : ℤ) (-s)) (min (m : ℤ) ((m : ℤ) - s)),
          b i * a ((m : ℤ) - 1 - (i + s)) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
      · intro i hi hni
        rw [Finset.mem_Ico] at hi hni
        have hbad : ¬(0 ≤ (m : ℤ) - 1 - (i + s) ∧ (m : ℤ) - 1 - (i + s) < m) := by omega
        rw [ha0 _ hbad, mul_zero]
    rw [hsum1, hsum2]
    refine Finset.sum_bij (fun i _ => (m : ℤ) - 1 - s - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; refine ⟨(m : ℤ) - 1 - s - j, ?_, by omega⟩; rw [Finset.mem_Ico] at hj ⊢; omega
    · intro i _
      have heq1 : (m : ℤ) - 1 - ((m : ℤ) - 1 - s - i + s) = i := by ring
      have heq2 : (m : ℤ) - 1 - s - i = (m : ℤ) - 1 - (i + s) := by ring
      rw [heq1, heq2, mul_comm]

private theorem isGolayLen_one : IsGolayLen 1 := by
  refine ⟨by omega, fun i => if i = 0 then 1 else 0, fun i => if i = 0 then 1 else 0, ?_, ?_, ?_⟩
  · intro i hi
    have h0 : i = 0 := by omega
    simp [h0]
  · intro i hi
    have h0 : i ≠ 0 := by omega
    simp [h0]
  · intro s
    unfold aCorr
    have hIco : Finset.Ico (0 : ℤ) (1 : ℕ) = {0} := by decide +kernel
    rw [hIco]
    by_cases hs : s = 0 <;> simp [hs]

private def listSeq (L : List ℤ) (i : ℤ) : ℤ :=
  if 0 ≤ i ∧ i < L.length then L.getD i.toNat 0 else 0

private theorem listSeq_out (L : List ℤ) {i : ℤ} (hi : ¬(0 ≤ i ∧ i < L.length)) :
    listSeq L i = 0 := by
  simp only [listSeq, hi, ↓reduceIte]

private theorem isGolayLen_two : IsGolayLen 2 := by
  let a := listSeq [1, 1]
  let b := listSeq [1, -1]
  refine ⟨by omega, a, b, ?_, ?_, ?_⟩
  · intro i hi
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl <;> simp [a, b, listSeq]
  · intro i hi
    exact ⟨listSeq_out [1, 1] hi, listSeq_out [1, -1] hi⟩
  · intro s
    by_cases hs : (2 : ℤ) ≤ s ∨ s ≤ -2
    · have h1 := aCorr_zero_of_ge (m := 2) (f := a) (g := a) (fun i hi => listSeq_out [1, 1] hi) hs
      have h2 := aCorr_zero_of_ge (m := 2) (f := b) (g := b) (fun i hi => listSeq_out [1, -1] hi) hs
      have hs0 : s ≠ 0 := by omega
      rw [h1, h2]; simp [hs0]
    · have hcases : s = -1 ∨ s = 0 ∨ s = 1 := by omega
      rcases hcases with rfl | rfl | rfl <;> decide +kernel

private theorem isGolayLen_ten : IsGolayLen 10 := by
  let La : List ℤ := [1, 1, -1, 1, -1, 1, -1, -1, 1, 1]
  let Lb : List ℤ := [1, 1, -1, 1, 1, 1, 1, 1, -1, -1]
  let a := listSeq La
  let b := listSeq Lb
  refine ⟨by omega, a, b, ?_, ?_, ?_⟩
  · intro i hi
    have hfin : ∃ k : Fin 10, i = (k : ℤ) := ⟨⟨i.toNat, by omega⟩, by simp; omega⟩
    rcases hfin with ⟨k, rfl⟩
    fin_cases k <;> decide +kernel
  · intro i hi
    exact ⟨listSeq_out La hi, listSeq_out Lb hi⟩
  · intro s
    by_cases hs : (10 : ℤ) ≤ s ∨ s ≤ -10
    · have h1 := aCorr_zero_of_ge (m := 10) (f := a) (g := a) (fun i hi => listSeq_out La hi) hs
      have h2 := aCorr_zero_of_ge (m := 10) (f := b) (g := b) (fun i hi => listSeq_out Lb hi) hs
      have hs0 : s ≠ 0 := by omega
      rw [h1, h2]; simp [hs0]
    · have hfin : ∃ k : Fin 19, s = (k : ℤ) - 9 := ⟨⟨(s + 9).toNat, by omega⟩, by simp; omega⟩
      rcases hfin with ⟨k, rfl⟩
      fin_cases k <;> decide +kernel

public theorem isGolayLen_mul {m n : ℕ} (hm : IsGolayLen m) (hn : IsGolayLen n) :
    IsGolayLen (m * n) := by
  rcases hm with ⟨hm0, a, b, hab_in, hab_out, hab_corr⟩
  rcases hn with ⟨hn0, c, d, hcd_in, hcd_out, hcd_corr⟩
  let cp : ℤ → ℤ := fun r => if c r = d r then c r else 0
  let cm : ℤ → ℤ := fun r => if c r = d r then 0 else c r
  let A : ℤ → ℤ := fun k =>
    if 0 ≤ k ∧ k < (m * n : ℕ) then
      cp (k / m) * a (k % m) + cm (k / m) * b ((m : ℤ) - 1 - k % m)
    else 0
  let B : ℤ → ℤ := fun k =>
    if 0 ≤ k ∧ k < (m * n : ℕ) then
      cp (k / m) * b (k % m) - cm (k / m) * a ((m : ℤ) - 1 - k % m)
    else 0
  have hcp_out : ∀ r : ℤ, ¬(0 ≤ r ∧ r < n) → cp r = 0 := fun r hr => by
    have := (hcd_out r hr).1; simp [cp, this]
  have hcm_out : ∀ r : ℤ, ¬(0 ≤ r ∧ r < n) → cm r = 0 := fun r hr => by
    have := (hcd_out r hr).1; simp [cm, this]
  have hm_pos : (0 : ℤ) < m := by omega
  have hA_eq : ∀ r i : ℤ, 0 ≤ i → i < m →
      A (r * m + i) = cp r * a i + cm r * b ((m : ℤ) - 1 - i) := by
    intro r i hi0 him
    have hdiv : (r * m + i) / m = r := by
      rw [Int.add_ediv_of_dvd_left (dvd_mul_left (m : ℤ) r),
        Int.mul_ediv_cancel r (by omega), Int.ediv_eq_zero_of_lt hi0 him, add_zero]
    have hmod : (r * m + i) % m = i := by
      rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt hi0 him]
    by_cases hr : 0 ≤ r ∧ r < n
    · have hk : 0 ≤ r * m + i ∧ r * m + i < ((m * n : ℕ) : ℤ) := by
        rw [Nat.cast_mul]; constructor <;> nlinarith
      simp only [A, hk, and_self, ↓reduceIte, hdiv, hmod]
    · have hk : ¬(0 ≤ r * m + i ∧ r * m + i < ((m * n : ℕ) : ℤ)) := by
        rw [Nat.cast_mul]; intro ⟨h1, h2⟩; apply hr; constructor <;> nlinarith
      simp only [A, hk, ↓reduceIte, hcp_out r hr, hcm_out r hr, zero_mul, add_zero]
  have hB_eq : ∀ r i : ℤ, 0 ≤ i → i < m →
      B (r * m + i) = cp r * b i - cm r * a ((m : ℤ) - 1 - i) := by
    intro r i hi0 him
    have hdiv : (r * m + i) / m = r := by
      rw [Int.add_ediv_of_dvd_left (dvd_mul_left (m : ℤ) r),
        Int.mul_ediv_cancel r (by omega), Int.ediv_eq_zero_of_lt hi0 him, add_zero]
    have hmod : (r * m + i) % m = i := by
      rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt hi0 him]
    by_cases hr : 0 ≤ r ∧ r < n
    · have hk : 0 ≤ r * m + i ∧ r * m + i < ((m * n : ℕ) : ℤ) := by
        rw [Nat.cast_mul]; constructor <;> nlinarith
      simp only [B, hk, and_self, ↓reduceIte, hdiv, hmod]
    · have hk : ¬(0 ≤ r * m + i ∧ r * m + i < ((m * n : ℕ) : ℤ)) := by
        rw [Nat.cast_mul]; intro ⟨h1, h2⟩; apply hr; constructor <;> nlinarith
      simp only [B, hk, ↓reduceIte, hcp_out r hr, hcm_out r hr, zero_mul, sub_zero]
  refine ⟨Nat.mul_pos hm0 hn0, A, B, ?_, ?_, ?_⟩
  · intro k hk
    have hi0 : 0 ≤ k % m := Int.emod_nonneg k (by omega)
    have him : k % m < m := Int.emod_lt_of_pos k hm_pos
    have hr : 0 ≤ k / m ∧ k / m < n := by
      have hmn : (k : ℤ) < (m : ℤ) * (n : ℤ) := by simpa [Nat.cast_mul] using hk.2
      constructor
      · exact Int.ediv_nonneg hk.1 (by omega)
      · exact Int.ediv_lt_of_lt_mul hm_pos (by linarith)
    have hcd := hcd_in (k / m) hr
    have hab1 := hab_in (k % m) ⟨hi0, him⟩
    have hab2 := hab_in ((m : ℤ) - 1 - k % m) (by omega)
    simp only [A, B, hk, and_self, ↓reduceIte, cp, cm]
    rcases hcd.1 with hc | hc <;> rcases hcd.2 with hd | hd <;>
      rcases hab1.1 with ha1 | ha1 <;> rcases hab1.2 with hb1 | hb1 <;>
      rcases hab2.1 with ha2 | ha2 <;> rcases hab2.2 with hb2 | hb2 <;>
      simp [hc, hd, ha1, hb1, ha2, hb2]
  · intro k hk; simp only [A, B, hk, ↓reduceIte, and_self]
  · intro s
    let q : ℤ := s / m
    let t : ℤ := s % m
    have ht0 : 0 ≤ t := Int.emod_nonneg s (by omega)
    have htm : t < m := Int.emod_lt_of_pos s hm_pos
    have hs_eq : s = q * m + t := by
      have h := ((Int.ediv_emod_unique (a := s) hm_pos).mp ⟨rfl, rfl⟩).1
      linarith
    have hsplit : ∀ f : ℤ → ℤ,
        aCorr (m * n) f f s =
        ∑ r ∈ Finset.Ico (0 : ℤ) n, ∑ i ∈ Finset.Ico (0 : ℤ) m,
          f (r * m + i) * f (r * m + i + s) := by
      intro f
      unfold aCorr
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun k _ => (k / m, k % m)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
        have hmn : k < (m : ℤ) * (n : ℤ) := by simpa [Nat.cast_mul] using hk.2
        exact ⟨⟨Int.ediv_nonneg hk.1 (by omega), Int.ediv_lt_of_lt_mul hm_pos (by linarith)⟩,
          ⟨Int.emod_nonneg k (by omega), Int.emod_lt_of_pos k hm_pos⟩⟩
      · intro k₁ _ k₂ _ h
        simp only [Prod.mk.injEq] at h
        have e1 := ((Int.ediv_emod_unique (a := k₁) hm_pos).mp ⟨rfl, rfl⟩).1
        have e2 := ((Int.ediv_emod_unique (a := k₂) hm_pos).mp ⟨rfl, rfl⟩).1
        nlinarith
      · intro ⟨r, i⟩ hri
        rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hri
        refine ⟨r * m + i, ?_, ?_⟩
        · rw [Finset.mem_Ico]; push_cast; constructor <;> nlinarith
        · ext
          · simp only
            rw [Int.add_ediv_of_dvd_left (dvd_mul_left (m : ℤ) r),
              Int.mul_ediv_cancel r (by omega), Int.ediv_eq_zero_of_lt hri.2.1 hri.2.2, add_zero]
          · simp only
            rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt hri.2.1 hri.2.2]
      · intro k _
        have hk : k / m * m + k % m = k := by
          have := ((Int.ediv_emod_unique (a := k) hm_pos).mp ⟨rfl, rfl⟩).1; linarith
        simp [hk]
    rw [hsplit A, hsplit B, ← Finset.sum_add_distrib]
    have hinner : ∀ r ∈ Finset.Ico (0 : ℤ) n,
        (∑ i ∈ Finset.Ico (0 : ℤ) m, A (r * m + i) * A (r * m + i + s)) +
        (∑ i ∈ Finset.Ico (0 : ℤ) m, B (r * m + i) * B (r * m + i + s)) =
        (cp r * cp (r + q) + cm r * cm (r + q)) * (aCorr m a a t + aCorr m b b t) +
        (cp r * cp (r + q + 1) + cm r * cm (r + q + 1)) * (aCorr m a a (t - m) + aCorr m b b (t - m)) := by
      intro r _
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ i ∈ Finset.Ico (0 : ℤ) m,
          A (r * m + i) * A (r * m + i + s) + B (r * m + i) * B (r * m + i + s) =
          (if i + t < m then
            (cp r * cp (r + q)) * (a i * a (i + t) + b i * b (i + t)) +
            (cm r * cm (r + q)) * (b ((m : ℤ) - 1 - i) * b ((m : ℤ) - 1 - (i + t)) +
              a ((m : ℤ) - 1 - i) * a ((m : ℤ) - 1 - (i + t))) +
            (cp r * cm (r + q)) * (a i * b ((m : ℤ) - 1 - (i + t)) - b i * a ((m : ℤ) - 1 - (i + t))) +
            (cm r * cp (r + q)) * (b ((m : ℤ) - 1 - i) * a (i + t) - a ((m : ℤ) - 1 - i) * b (i + t))
          else
            (cp r * cp (r + q + 1)) * (a i * a (i + (t - m)) + b i * b (i + (t - m))) +
            (cm r * cm (r + q + 1)) * (b ((m : ℤ) - 1 - i) * b ((m : ℤ) - 1 - (i + (t - m))) +
              a ((m : ℤ) - 1 - i) * a ((m : ℤ) - 1 - (i + (t - m)))) +
            (cp r * cm (r + q + 1)) * (a i * b ((m : ℤ) - 1 - (i + (t - m))) - b i * a ((m : ℤ) - 1 - (i + (t - m)))) +
            (cm r * cp (r + q + 1)) * (b ((m : ℤ) - 1 - i) * a (i + (t - m)) - a ((m : ℤ) - 1 - i) * b (i + (t - m)))) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        rw [hA_eq r i hi.1 hi.2, hB_eq r i hi.1 hi.2]
        by_cases hit : i + t < m
        · have heq : r * m + i + s = (r + q) * m + (i + t) := by rw [hs_eq]; ring
          rw [heq, hA_eq (r + q) (i + t) (by omega) hit, hB_eq (r + q) (i + t) (by omega) hit]
          simp only [hit, ↓reduceIte]; ring
        · have heq : r * m + i + s = (r + q + 1) * m + (i + (t - m)) := by rw [hs_eq]; ring
          rw [heq, hA_eq (r + q + 1) (i + (t - m)) (by omega) (by omega),
            hB_eq (r + q + 1) (i + (t - m)) (by omega) (by omega)]
          simp only [hit, ↓reduceIte]; ring
      rw [Finset.sum_congr rfl hterm]
      have hfull : ∀ i ∈ Finset.Ico (0 : ℤ) m,
          (if i + t < m then
            (cp r * cp (r + q)) * (a i * a (i + t) + b i * b (i + t)) +
            (cm r * cm (r + q)) * (b ((m : ℤ) - 1 - i) * b ((m : ℤ) - 1 - (i + t)) +
              a ((m : ℤ) - 1 - i) * a ((m : ℤ) - 1 - (i + t))) +
            (cp r * cm (r + q)) * (a i * b ((m : ℤ) - 1 - (i + t)) - b i * a ((m : ℤ) - 1 - (i + t))) +
            (cm r * cp (r + q)) * (b ((m : ℤ) - 1 - i) * a (i + t) - a ((m : ℤ) - 1 - i) * b (i + t))
          else
            (cp r * cp (r + q + 1)) * (a i * a (i + (t - m)) + b i * b (i + (t - m))) +
            (cm r * cm (r + q + 1)) * (b ((m : ℤ) - 1 - i) * b ((m : ℤ) - 1 - (i + (t - m))) +
              a ((m : ℤ) - 1 - i) * a ((m : ℤ) - 1 - (i + (t - m)))) +
            (cp r * cm (r + q + 1)) * (a i * b ((m : ℤ) - 1 - (i + (t - m))) - b i * a ((m : ℤ) - 1 - (i + (t - m)))) +
            (cm r * cp (r + q + 1)) * (b ((m : ℤ) - 1 - i) * a (i + (t - m)) - a ((m : ℤ) - 1 - i) * b (i + (t - m)))) =
          ((cp r * cp (r + q)) * (a i * a (i + t) + b i * b (i + t)) +
           (cm r * cm (r + q)) * (b ((m : ℤ) - 1 - i) * b ((m : ℤ) - 1 - (i + t)) +
             a ((m : ℤ) - 1 - i) * a ((m : ℤ) - 1 - (i + t))) +
           (cp r * cm (r + q)) * (a i * b ((m : ℤ) - 1 - (i + t)) - b i * a ((m : ℤ) - 1 - (i + t))) +
           (cm r * cp (r + q)) * (b ((m : ℤ) - 1 - i) * a (i + t) - a ((m : ℤ) - 1 - i) * b (i + t))) +
          ((cp r * cp (r + q + 1)) * (a i * a (i + (t - m)) + b i * b (i + (t - m))) +
           (cm r * cm (r + q + 1)) * (b ((m : ℤ) - 1 - i) * b ((m : ℤ) - 1 - (i + (t - m))) +
             a ((m : ℤ) - 1 - i) * a ((m : ℤ) - 1 - (i + (t - m)))) +
           (cp r * cm (r + q + 1)) * (a i * b ((m : ℤ) - 1 - (i + (t - m))) - b i * a ((m : ℤ) - 1 - (i + (t - m)))) +
           (cm r * cp (r + q + 1)) * (b ((m : ℤ) - 1 - i) * a (i + (t - m)) - a ((m : ℤ) - 1 - i) * b (i + (t - m)))) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        by_cases hit : i + t < m
        · have h1 := hab_out (i + (t - m)) (by omega)
          have h2 := hab_out ((m : ℤ) - 1 - (i + (t - m))) (by omega)
          simp [hit, h1.1, h1.2, h2.1, h2.2]
        · have h1 := hab_out (i + t) (by omega)
          have h2 := hab_out ((m : ℤ) - 1 - (i + t)) (by omega)
          simp [hit, h1.1, h1.2, h2.1, h2.2]
      rw [Finset.sum_congr rfl hfull]
      have ha0 : ∀ i : ℤ, ¬(0 ≤ i ∧ i < m) → a i = 0 := fun i hi => (hab_out i hi).1
      have hb0 : ∀ i : ℤ, ¬(0 ≤ i ∧ i < m) → b i = 0 := fun i hi => (hab_out i hi).2
      have hpiece : ∀ (u : ℤ) (c1 c2 c3 c4 : ℤ),
          ∑ i ∈ Finset.Ico (0 : ℤ) m,
            (c1 * (a i * a (i + u) + b i * b (i + u)) +
             c2 * (b ((m : ℤ) - 1 - i) * b ((m : ℤ) - 1 - (i + u)) +
               a ((m : ℤ) - 1 - i) * a ((m : ℤ) - 1 - (i + u))) +
             c3 * (a i * b ((m : ℤ) - 1 - (i + u)) - b i * a ((m : ℤ) - 1 - (i + u))) +
             c4 * (b ((m : ℤ) - 1 - i) * a (i + u) - a ((m : ℤ) - 1 - i) * b (i + u))) =
          (c1 + c2) * (aCorr m a a u + aCorr m b b u) := by
        intro u c1 c2 c3 c4
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h1 : ∑ i ∈ Finset.Ico (0 : ℤ) m, a i * a (i + u) +
            ∑ i ∈ Finset.Ico (0 : ℤ) m, b i * b (i + u) = aCorr m a a u + aCorr m b b u := rfl
        have h2 : ∑ i ∈ Finset.Ico (0 : ℤ) m, b ((m : ℤ) - 1 - i) * b ((m : ℤ) - 1 - (i + u)) +
            ∑ i ∈ Finset.Ico (0 : ℤ) m, a ((m : ℤ) - 1 - i) * a ((m : ℤ) - 1 - (i + u)) =
            aCorr m a a u + aCorr m b b u := by
          have hb' := aCorr_rev (m := m) b b u
          have ha' := aCorr_rev (m := m) a a u
          change aCorr m (fun i => b ((m : ℤ) - 1 - i)) (fun i => b ((m : ℤ) - 1 - i)) u +
            aCorr m (fun i => a ((m : ℤ) - 1 - i)) (fun i => a ((m : ℤ) - 1 - i)) u = _
          rw [hb', ha', add_comm, hab_corr (-u), hab_corr u]
          by_cases hu : u = 0 <;> simp [hu]
        have h3 : ∑ i ∈ Finset.Ico (0 : ℤ) m, a i * b ((m : ℤ) - 1 - (i + u)) -
            ∑ i ∈ Finset.Ico (0 : ℤ) m, b i * a ((m : ℤ) - 1 - (i + u)) = 0 :=
          aCorr_cross_cancel a b u ha0 hb0
        have h4 : ∑ i ∈ Finset.Ico (0 : ℤ) m, b ((m : ℤ) - 1 - i) * a (i + u) -
            ∑ i ∈ Finset.Ico (0 : ℤ) m, a ((m : ℤ) - 1 - i) * b (i + u) = 0 := by
          have hrev := aCorr_cross_cancel b a (-u) hb0 ha0
          have hfa : aCorr m (fun i => b ((m : ℤ) - 1 - i)) a u =
              aCorr m b (fun i => a ((m : ℤ) - 1 - i)) (-u) := by
            have := aCorr_rev (m := m) b (fun i => a ((m : ℤ) - 1 - i)) u
            simpa [sub_sub_cancel] using this
          have hfb : aCorr m (fun i => a ((m : ℤ) - 1 - i)) b u =
              aCorr m a (fun i => b ((m : ℤ) - 1 - i)) (-u) := by
            have := aCorr_rev (m := m) a (fun i => b ((m : ℤ) - 1 - i)) u
            simpa [sub_sub_cancel] using this
          change aCorr m (fun i => b ((m : ℤ) - 1 - i)) a u -
            aCorr m (fun i => a ((m : ℤ) - 1 - i)) b u = 0
          rw [hfa, hfb]; exact hrev
        rw [h1, h2, h3, h4]; ring
      rw [Finset.sum_add_distrib, hpiece t, hpiece (t - m)]
    rw [Finset.sum_congr rfl hinner]
    have htm_ne : t - m ≠ 0 := by omega
    rw [hab_corr t, hab_corr (t - m)]
    simp only [htm_ne, ↓reduceIte, mul_zero, add_zero]
    by_cases ht : t = 0
    · simp only [ht, ↓reduceIte]
      rw [← Finset.sum_mul]
      have hcpcm : ∀ r ∈ Finset.Ico (0 : ℤ) n,
          2 * (cp r * cp (r + q) + cm r * cm (r + q)) =
          c r * c (r + q) + d r * d (r + q) := by
        intro r hr
        rw [Finset.mem_Ico] at hr
        have h1 := hcd_in r hr
        by_cases h2 : 0 ≤ r + q ∧ r + q < n
        · have hrq := hcd_in (r + q) h2
          simp only [cp, cm]
          rcases h1.1 with hc1 | hc1 <;> rcases h1.2 with hd1 | hd1 <;>
            rcases hrq.1 with hc2 | hc2 <;> rcases hrq.2 with hd2 | hd2 <;>
            simp [hc1, hd1, hc2, hd2]
        · have hrq := hcd_out (r + q) h2
          simp [cp, cm, hrq.1, hrq.2]
      have hsum_cd : 2 * ∑ r ∈ Finset.Ico (0 : ℤ) n, (cp r * cp (r + q) + cm r * cm (r + q)) =
          aCorr n c c q + aCorr n d d q := by
        rw [Finset.mul_sum, Finset.sum_congr rfl hcpcm, Finset.sum_add_distrib]; rfl
      rw [hcd_corr q] at hsum_cd
      have hs0_iff : s = 0 ↔ q = 0 := by
        constructor
        · intro h; subst h; simp [q]
        · intro h; rw [hs_eq, h, ht]; ring
      by_cases hq : q = 0
      · have hs0 : s = 0 := hs0_iff.mpr hq
        simp only [hs0, hq, ↓reduceIte] at hsum_cd ⊢
        rw [Nat.cast_mul]
        linear_combination (m : ℤ) * hsum_cd
      · have hs0 : s ≠ 0 := fun h => hq (hs0_iff.mp h)
        simp only [hs0, hq, ↓reduceIte] at hsum_cd ⊢
        linear_combination (m : ℤ) * hsum_cd
    · have hs0 : s ≠ 0 := by intro h; subst h; exact ht (by simp [t])
      simp [ht, hs0]

public theorem isGolayLen_pow_two_mul_pow_ten (a b : ℕ) : IsGolayLen (2 ^ a * 10 ^ b) := by
  have hpow : ∀ {g : ℕ}, IsGolayLen g → ∀ k : ℕ, IsGolayLen (g ^ k) := by
    intro g hg k
    induction k with
    | zero => simpa using isGolayLen_one
    | succ k ih => rw [pow_succ]; exact isGolayLen_mul ih hg
  exact isGolayLen_mul (hpow isGolayLen_two a) (hpow isGolayLen_ten b)


def cliffordP (w : ℕ) (k : Fin w) : Matrix (Fin w → Bool) (Fin w → Bool) ℤ :=
  Matrix.of fun x y =>
    if y = Function.update x k (!x k) then
      ∏ j : Fin w, if j ≤ k then (if x j then (-1 : ℤ) else 1) else 1
    else 0

private theorem cliffordP_transpose (w : ℕ) (k : Fin w) :
    (cliffordP w k)ᵀ = -(cliffordP w k) := by
  ext x y
  simp only [Matrix.transpose_apply, Matrix.neg_apply, cliffordP, Matrix.of_apply]
  have hiff : x = Function.update y k (!y k) ↔ y = Function.update x k (!x k) := by
    constructor
    · intro h; ext j; by_cases hj : j = k
      · subst hj; rw [Function.update_self, h, Function.update_self, Bool.not_not]
      · rw [Function.update_of_ne hj, h, Function.update_of_ne hj]
    · intro h; ext j; by_cases hj : j = k
      · subst hj; rw [Function.update_self, h, Function.update_self, Bool.not_not]
      · rw [Function.update_of_ne hj, h, Function.update_of_ne hj]
  by_cases hy : y = Function.update x k (!x k)
  · have hx : x = Function.update y k (!y k) := hiff.mpr hy
    rw [ite_eq_left_iff.mpr (fun hc => absurd hx hc), ite_eq_left_iff.mpr (fun hc => absurd hy hc)]
    have hsplit : ∀ v : Fin w → Bool,
        (∏ j : Fin w, if j ≤ k then (if v j then (-1 : ℤ) else 1) else 1) =
        (if v k then (-1 : ℤ) else 1) *
        ∏ j ∈ Finset.univ.erase k, if j ≤ k then (if v j then (-1 : ℤ) else 1) else 1 := by
      intro v
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [le_refl, ↓reduceIte]
    rw [hsplit y, hsplit x]
    have heq_rest :
        (∏ j ∈ Finset.univ.erase k, if j ≤ k then (if y j then (-1 : ℤ) else 1) else 1) =
        (∏ j ∈ Finset.univ.erase k, if j ≤ k then (if x j then (-1 : ℤ) else 1) else 1) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      rw [hy, Function.update_of_ne hjk]
    rw [heq_rest, hy, Function.update_self]
    cases x k <;> simp
  · have hx : x ≠ Function.update y k (!y k) := fun h => hy (hiff.mp h)
    simp [hx, hy]

private theorem cliffordP_mul_transpose_self (w : ℕ) (k : Fin w) :
    cliffordP w k * (cliffordP w k)ᵀ = 1 := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, cliffordP, Matrix.of_apply]
  rw [Finset.sum_eq_single (Function.update x k (!x k))]
  · by_cases hxz : x = z
    · subst hxz
      simp only [↓reduceIte]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j _ => ?_
      by_cases hjk : j ≤ k <;> cases x j <;> simp [hjk]
    · have hne : Function.update x k (!x k) ≠ Function.update z k (!z k) := by
        intro h
        apply hxz
        ext j
        by_cases hj : j = k
        · subst hj
          have := congrFun h j
          simp only [Function.update_self, Bool.not_inj_iff] at this
          exact this
        · have := congrFun h j
          simpa [Function.update_of_ne hj] using this
      simp [hne, hxz]
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem cliffordP_anticomm (w : ℕ) {k₁ k₂ : Fin w} (hne : k₁ ≠ k₂) :
    cliffordP w k₁ * cliffordP w k₂ + cliffordP w k₂ * cliffordP w k₁ = 0 := by
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · rw [add_comm]
    exact this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  ext x z
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, cliffordP, Matrix.of_apply]
  let x1 := Function.update x k₁ (!x k₁)
  let x2 := Function.update x k₂ (!x k₂)
  rw [Finset.sum_eq_single x1 (fun y _ hy => by simp [x1, hy]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single x2 (fun y _ hy => by simp [x2, hy]) (fun h => absurd (Finset.mem_univ _) h)]
  have hcomm : Function.update x1 k₂ (!x1 k₂) = Function.update x2 k₁ (!x2 k₁) := by
    ext j
    by_cases h1 : j = k₁ <;> by_cases h2 : j = k₂
    · exact absurd (h1.symm.trans h2) hne
    · subst h1; simp [x1, x2, hne]
    · subst h2; simp [x1, x2, hne.symm]
    · simp [x1, x2, h1, h2]
  by_cases hz : z = Function.update x1 k₂ (!x1 k₂)
  · have h1_eq : x1 = Function.update x k₁ (!x k₁) := rfl
    have h2_eq : x2 = Function.update x k₂ (!x k₂) := rfl
    rw [hz,
      ite_eq_left_iff.mpr (fun hc => absurd h1_eq hc),
      ite_eq_left_iff.mpr (fun hc => absurd rfl hc),
      ite_eq_left_iff.mpr (fun hc => absurd h2_eq hc),
      ite_eq_left_iff.mpr (fun hc => absurd hcomm hc)]
    have h1eq : (∏ j : Fin w, if j ≤ k₁ then (if x2 j then (-1 : ℤ) else 1) else 1) =
        (∏ j : Fin w, if j ≤ k₁ then (if x j then (-1 : ℤ) else 1) else 1) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hjk : j ≤ k₁
      · have hj2 : j ≠ k₂ := ne_of_lt (lt_of_le_of_lt hjk hlt)
        simp [hjk, x2, Function.update_of_ne hj2]
      · simp [hjk]
    have h2eq : (∏ j : Fin w, if j ≤ k₂ then (if x1 j then (-1 : ℤ) else 1) else 1) =
        -(∏ j : Fin w, if j ≤ k₂ then (if x j then (-1 : ℤ) else 1) else 1) := by
      have hsp : ∀ v : Fin w → Bool,
          (∏ j : Fin w, if j ≤ k₂ then (if v j then (-1 : ℤ) else 1) else 1) =
          (if v k₁ then (-1 : ℤ) else 1) *
          ∏ j ∈ Finset.univ.erase k₁, if j ≤ k₂ then (if v j then (-1 : ℤ) else 1) else 1 := by
        intro v
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₁)]
        simp [le_of_lt hlt]
      rw [hsp x1, hsp x]
      have hrest :
          (∏ j ∈ Finset.univ.erase k₁, if j ≤ k₂ then (if x1 j then (-1 : ℤ) else 1) else 1) =
          (∏ j ∈ Finset.univ.erase k₁, if j ≤ k₂ then (if x j then (-1 : ℤ) else 1) else 1) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjk : j ≠ k₁ := (Finset.mem_erase.mp hj).1
        simp [x1, Function.update_of_ne hjk]
      rw [hrest]
      simp only [x1, Function.update_self]
      cases x k₁ <;> simp
    rw [h1eq, h2eq]; ring
  · have hz2 : z ≠ Function.update x2 k₁ (!x2 k₁) := fun h => hz (h.trans hcomm.symm)
    simp [hz, hz2]

private abbrev SlotIdx (w : ℕ) := Fin 4 → Fin w → Bool

def slotP (w : ℕ) (slot : Fin 4) (k : Fin w) : Matrix (SlotIdx w) (SlotIdx w) ℤ :=
  Matrix.of fun x y =>
    if ∀ s : Fin 4, s ≠ slot → y s = x s then cliffordP w k (x slot) (y slot) else 0

def slotH (w : ℕ) : Matrix (SlotIdx w) (SlotIdx w) ℤ :=
  Matrix.of fun x y => ∏ s : Fin 4, sylvesterH w (x s) (y s)

def slotE (w : ℕ) (slot : Fin 4) (k : Fin w) : Matrix (SlotIdx w) (SlotIdx w) ℤ :=
  slotP w slot k * slotH w

private theorem slotP_transpose (w : ℕ) (slot : Fin 4) (k : Fin w) :
    (slotP w slot k)ᵀ = -(slotP w slot k) := by
  ext x y
  simp only [Matrix.transpose_apply, Matrix.neg_apply, slotP, Matrix.of_apply]
  have hiff : (∀ s : Fin 4, s ≠ slot → x s = y s) ↔ (∀ s : Fin 4, s ≠ slot → y s = x s) :=
    ⟨fun h s hs => (h s hs).symm, fun h s hs => (h s hs).symm⟩
  by_cases h : ∀ s : Fin 4, s ≠ slot → y s = x s
  · have h' := hiff.mpr h
    rw [ite_eq_left_iff.mpr (fun hc => absurd h' hc), ite_eq_left_iff.mpr (fun hc => absurd h hc)]
    have htr : cliffordP w k (y slot) (x slot) = -cliffordP w k (x slot) (y slot) := by
      have h1 := congrFun (congrFun (cliffordP_transpose w k) (x slot)) (y slot)
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h1
    exact htr
  · have h' : ¬(∀ s : Fin 4, s ≠ slot → x s = y s) := fun h1 => h (hiff.mp h1)
    rw [ite_eq_right_iff.mpr (fun hc => absurd hc h'), ite_eq_right_iff.mpr (fun hc => absurd hc h), neg_zero]

private theorem slotH_mul_transpose (w : ℕ) :
    slotH w * (slotH w)ᵀ = ((2 ^ (4 * w) : ℕ) : ℤ) • (1 : Matrix (SlotIdx w) (SlotIdx w) ℤ) := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    slotH, Matrix.of_apply, smul_eq_mul]
  have hprod :
      ∑ y : SlotIdx w, (∏ s : Fin 4, sylvesterH w (x s) (y s)) *
        (∏ s : Fin 4, sylvesterH w (z s) (y s)) =
      ∏ s : Fin 4, (sylvesterH w * (sylvesterH w)ᵀ) (x s) (z s) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.prod_mul_distrib]
  rw [hprod]
  simp only [sylvesterH_mul_transpose w, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hxz : x = z
  · subst hxz
    simp only [↓reduceIte, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_cast
    rw [← pow_mul, mul_comm]
  · simp only [hxz, ↓reduceIte, mul_zero]
    have hex : ∃ s : Fin 4, x s ≠ z s := by
      by_contra h; push Not at h; exact hxz (funext h)
    rcases hex with ⟨s₀, hs₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀])

private theorem slotE_entries (w : ℕ) (slot : Fin 4) (k : Fin w) (x y : SlotIdx w) :
    slotE w slot k x y = 1 ∨ slotE w slot k x y = -1 := by
  simp only [slotE, Matrix.mul_apply, slotP, Matrix.of_apply]
  let z0 : SlotIdx w := Function.update x slot (Function.update (x slot) k (!(x slot k)))
  rw [Finset.sum_eq_single z0]
  · have hother : ∀ s : Fin 4, s ≠ slot → z0 s = x s := fun s hs => Function.update_of_ne hs _ _
    have hself : z0 slot = Function.update (x slot) k (!(x slot k)) := Function.update_self _ _ _
    have hother_iff : (∀ s : Fin 4, s ≠ slot → z0 s = x s) ↔ True := iff_true_intro hother
    simp only [hother_iff, ↓reduceIte, cliffordP, Matrix.of_apply, hself]
    have hp : (∏ j : Fin w, if j ≤ k then (if x slot j then (-1 : ℤ) else 1) else 1) = 1 ∨
        (∏ j : Fin w, if j ≤ k then (if x slot j then (-1 : ℤ) else 1) else 1) = -1 := by
      have hmem : ∀ S : Finset (Fin w),
          (∏ j ∈ S, if j ≤ k then (if x slot j then (-1 : ℤ) else 1) else 1) = 1 ∨
          (∏ j ∈ S, if j ≤ k then (if x slot j then (-1 : ℤ) else 1) else 1) = -1 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => left; simp
        | cons a s ha ih =>
          rw [Finset.prod_cons]
          rcases ih with h | h <;> by_cases hle : a ≤ k <;> cases hx : x slot a <;> simp [h, hle]
      exact hmem Finset.univ
    have hh : slotH w z0 y = 1 ∨ slotH w z0 y = -1 := by
      change (∏ s : Fin 4, sylvesterH w (z0 s) (y s)) = 1 ∨ _
      have hmem : ∀ S : Finset (Fin 4),
          (∏ s ∈ S, sylvesterH w (z0 s) (y s)) = 1 ∨
          (∏ s ∈ S, sylvesterH w (z0 s) (y s)) = -1 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => left; simp
        | cons a s ha ih =>
          rw [Finset.prod_cons]
          rcases ih with h | h <;> rcases sylvesterH_entries w (z0 a) (y a) with ha' | ha' <;>
            simp [h, ha']
      exact hmem Finset.univ
    rcases hp with h1 | h1 <;> rcases hh with h2 | h2 <;> simp [h1, h2]
  · intro z _ hne
    by_cases hother : ∀ s : Fin 4, s ≠ slot → z s = x s
    · have hslot : z slot ≠ Function.update (x slot) k (!(x slot k)) := by
        intro hs
        apply hne
        ext s
        by_cases h : s = slot
        · subst h; simp [z0, hs]
        · simp [z0, hother s h, Function.update_of_ne h]
      simp [cliffordP, hslot]
    · simp [hother]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem slotP_mul_same (w : ℕ) (slot : Fin 4) (k₁ k₂ : Fin w) :
    slotP w slot k₁ * slotP w slot k₂ =
    Matrix.of fun x z =>
      if ∀ s : Fin 4, s ≠ slot → z s = x s then
        (cliffordP w k₁ * cliffordP w k₂) (x slot) (z slot)
      else 0 := by
  ext x z
  simp only [Matrix.mul_apply, slotP, Matrix.of_apply]
  by_cases hother : ∀ s : Fin 4, s ≠ slot → z s = x s
  · rw [ite_eq_left_iff.mpr (fun hc => absurd hother hc)]
    have hsum : ∑ y : SlotIdx w,
        (if ∀ s : Fin 4, s ≠ slot → y s = x s then cliffordP w k₁ (x slot) (y slot) else 0) *
        (if ∀ s : Fin 4, s ≠ slot → z s = y s then cliffordP w k₂ (y slot) (z slot) else 0) =
        ∑ u : Fin w → Bool, cliffordP w k₁ (x slot) u * cliffordP w k₂ u (z slot) := by
      refine Finset.sum_bij_ne_zero (fun y _ _ => y slot) ?_ ?_ ?_ ?_
      · intro _ _ _; exact Finset.mem_univ _
      · intro y₁ _ h1 y₂ _ h2 heq
        have hy1 : ∀ s, s ≠ slot → y₁ s = x s := by
          by_contra hc; simp [hc] at h1
        have hy2 : ∀ s, s ≠ slot → y₂ s = x s := by
          by_contra hc; simp [hc] at h2
        funext s
        by_cases hs : s = slot
        · subst hs; exact heq
        · rw [hy1 s hs, hy2 s hs]
      · intro u _ hu
        refine ⟨Function.update x slot u, Finset.mem_univ _, ?_, by simp⟩
        have h1 : ∀ s : Fin 4, s ≠ slot → Function.update x slot u s = x s :=
          fun s hs => Function.update_of_ne hs _ _
        have h2 : ∀ s : Fin 4, s ≠ slot → z s = Function.update x slot u s :=
          fun s hs => (hother s hs).trans (h1 s hs).symm
        rw [ite_eq_left_iff.mpr (fun hc => absurd h1 hc),
          ite_eq_left_iff.mpr (fun hc => absurd h2 hc), Function.update_self]
        exact hu
      · intro y _ hy
        have h1 : ∀ s : Fin 4, s ≠ slot → y s = x s := by
          by_contra hc; simp [hc] at hy
        have h2 : ∀ s : Fin 4, s ≠ slot → z s = y s :=
          fun s hs => (hother s hs).trans (h1 s hs).symm
        rw [ite_eq_left_iff.mpr (fun hc => absurd h1 hc),
          ite_eq_left_iff.mpr (fun hc => absurd h2 hc)]
    exact hsum
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hother)]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h1 : ∀ s : Fin 4, s ≠ slot → y s = x s
    · have h2 : ¬(∀ s : Fin 4, s ≠ slot → z s = y s) := fun h =>
        hother (fun s hs => (h s hs).trans (h1 s hs))
      simp [h2]
    · simp [h1]

private theorem slotP_comm_diff (w : ℕ) {s₁ s₂ : Fin 4} (hne : s₁ ≠ s₂) (k₁ k₂ : Fin w) :
    slotP w s₁ k₁ * slotP w s₂ k₂ = slotP w s₂ k₂ * slotP w s₁ k₁ := by
  ext x z
  simp only [Matrix.mul_apply, slotP, Matrix.of_apply]
  let y12 : SlotIdx w := Function.update x s₁ (z s₁)
  let y21 : SlotIdx w := Function.update x s₂ (z s₂)
  rw [Finset.sum_eq_single y12, Finset.sum_eq_single y21]
  · by_cases hrest : ∀ s : Fin 4, s ≠ s₁ → s ≠ s₂ → z s = x s
    · have h1a : ∀ s : Fin 4, s ≠ s₁ → y12 s = x s := fun s hs => Function.update_of_ne hs _ _
      have h1b : ∀ s : Fin 4, s ≠ s₂ → z s = y12 s := fun s hs => by
        by_cases h1 : s = s₁
        · subst h1; simp [y12]
        · dsimp only [y12]; rw [Function.update_of_ne h1]; exact hrest s h1 hs
      have h2a : ∀ s : Fin 4, s ≠ s₂ → y21 s = x s := fun s hs => Function.update_of_ne hs _ _
      have h2b : ∀ s : Fin 4, s ≠ s₁ → z s = y21 s := fun s hs => by
        by_cases h2 : s = s₂
        · subst h2; simp [y21]
        · dsimp only [y21]; rw [Function.update_of_ne h2]; exact hrest s hs h2
      rw [ite_eq_left_iff.mpr (fun hc => absurd h1a hc),
        ite_eq_left_iff.mpr (fun hc => absurd h1b hc),
        ite_eq_left_iff.mpr (fun hc => absurd h2a hc),
        ite_eq_left_iff.mpr (fun hc => absurd h2b hc)]
      have e1 : y12 s₁ = z s₁ := Function.update_self _ _ _
      have e2 : y12 s₂ = x s₂ := Function.update_of_ne hne.symm _ _
      have e3 : y21 s₂ = z s₂ := Function.update_self _ _ _
      have e4 : y21 s₁ = x s₁ := Function.update_of_ne hne _ _
      rw [e1, e2, e3, e4, mul_comm]
    · push Not at hrest
      rcases hrest with ⟨s₀, hs1, hs2, hne0⟩
      have hb1 : ¬(∀ s : Fin 4, s ≠ s₂ → z s = y12 s) := by
        intro h; exact hne0 ((h s₀ hs2).trans (Function.update_of_ne hs1 _ _))
      have hb2 : ¬(∀ s : Fin 4, s ≠ s₁ → z s = y21 s) := by
        intro h; exact hne0 ((h s₀ hs1).trans (Function.update_of_ne hs2 _ _))
      simp [hb1, hb2]
  · intro y _ hy
    by_cases h1 : ∀ s : Fin 4, s ≠ s₂ → y s = x s
    · by_cases h2 : ∀ s : Fin 4, s ≠ s₁ → z s = y s
      · exfalso; apply hy; ext s
        by_cases hs : s = s₂
        · rw [hs]; simp [y21, (h2 s₂ hne.symm).symm]
        · simp [y21, Function.update_of_ne hs, h1 s hs]
      · simp [h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    by_cases h1 : ∀ s : Fin 4, s ≠ s₁ → y s = x s
    · by_cases h2 : ∀ s : Fin 4, s ≠ s₂ → z s = y s
      · exfalso; apply hy; ext s
        by_cases hs : s = s₁
        · rw [hs]; simp [y12, (h2 s₁ hne).symm]
        · simp [y12, Function.update_of_ne hs, h1 s hs]
      · simp [h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem slotE_mul_transpose_eq (w : ℕ) (s₁ s₂ : Fin 4) (k₁ k₂ : Fin w) :
    slotE w s₁ k₁ * (slotE w s₂ k₂)ᵀ =
      ((2 ^ (4 * w) : ℕ) : ℤ) • (slotP w s₁ k₁ * (slotP w s₂ k₂)ᵀ) := by
  unfold slotE
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (slotH w),
    slotH_mul_transpose w, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

private theorem slotE_mul_transpose_self (w : ℕ) (s : Fin 4) (k : Fin w) :
    slotE w s k * (slotE w s k)ᵀ = ((2 ^ (4 * w) : ℕ) : ℤ) • (1 : Matrix (SlotIdx w) (SlotIdx w) ℤ) := by
  rw [slotE_mul_transpose_eq, slotP_transpose, Matrix.mul_neg, slotP_mul_same]
  have h1 : cliffordP w k * cliffordP w k = -(1 : Matrix (Fin w → Bool) (Fin w → Bool) ℤ) := by
    have h := cliffordP_mul_transpose_self w k
    rw [cliffordP_transpose, Matrix.mul_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have hP : -(Matrix.of fun x z : SlotIdx w =>
      if ∀ t : Fin 4, t ≠ s → z t = x t then
        (cliffordP w k * cliffordP w k) (x s) (z s)
      else 0) = (1 : Matrix (SlotIdx w) (SlotIdx w) ℤ) := by
    ext x z
    simp only [Matrix.neg_apply, Matrix.of_apply, Matrix.one_apply, h1]
    by_cases hxz : x = z
    · subst hxz; simp
    · by_cases ho : ∀ t : Fin 4, t ≠ s → z t = x t
      · have hne : x s ≠ z s := fun hs => hxz (funext fun t => by
          by_cases ht : t = s
          · subst ht; exact hs
          · exact (ho t ht).symm)
        simp [hne, hxz]
      · simp [ho, hxz]
  rw [hP]

private theorem slotE_anti_amicable_same (w : ℕ) (s : Fin 4) {k₁ k₂ : Fin w} (hne : k₁ ≠ k₂) :
    slotE w s k₁ * (slotE w s k₂)ᵀ + slotE w s k₂ * (slotE w s k₁)ᵀ = 0 := by
  rw [slotE_mul_transpose_eq, slotE_mul_transpose_eq, ← smul_add,
    slotP_transpose, slotP_transpose, Matrix.mul_neg, Matrix.mul_neg, ← neg_add,
    slotP_mul_same, slotP_mul_same]
  have hz : (Matrix.of fun x z : SlotIdx w =>
      if ∀ t : Fin 4, t ≠ s → z t = x t then
        (cliffordP w k₁ * cliffordP w k₂) (x s) (z s)
      else 0) +
      (Matrix.of fun x z : SlotIdx w =>
      if ∀ t : Fin 4, t ≠ s → z t = x t then
        (cliffordP w k₂ * cliffordP w k₁) (x s) (z s)
      else 0) = 0 := by
    ext x z
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply]
    by_cases ho : ∀ t : Fin 4, t ≠ s → z t = x t
    · rw [ite_eq_left_iff.mpr (fun hc => absurd ho hc),
        ite_eq_left_iff.mpr (fun hc => absurd ho hc)]
      have h := congrFun (congrFun (cliffordP_anticomm w hne) (x s)) (z s)
      simpa only [Matrix.add_apply, Matrix.zero_apply] using h
    · simp [ho]
  rw [hz, neg_zero, smul_zero]

private theorem slotE_amicable_diff (w : ℕ) {s₁ s₂ : Fin 4} (hne : s₁ ≠ s₂) (k₁ k₂ : Fin w) :
    slotE w s₁ k₁ * (slotE w s₂ k₂)ᵀ = slotE w s₂ k₂ * (slotE w s₁ k₁)ᵀ := by
  rw [slotE_mul_transpose_eq, slotE_mul_transpose_eq, slotP_transpose, slotP_transpose,
    Matrix.mul_neg, Matrix.mul_neg, slotP_comm_diff w hne]


def circM {N : ℕ} (v : ZMod N → ℤ) : Matrix (ZMod N) (ZMod N) ℤ :=
  Matrix.of fun i j => v (j - i)

private theorem circM_mul_transpose {N : ℕ} [NeZero N] (u v : ZMod N → ℤ) (i j : ZMod N) :
    (circM u * (circM v)ᵀ) i j = ∑ t : ZMod N, u t * v (t + (i - j)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, circM, Matrix.of_apply]
  refine Finset.sum_bij (fun k _ => k - i) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => sub_left_inj.mp h)
    (fun t _ => ⟨t + i, Finset.mem_univ _, by ring⟩)
    (fun k _ => by congr 1; ring_nf)

private theorem circM_amicable_of_parity {N : ℕ} [NeZero N] (u v : ZMod N → ℤ) (su sv : ℤ)
    (hu : ∀ t : ZMod N, u (-1 - t) = su * u t)
    (hv : ∀ t : ZMod N, v (-1 - t) = sv * v t) :
    circM u * (circM v)ᵀ = (su * sv) • (circM v * (circM u)ᵀ) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, circM_mul_transpose, circM_mul_transpose, Finset.mul_sum]
  refine Finset.sum_bij (fun t _ => -1 - t - (i - j)) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => by linear_combination -h)
    (fun t _ => ⟨-1 - t - (i - j), Finset.mem_univ _, by ring⟩)
    (fun t _ => ?_)
  have h1 : (-1 - t - (i - j)) + (i - j) = -1 - t := by ring
  have h2 : -1 - (t + (i - j)) = -1 - t - (i - j) := by ring
  have hu2 : u t = su * (su * u t) := by
    have h := hu (-1 - t)
    rw [show -1 - (-1 - t) = t by ring, hu t] at h
    exact h
  have hv2 : v (t + (i - j)) = sv * (sv * v (t + (i - j))) := by
    have h := hv (-1 - (t + (i - j)))
    rw [show -1 - (-1 - (t + (i - j))) = t + (i - j) by ring, hv (t + (i - j))] at h
    exact h
  rw [h1, ← h2, hv (t + (i - j)), hu t]
  linear_combination (sv * sv * v (t + (i - j))) * hu2 + u t * hv2

private theorem circM_palindromic_golay_sum {q : ℕ} [NeZero (2 * q)]
    {pos g : ℕ} (hfit : pos + g ≤ q) (a b : ℤ → ℤ) (hg : IsGolayPair g a b) :
    let u : ZMod (2 * q) → ℤ := fun t =>
      if pos ≤ t.val ∧ t.val < pos + g then a ((t.val - pos : ℕ) : ℤ)
      else if pos ≤ (2 * q - 1 - t.val) ∧ (2 * q - 1 - t.val) < pos + g then
        a (((2 * q - 1 - t.val) - pos : ℕ) : ℤ)
      else 0
    let v : ZMod (2 * q) → ℤ := fun t =>
      if pos ≤ t.val ∧ t.val < pos + g then a ((t.val - pos : ℕ) : ℤ)
      else if pos ≤ (2 * q - 1 - t.val) ∧ (2 * q - 1 - t.val) < pos + g then
        -a (((2 * q - 1 - t.val) - pos : ℕ) : ℤ)
      else 0
    let w : ZMod (2 * q) → ℤ := fun t =>
      if pos ≤ t.val ∧ t.val < pos + g then b ((t.val - pos : ℕ) : ℤ)
      else if pos ≤ (2 * q - 1 - t.val) ∧ (2 * q - 1 - t.val) < pos + g then
        b (((2 * q - 1 - t.val) - pos : ℕ) : ℤ)
      else 0
    let z : ZMod (2 * q) → ℤ := fun t =>
      if pos ≤ t.val ∧ t.val < pos + g then b ((t.val - pos : ℕ) : ℤ)
      else if pos ≤ (2 * q - 1 - t.val) ∧ (2 * q - 1 - t.val) < pos + g then
        -b (((2 * q - 1 - t.val) - pos : ℕ) : ℤ)
      else 0
    circM u * (circM u)ᵀ + circM v * (circM v)ᵀ + circM w * (circM w)ᵀ + circM z * (circM z)ᵀ =
      ((8 * g : ℕ) : ℤ) • (1 : Matrix (ZMod (2 * q)) (ZMod (2 * q)) ℤ) := by
  intro u v w z
  let f1 : ZMod (2 * q) → ℤ := fun t =>
    if pos ≤ t.val ∧ t.val < pos + g then a ((t.val - pos : ℕ) : ℤ) else 0
  let f2 : ZMod (2 * q) → ℤ := fun t =>
    if pos ≤ (2 * q - 1 - t.val) ∧ (2 * q - 1 - t.val) < pos + g then
      a (((2 * q - 1 - t.val) - pos : ℕ) : ℤ)
    else 0
  let g1 : ZMod (2 * q) → ℤ := fun t =>
    if pos ≤ t.val ∧ t.val < pos + g then b ((t.val - pos : ℕ) : ℤ) else 0
  let g2 : ZMod (2 * q) → ℤ := fun t =>
    if pos ≤ (2 * q - 1 - t.val) ∧ (2 * q - 1 - t.val) < pos + g then
      b (((2 * q - 1 - t.val) - pos : ℕ) : ℤ)
    else 0
  have hdisj : ∀ t : ZMod (2 * q),
      ¬((pos ≤ t.val ∧ t.val < pos + g) ∧
        (pos ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < pos + g)) := by
    intro t ⟨h1, h2⟩; omega
  have hpar : ∀ t s : ZMod (2 * q),
      u t * u s + v t * v s = 2 * (f1 t * f1 s + f2 t * f2 s) ∧
      w t * w s + z t * z s = 2 * (g1 t * g1 s + g2 t * g2 s) := by
    intro t s
    have hu_eq : ∀ r, u r = f1 r + f2 r := fun r => by
      by_cases h1 : pos ≤ r.val ∧ r.val < pos + g
      · have h2 : ¬(pos ≤ 2 * q - 1 - r.val ∧ 2 * q - 1 - r.val < pos + g) := fun hc => hdisj r ⟨h1, hc⟩
        simp [u, f1, f2, h1, h2]
      · simp [u, f1, f2, h1]
    have hv_eq : ∀ r, v r = f1 r - f2 r := fun r => by
      by_cases h1 : pos ≤ r.val ∧ r.val < pos + g
      · have h2 : ¬(pos ≤ 2 * q - 1 - r.val ∧ 2 * q - 1 - r.val < pos + g) := fun hc => hdisj r ⟨h1, hc⟩
        simp [v, f1, f2, h1, h2]
      · by_cases h2 : pos ≤ 2 * q - 1 - r.val ∧ 2 * q - 1 - r.val < pos + g <;>
          simp [v, f1, f2, h1, h2]
    have hw_eq : ∀ r, w r = g1 r + g2 r := fun r => by
      by_cases h1 : pos ≤ r.val ∧ r.val < pos + g
      · have h2 : ¬(pos ≤ 2 * q - 1 - r.val ∧ 2 * q - 1 - r.val < pos + g) := fun hc => hdisj r ⟨h1, hc⟩
        simp [w, g1, g2, h1, h2]
      · simp [w, g1, g2, h1]
    have hz_eq : ∀ r, z r = g1 r - g2 r := fun r => by
      by_cases h1 : pos ≤ r.val ∧ r.val < pos + g
      · have h2 : ¬(pos ≤ 2 * q - 1 - r.val ∧ 2 * q - 1 - r.val < pos + g) := fun hc => hdisj r ⟨h1, hc⟩
        simp [z, g1, g2, h1, h2]
      · by_cases h2 : pos ≤ 2 * q - 1 - r.val ∧ 2 * q - 1 - r.val < pos + g <;>
          simp [z, g1, g2, h1, h2]
    rw [hu_eq t, hu_eq s, hv_eq t, hv_eq s, hw_eq t, hw_eq s, hz_eq t, hz_eq s]
    exact ⟨by ring, by ring⟩
  have h1sum : ∀ d : ZMod (2 * q),
      ∑ t : ZMod (2 * q), (f1 t * f1 (t + d) + g1 t * g1 (t + d)) =
      if d = 0 then (2 * g : ℤ) else 0 := by
    intro d
    let s1 : ℤ := (d.val : ℤ)
    let s2 : ℤ := (d.val : ℤ) - (2 * q : ℤ)
    have hval_lt : ∀ t : ZMod (2 * q), t.val < 2 * q := fun t => ZMod.val_lt t
    have hsum_eq : ∑ t : ZMod (2 * q), (f1 t * f1 (t + d) + g1 t * g1 (t + d)) =
        (aCorr g a a s1 + aCorr g b b s1) + (aCorr g a a s2 + aCorr g b b s2) := by
      have hterm_eq : ∀ i ∈ Finset.Ico (0 : ℤ) g,
          let t : ZMod (2 * q) := ((pos + i.toNat : ℕ) : ZMod (2 * q))
          f1 t * f1 (t + d) + g1 t * g1 (t + d) =
          (a i * a (i + s1) + b i * b (i + s1)) + (a i * a (i + s2) + b i * b (i + s2)) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        dsimp only
        have ht_lt : pos + i.toNat < 2 * q := by omega
        have ht_val : (((pos + i.toNat : ℕ) : ZMod (2 * q))).val = pos + i.toNat :=
          ZMod.val_natCast_of_lt ht_lt
        have htd_val : (((pos + i.toNat : ℕ) : ZMod (2 * q)) + d).val =
            (pos + i.toNat + d.val) % (2 * q) := by
          rw [ZMod.val_add, ht_val]
        have hf1t : f1 ((pos + i.toNat : ℕ) : ZMod (2 * q)) = a i := by
          simp only [f1, ht_val]
          have hcond : pos ≤ pos + i.toNat ∧ pos + i.toNat < pos + g := by omega
          simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          congr 1; omega
        have hg1t : g1 ((pos + i.toNat : ℕ) : ZMod (2 * q)) = b i := by
          simp only [g1, ht_val]
          have hcond : pos ≤ pos + i.toNat ∧ pos + i.toNat < pos + g := by omega
          simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
          congr 1; omega
        rw [hf1t, hg1t]
        have hd_lt : d.val < 2 * q := ZMod.val_lt d
        by_cases hwrap : pos + i.toNat + d.val < 2 * q
        · have hmod : (pos + i.toNat + d.val) % (2 * q) = pos + i.toNat + d.val :=
            Nat.mod_eq_of_lt hwrap
          have hs2_out : ¬(0 ≤ i + s2 ∧ i + s2 < g) := by omega
          have h2a := (hg.2.1 (i + s2) hs2_out).1
          have h2b := (hg.2.1 (i + s2) hs2_out).2
          by_cases hin : pos + i.toNat + d.val < pos + g
          · have hcond : pos ≤ pos + i.toNat + d.val ∧ pos + i.toNat + d.val < pos + g := by omega
            simp only [f1, g1, htd_val, hmod, hcond, and_self, ↓reduceIte, h2a, h2b, mul_zero, add_zero]
            have heq : (((pos + i.toNat + d.val - pos : ℕ) : ℤ)) = i + s1 := by omega
            rw [heq]
          · have hcond : ¬(pos ≤ pos + i.toNat + d.val ∧ pos + i.toNat + d.val < pos + g) := by omega
            have hs1_out : ¬(0 ≤ i + s1 ∧ i + s1 < g) := by omega
            have h1a := (hg.2.1 (i + s1) hs1_out).1
            have h1b := (hg.2.1 (i + s1) hs1_out).2
            simp only [f1, g1, htd_val, hmod, hcond, ↓reduceIte, h1a, h1b, h2a, h2b, mul_zero, add_zero]
        · have hmod : (pos + i.toNat + d.val) % (2 * q) = pos + i.toNat + d.val - 2 * q := by
            have hlt2 : pos + i.toNat + d.val - 2 * q < 2 * q := by omega
            have := Nat.mod_eq_sub_mod (by omega : 2 * q ≤ pos + i.toNat + d.val)
            rw [this, Nat.mod_eq_of_lt hlt2]
          have hs1_out : ¬(0 ≤ i + s1 ∧ i + s1 < g) := by omega
          have h1a := (hg.2.1 (i + s1) hs1_out).1
          have h1b := (hg.2.1 (i + s1) hs1_out).2
          by_cases hin : pos ≤ pos + i.toNat + d.val - 2 * q ∧ pos + i.toNat + d.val - 2 * q < pos + g
          · simp only [f1, g1, htd_val, hmod, hin, and_self, ↓reduceIte, h1a, h1b, mul_zero, zero_add]
            have heq : (((pos + i.toNat + d.val - 2 * q - pos : ℕ) : ℤ)) = i + s2 := by omega
            rw [heq]
          · have hs2_out : ¬(0 ≤ i + s2 ∧ i + s2 < g) := by omega
            have h2a := (hg.2.1 (i + s2) hs2_out).1
            have h2b := (hg.2.1 (i + s2) hs2_out).2
            simp only [f1, g1, htd_val, hmod, hin, ↓reduceIte, h1a, h1b, h2a, h2b, mul_zero, add_zero]
      have hbij : ∑ t : ZMod (2 * q), (f1 t * f1 (t + d) + g1 t * g1 (t + d)) =
          ∑ i ∈ Finset.Ico (0 : ℤ) g,
            (f1 ((pos + i.toNat : ℕ) : ZMod (2 * q)) * f1 (((pos + i.toNat : ℕ) : ZMod (2 * q)) + d) +
             g1 ((pos + i.toNat : ℕ) : ZMod (2 * q)) * g1 (((pos + i.toNat : ℕ) : ZMod (2 * q)) + d)) := by
        symm
        refine Finset.sum_bij_ne_zero (fun i _ _ => ((pos + i.toNat : ℕ) : ZMod (2 * q))) ?_ ?_ ?_ ?_
        · intro _ _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ _ i₂ hi₂ _ h
          rw [Finset.mem_Ico] at hi₁ hi₂
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
          omega
        · intro t _ ht
          have hcond : pos ≤ t.val ∧ t.val < pos + g := by
            by_contra hc; simp [f1, g1, hc] at ht
          refine ⟨((t.val - pos : ℕ) : ℤ), ?_, ?_, ?_⟩
          · rw [Finset.mem_Ico]; omega
          · have heq : ((pos + (((t.val - pos : ℕ) : ℤ)).toNat : ℕ) : ZMod (2 * q)) = t := by
              have : pos + (((t.val - pos : ℕ) : ℤ)).toNat = t.val := by omega
              rw [this, ZMod.natCast_zmod_val]
            rwa [heq]
          · have : pos + (((t.val - pos : ℕ) : ℤ)).toNat = t.val := by omega
            rw [this, ZMod.natCast_zmod_val]
        · intro _ _ _; rfl
      rw [hbij, Finset.sum_congr rfl hterm_eq]
      simp only [Finset.sum_add_distrib]; rfl
    rw [hsum_eq, hg.2.2 s1, hg.2.2 s2]
    have hq_pos : 0 < 2 * q := NeZero.pos (2 * q)
    have hd_lt : d.val < 2 * q := ZMod.val_lt d
    have hs2_ne : s2 ≠ 0 := by omega
    have hs1_iff : s1 = 0 ↔ d = 0 := by
      constructor
      · intro h; have : d.val = 0 := by omega
        exact (ZMod.val_eq_zero d).mp this
      · intro h; subst h; simp [s1]
    by_cases hd0 : d = 0
    · simp [hs2_ne, hs1_iff.mpr hd0, hd0]
    · simp [hs2_ne, show s1 ≠ 0 from fun h => hd0 (hs1_iff.mp h), hd0]
  have hneg1 : ∀ t : ZMod (2 * q), (-1 - t).val = 2 * q - 1 - t.val := by
    intro t
    have hlt := ZMod.val_lt t
    have hpos : 0 < 2 * q := NeZero.pos (2 * q)
    have heq : (-1 - t : ZMod (2 * q)) = ((2 * q - 1 - t.val : ℕ) : ZMod (2 * q)) := by
      apply ZMod.val_injective
      have h1 : (2 * q - 1 - t.val) + t.val + 1 = 2 * q := by omega
      have h2 : (((2 * q - 1 - t.val : ℕ) : ZMod (2 * q)) + t + 1) = 0 := by
        have hcast : ((2 * q - 1 - t.val : ℕ) : ZMod (2 * q)) + (t.val : ZMod (2 * q)) + 1 =
            ((2 * q : ℕ) : ZMod (2 * q)) := by
          norm_cast; exact congrArg Nat.cast h1
        rw [ZMod.natCast_zmod_val, ZMod.natCast_self] at hcast
        exact hcast
      have : -1 - t = ((2 * q - 1 - t.val : ℕ) : ZMod (2 * q)) := by
        linear_combination -h2
      rw [this]
    rw [heq, ZMod.val_natCast_of_lt (by omega)]
  have h2sum : ∀ d : ZMod (2 * q),
      ∑ t : ZMod (2 * q), (f2 t * f2 (t + d) + g2 t * g2 (t + d)) =
      if d = 0 then (2 * g : ℤ) else 0 := by
    intro d
    have hconv : ∑ t : ZMod (2 * q), (f2 t * f2 (t + d) + g2 t * g2 (t + d)) =
        ∑ t : ZMod (2 * q), (f1 t * f1 (t + (-d)) + g1 t * g1 (t + (-d))) := by
      refine Finset.sum_bij (fun t _ => -1 - t) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => by linear_combination -h)
        (fun t _ => ⟨-1 - t, Finset.mem_univ _, by ring⟩)
        (fun t _ => ?_)
      have hf : ∀ r : ZMod (2 * q), f2 r = f1 (-1 - r) := fun r => by
        simp [f1, f2, hneg1 r]
      have hg' : ∀ r : ZMod (2 * q), g2 r = g1 (-1 - r) := fun r => by
        simp [g1, g2, hneg1 r]
      rw [hf t, hf (t + d), hg' t, hg' (t + d)]
      have heq : -1 - (t + d) = -1 - t + -d := by ring
      rw [heq]
    rw [hconv, h1sum (-d)]
    by_cases hd0 : d = 0 <;> simp [hd0]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    circM_mul_transpose]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hpoint : ∀ t : ZMod (2 * q),
      u t * u (t + (i - j)) + v t * v (t + (i - j)) +
        w t * w (t + (i - j)) + z t * z (t + (i - j)) =
      2 * (f1 t * f1 (t + (i - j)) + g1 t * g1 (t + (i - j))) +
      2 * (f2 t * f2 (t + (i - j)) + g2 t * g2 (t + (i - j))) := by
    intro t
    have hp := hpar t (t + (i - j))
    linarith
  rw [Finset.sum_congr rfl (fun t _ => hpoint t), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h1sum (i - j), h2sum (i - j)]
  by_cases hij : i = j
  · subst hij; simp; ring
  · have hne : i - j ≠ 0 := sub_ne_zero.mpr hij
    simp [hij, hne]


public theorem existsHadamard_of_golay_list (gs : List ℕ) (hne : gs ≠ [])
    (hgolay : ∀ g ∈ gs, IsGolayLen g) :
    ExistsHadamard (2 ^ (4 * gs.length + 3) * gs.sum) := by
  let w : ℕ := gs.length
  let q : ℕ := gs.sum
  have hw_pos : 0 < w := List.length_pos_iff.mpr hne
  have hq_pos : 0 < q := by
    rcases List.exists_mem_of_ne_nil gs hne with ⟨g₀, hg₀⟩
    have hg0_pos : 0 < g₀ := (hgolay g₀ hg₀).1
    have hle : g₀ ≤ gs.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) g₀ hg₀
    omega
  have : NeZero (2 * q) := ⟨by omega⟩
  let gAt : Fin w → ℕ := fun k => gs[k.1]'k.2
  let posAt : Fin w → ℕ := fun k => (gs.take k.1).sum
  have hg_golay : ∀ k : Fin w, IsGolayLen (gAt k) := fun k => hgolay _ (List.getElem_mem k.2)
  have hfit : ∀ k : Fin w, posAt k + gAt k ≤ q := by
    intro k
    have h1 : (gs.take (k.1 + 1)).sum = posAt k + gAt k := by
      simp only [posAt, gAt]
      rw [List.take_succ_eq_append_getElem k.2, List.sum_append, List.sum_singleton]
    have h2 : (gs.take (k.1 + 1)).sum ≤ gs.sum := by
      have happ := List.take_append_drop (k.1 + 1) gs
      have hs := congrArg List.sum happ
      rw [List.sum_append] at hs
      omega
    omega
  have hpart : ∀ x : ℕ, x < q → ∃! k : Fin w, posAt k ≤ x ∧ x < posAt k + gAt k := by
    intro x hx
    have hex : ∃ k : Fin w, posAt k ≤ x ∧ x < posAt k + gAt k := by
      by_contra hno
      push Not at hno
      have hall : ∀ m : ℕ, m ≤ w → (gs.take m).sum ≤ x := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have hmlt : m < w := by omega
          have hstep : (gs.take (m + 1)).sum = (gs.take m).sum + gs[m]'hmlt := by
            rw [List.take_succ_eq_append_getElem hmlt, List.sum_append, List.sum_singleton]
          rw [hstep]
          exact hno ⟨m, hmlt⟩ (ih (by omega))
      have hqle : q ≤ x := by
        have := hall w (le_refl w)
        simpa [q, w] using this
      omega
    rcases hex with ⟨k, hk⟩
    refine ⟨k, hk, fun k' hk' => ?_⟩
    by_contra hne'
    have hord : k'.1 < k.1 ∨ k.1 < k'.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne')
    have hmono : ∀ {a b : ℕ} (ha : a < w) (hb : b < w), a < b →
        (gs.take a).sum + gs[a]'ha ≤ (gs.take b).sum := by
      intro a b ha hb hab
      have h1 : (gs.take (a + 1)).sum = (gs.take a).sum + gs[a]'ha := by
        rw [List.take_succ_eq_append_getElem ha, List.sum_append, List.sum_singleton]
      rw [← h1]
      have htake : gs.take (a + 1) = (gs.take b).take (a + 1) := by
        rw [List.take_take, Nat.min_eq_left hab]
      rw [htake]
      have happ := List.take_append_drop (a + 1) (gs.take b)
      have hs := congrArg List.sum happ
      rw [List.sum_append] at hs
      omega
    dsimp only [posAt, gAt] at hk hk'
    rcases hord with hlt | hgt
    · have := hmono k'.2 k.2 hlt; omega
    · have := hmono k.2 k'.2 hgt; omega
  choose aSeq bSeq hPair using fun k : Fin w => (hg_golay k).2
  let uVec : Fin w → ZMod (2 * q) → ℤ := fun k t =>
    if posAt k ≤ t.val ∧ t.val < posAt k + gAt k then aSeq k ((t.val - posAt k : ℕ) : ℤ)
    else if posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k then
      aSeq k (((2 * q - 1 - t.val) - posAt k : ℕ) : ℤ)
    else 0
  let vVec : Fin w → ZMod (2 * q) → ℤ := fun k t =>
    if posAt k ≤ t.val ∧ t.val < posAt k + gAt k then aSeq k ((t.val - posAt k : ℕ) : ℤ)
    else if posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k then
      -aSeq k (((2 * q - 1 - t.val) - posAt k : ℕ) : ℤ)
    else 0
  let wVec : Fin w → ZMod (2 * q) → ℤ := fun k t =>
    if posAt k ≤ t.val ∧ t.val < posAt k + gAt k then bSeq k ((t.val - posAt k : ℕ) : ℤ)
    else if posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k then
      bSeq k (((2 * q - 1 - t.val) - posAt k : ℕ) : ℤ)
    else 0
  let zVec : Fin w → ZMod (2 * q) → ℤ := fun k t =>
    if posAt k ≤ t.val ∧ t.val < posAt k + gAt k then bSeq k ((t.val - posAt k : ℕ) : ℤ)
    else if posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k then
      -bSeq k (((2 * q - 1 - t.val) - posAt k : ℕ) : ℤ)
    else 0
  have hneg1 : ∀ t : ZMod (2 * q), (-1 - t).val = 2 * q - 1 - t.val := by
    intro t
    have hlt := ZMod.val_lt t
    have heq : (-1 - t : ZMod (2 * q)) = ((2 * q - 1 - t.val : ℕ) : ZMod (2 * q)) := by
      have h1 : (2 * q - 1 - t.val) + t.val + 1 = 2 * q := by omega
      have h2 : (((2 * q - 1 - t.val : ℕ) : ZMod (2 * q)) + t + 1) = 0 := by
        have hcast : ((2 * q - 1 - t.val : ℕ) : ZMod (2 * q)) + (t.val : ZMod (2 * q)) + 1 =
            ((2 * q : ℕ) : ZMod (2 * q)) := by norm_cast; exact congrArg Nat.cast h1
        rw [ZMod.natCast_zmod_val, ZMod.natCast_self] at hcast
        exact hcast
      linear_combination -h2
    rw [heq, ZMod.val_natCast_of_lt (by omega)]
  have hpar_u : ∀ k t, uVec k (-1 - t) = 1 * uVec k t := by
    intro k t
    have hlt := ZMod.val_lt t
    have hfk := hfit k
    simp only [uVec, hneg1 t, one_mul]
    have hinv : 2 * q - 1 - (2 * q - 1 - t.val) = t.val := by omega
    rw [hinv]
    by_cases h1 : posAt k ≤ t.val ∧ t.val < posAt k + gAt k
    · have h2 : ¬(posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k) := by omega
      simp [h1, h2]
    · by_cases h2 : posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k
      · simp [h1, h2]
      · simp [h1, h2]
  have hpar_w : ∀ k t, wVec k (-1 - t) = 1 * wVec k t := by
    intro k t
    have hlt := ZMod.val_lt t
    have hfk := hfit k
    simp only [wVec, hneg1 t, one_mul]
    have hinv : 2 * q - 1 - (2 * q - 1 - t.val) = t.val := by omega
    rw [hinv]
    by_cases h1 : posAt k ≤ t.val ∧ t.val < posAt k + gAt k
    · have h2 : ¬(posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k) := by omega
      simp [h1, h2]
    · by_cases h2 : posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k
      · simp [h1, h2]
      · simp [h1, h2]
  have hpar_v : ∀ k t, vVec k (-1 - t) = (-1) * vVec k t := by
    intro k t
    have hlt := ZMod.val_lt t
    have hfk := hfit k
    simp only [vVec, hneg1 t]
    have hinv : 2 * q - 1 - (2 * q - 1 - t.val) = t.val := by omega
    rw [hinv]
    by_cases h1 : posAt k ≤ t.val ∧ t.val < posAt k + gAt k
    · have h2 : ¬(posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k) := by omega
      simp [h1, h2]
    · by_cases h2 : posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k
      · simp [h1, h2]
      · simp [h1, h2]
  have hpar_z : ∀ k t, zVec k (-1 - t) = (-1) * zVec k t := by
    intro k t
    have hlt := ZMod.val_lt t
    have hfk := hfit k
    simp only [zVec, hneg1 t]
    have hinv : 2 * q - 1 - (2 * q - 1 - t.val) = t.val := by omega
    rw [hinv]
    by_cases h1 : posAt k ≤ t.val ∧ t.val < posAt k + gAt k
    · have h2 : ¬(posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k) := by omega
      simp [h1, h2]
    · by_cases h2 : posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k
      · simp [h1, h2]
      · simp [h1, h2]
  let Blk := SlotIdx w × ZMod (2 * q)
  let MA : Matrix Blk Blk ℤ := ∑ k : Fin w, slotE w 0 k ⊗ₖ circM (uVec k)
  let MB : Matrix Blk Blk ℤ := ∑ k : Fin w, slotE w 1 k ⊗ₖ circM (wVec k)
  let MC : Matrix Blk Blk ℤ := ∑ k : Fin w, slotE w 2 k ⊗ₖ circM (vVec k)
  let MD : Matrix Blk Blk ℤ := ∑ k : Fin w, slotE w 3 k ⊗ₖ circM (zVec k)
  have hblk_entries : ∀ (s : Fin 4) (vec : Fin w → ZMod (2 * q) → ℤ),
      (∀ t : ZMod (2 * q), ∃! k : Fin w, vec k t ≠ 0) →
      (∀ k t, vec k t = 0 ∨ vec k t = 1 ∨ vec k t = -1) →
      ∀ p r : Blk, (∑ k : Fin w, slotE w s k ⊗ₖ circM (vec k)) p r = 1 ∨
        (∑ k : Fin w, slotE w s k ⊗ₖ circM (vec k)) p r = -1 := by
    intro s vec huniq hval p r
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, circM, Matrix.of_apply]
    rcases huniq (r.2 - p.2) with ⟨k₀, hk₀, hother⟩
    rw [Finset.sum_eq_single k₀]
    · rcases slotE_entries w s k₀ p.1 r.1 with he | he <;>
        rcases hval k₀ (r.2 - p.2) with hv | hv | hv
      · exact absurd hv hk₀
      · left; simp [he, hv]
      · right; simp [he, hv]
      · exact absurd hv hk₀
      · right; simp [he, hv]
      · left; simp [he, hv]
    · intro k _ hne
      have : vec k (r.2 - p.2) = 0 := by
        by_contra hc; exact hne (hother k hc)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hvec_props : ∀ (t : ZMod (2 * q)),
      (∃! k : Fin w, uVec k t ≠ 0) ∧ (∃! k : Fin w, wVec k t ≠ 0) ∧
      (∃! k : Fin w, vVec k t ≠ 0) ∧ (∃! k : Fin w, zVec k t ≠ 0) := by
    intro t
    have hlt := ZMod.val_lt t
    have hloc : ∃! k : Fin w,
        (posAt k ≤ t.val ∧ t.val < posAt k + gAt k) ∨
        (posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k) := by
      by_cases hhalf : t.val < q
      · rcases hpart t.val hhalf with ⟨k₀, hk₀, hu⟩
        refine ⟨k₀, Or.inl hk₀, fun k hk => ?_⟩
        rcases hk with h1 | h2
        · exact hu k h1
        · have := hfit k; omega
      · have h2lt : 2 * q - 1 - t.val < q := by omega
        rcases hpart (2 * q - 1 - t.val) h2lt with ⟨k₀, hk₀, hu⟩
        refine ⟨k₀, Or.inr hk₀, fun k hk => ?_⟩
        rcases hk with h1 | h2
        · have := hfit k; omega
        · exact hu k h2
    have hnz : ∀ (k : Fin w),
        ((posAt k ≤ t.val ∧ t.val < posAt k + gAt k) ∨
         (posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k)) →
        uVec k t ≠ 0 ∧ wVec k t ≠ 0 ∧ vVec k t ≠ 0 ∧ zVec k t ≠ 0 := by
      intro k hk
      have hfk := hfit k
      rcases hk with h1 | h2
      · have h2' : ¬(posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k) := by omega
        have hp := (hPair k).1 ((t.val - posAt k : ℕ) : ℤ) (by omega)
        simp only [uVec, wVec, vVec, zVec, h1, and_self, ↓reduceIte]
        rcases hp.1 with ha | ha <;> rcases hp.2 with hb | hb <;> simp [ha, hb]
      · have h1' : ¬(posAt k ≤ t.val ∧ t.val < posAt k + gAt k) := by omega
        have hp := (hPair k).1 (((2 * q - 1 - t.val) - posAt k : ℕ) : ℤ) (by omega)
        simp only [uVec, wVec, vVec, zVec, h1', h2, and_self, ↓reduceIte]
        rcases hp.1 with ha | ha <;> rcases hp.2 with hb | hb <;> simp [ha, hb]
    have hze : ∀ (k : Fin w),
        ¬((posAt k ≤ t.val ∧ t.val < posAt k + gAt k) ∨
          (posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k)) →
        uVec k t = 0 ∧ wVec k t = 0 ∧ vVec k t = 0 ∧ zVec k t = 0 := by
      intro k hk
      have h1 : ¬(posAt k ≤ t.val ∧ t.val < posAt k + gAt k) := fun h => hk (Or.inl h)
      have h2 : ¬(posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k) := fun h => hk (Or.inr h)
      simp only [uVec, wVec, vVec, zVec, h1, h2, ↓reduceIte, and_self]
    rcases hloc with ⟨k₀, hk₀, hu⟩
    have hne0 := hnz k₀ hk₀
    refine ⟨⟨k₀, hne0.1, fun k h => hu k (by by_contra hc; exact h (hze k hc).1)⟩,
      ⟨k₀, hne0.2.1, fun k h => hu k (by by_contra hc; exact h (hze k hc).2.1)⟩,
      ⟨k₀, hne0.2.2.1, fun k h => hu k (by by_contra hc; exact h (hze k hc).2.2.1)⟩,
      ⟨k₀, hne0.2.2.2, fun k h => hu k (by by_contra hc; exact h (hze k hc).2.2.2)⟩⟩
  have hvec_vals : ∀ k t,
      (uVec k t = 0 ∨ uVec k t = 1 ∨ uVec k t = -1) ∧
      (wVec k t = 0 ∨ wVec k t = 1 ∨ wVec k t = -1) ∧
      (vVec k t = 0 ∨ vVec k t = 1 ∨ vVec k t = -1) ∧
      (zVec k t = 0 ∨ zVec k t = 1 ∨ zVec k t = -1) := by
    intro k t
    by_cases h1 : posAt k ≤ t.val ∧ t.val < posAt k + gAt k
    · have hp := (hPair k).1 ((t.val - posAt k : ℕ) : ℤ) (by omega)
      simp only [uVec, wVec, vVec, zVec, h1, and_self, ↓reduceIte]
      rcases hp.1 with ha | ha <;> rcases hp.2 with hb | hb <;> simp [ha, hb]
    · by_cases h2 : posAt k ≤ 2 * q - 1 - t.val ∧ 2 * q - 1 - t.val < posAt k + gAt k
      · have hp := (hPair k).1 (((2 * q - 1 - t.val) - posAt k : ℕ) : ℤ) (by omega)
        simp only [uVec, wVec, vVec, zVec, h1, h2, and_self, ↓reduceIte]
        rcases hp.1 with ha | ha <;> rcases hp.2 with hb | hb <;> simp [ha, hb]
      · simp [uVec, wVec, vVec, zVec, h1, h2]
  have hMA_e := hblk_entries 0 uVec (fun t => (hvec_props t).1) (fun k t => (hvec_vals k t).1)
  have hMB_e := hblk_entries 1 wVec (fun t => (hvec_props t).2.1) (fun k t => (hvec_vals k t).2.1)
  have hMC_e := hblk_entries 2 vVec (fun t => (hvec_props t).2.2.1) (fun k t => (hvec_vals k t).2.2.1)
  have hMD_e := hblk_entries 3 zVec (fun t => (hvec_props t).2.2.2) (fun k t => (hvec_vals k t).2.2.2)
  have hblk_sq : ∀ (s : Fin 4) (vec : Fin w → ZMod (2 * q) → ℤ) (par : ℤ),
      (∀ k t, vec k (-1 - t) = par * vec k t) → par * par = 1 →
      (∑ k : Fin w, slotE w s k ⊗ₖ circM (vec k)) *
        (∑ k : Fin w, slotE w s k ⊗ₖ circM (vec k))ᵀ =
      ((2 ^ (4 * w) : ℕ) : ℤ) • ((1 : Matrix (SlotIdx w) (SlotIdx w) ℤ) ⊗ₖ
        (∑ k : Fin w, circM (vec k) * (circM (vec k))ᵀ)) := by
    intro s vec par hpar hpar2
    rw [Matrix.transpose_sum, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul]
    have hdiag :
        (∑ i : Fin w, ∑ j : Fin w,
          (slotE w s i * (slotE w s j)ᵀ) ⊗ₖ (circM (vec i) * (circM (vec j))ᵀ)) =
        ∑ i : Fin w, (slotE w s i * (slotE w s i)ᵀ) ⊗ₖ (circM (vec i) * (circM (vec i))ᵀ) := by
      have hoff : ∑ i : Fin w, ∑ j ∈ Finset.univ.erase i,
          (slotE w s i * (slotE w s j)ᵀ) ⊗ₖ (circM (vec i) * (circM (vec j))ᵀ) = 0 := by
        have h2 : (2 : ℤ) • (∑ i : Fin w, ∑ j ∈ Finset.univ.erase i,
            (slotE w s i * (slotE w s j)ᵀ) ⊗ₖ (circM (vec i) * (circM (vec j))ᵀ)) = 0 := by
          rw [two_smul]
          conv_rhs => rw [← zero_add (0 : Matrix Blk Blk ℤ)]
          have hswap : (∑ i : Fin w, ∑ j ∈ Finset.univ.erase i,
              (slotE w s i * (slotE w s j)ᵀ) ⊗ₖ (circM (vec i) * (circM (vec j))ᵀ)) =
              (∑ i : Fin w, ∑ j ∈ Finset.univ.erase i,
              (slotE w s j * (slotE w s i)ᵀ) ⊗ₖ (circM (vec j) * (circM (vec i))ᵀ)) := by
            rw [Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro p hp; simp at hp ⊢; exact Ne.symm hp
            · intro p₁ _ p₂ _ h
              rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
              simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
              rcases h with ⟨rfl, rfl⟩; rfl
            · intro p hp; refine ⟨⟨p.2, p.1⟩, ?_, rfl⟩; simp at hp ⊢; exact Ne.symm hp
          nth_rw 2 [hswap]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hcirc : circM (vec j) * (circM (vec i))ᵀ = circM (vec i) * (circM (vec j))ᵀ := by
            have := circM_amicable_of_parity (vec j) (vec i) par par (hpar j) (hpar i)
            rwa [hpar2, one_smul] at this
          rw [hcirc]
          ext p r
          simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply]
          have hanti := congrFun (congrFun (slotE_anti_amicable_same w s hne) p.1) r.1
          simp only [Matrix.add_apply, Matrix.zero_apply] at hanti
          linear_combination hanti * (circM (vec i) * (circM (vec j))ᵀ) p.2 r.2
        ext p r
        have h0 := congrFun (congrFun h2 p) r
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h0 ⊢
        omega
      have hsplit : ∀ i : Fin w,
          (∑ j : Fin w, (slotE w s i * (slotE w s j)ᵀ) ⊗ₖ (circM (vec i) * (circM (vec j))ᵀ)) =
          (slotE w s i * (slotE w s i)ᵀ) ⊗ₖ (circM (vec i) * (circM (vec i))ᵀ) +
          ∑ j ∈ Finset.univ.erase i,
            (slotE w s i * (slotE w s j)ᵀ) ⊗ₖ (circM (vec i) * (circM (vec j))ᵀ) := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, hoff, add_zero]
    rw [hdiag]
    ext p r
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
      slotE_mul_transpose_self, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hblk_cross : ∀ {s₁ s₂ : Fin 4} (_ : s₁ ≠ s₂)
      (v₁ v₂ : Fin w → ZMod (2 * q) → ℤ) (p₁ p₂ : ℤ),
      (∀ k t, v₁ k (-1 - t) = p₁ * v₁ k t) →
      (∀ k t, v₂ k (-1 - t) = p₂ * v₂ k t) →
      (∑ k : Fin w, slotE w s₁ k ⊗ₖ circM (v₁ k)) *
        (∑ k : Fin w, slotE w s₂ k ⊗ₖ circM (v₂ k))ᵀ =
      (p₁ * p₂) • ((∑ k : Fin w, slotE w s₂ k ⊗ₖ circM (v₂ k)) *
        (∑ k : Fin w, slotE w s₁ k ⊗ₖ circM (v₁ k))ᵀ) := by
    intro s₁ s₂ hne v₁ v₂ p₁ p₂ hp₁ hp₂
    rw [Matrix.transpose_sum, Matrix.transpose_sum, Matrix.sum_mul, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul]
    rw [Finset.smul_sum]
    simp_rw [Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [slotE_amicable_diff w hne i j, circM_amicable_of_parity (v₁ i) (v₂ j) p₁ p₂ (hp₁ i) (hp₂ j)]
    ext x y
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]; ring
  have hsq_sum : MA * MAᵀ + MB * MBᵀ + MC * MCᵀ + MD * MDᵀ =
      ((2 ^ (4 * w) * (8 * q) : ℕ) : ℤ) • (1 : Matrix Blk Blk ℤ) := by
    rw [hblk_sq 0 uVec 1 hpar_u rfl, hblk_sq 1 wVec 1 hpar_w rfl,
      hblk_sq 2 vVec (-1) hpar_v rfl, hblk_sq 3 zVec (-1) hpar_z rfl]
    have hcirc_sum :
        (∑ k : Fin w, circM (uVec k) * (circM (uVec k))ᵀ) +
        (∑ k : Fin w, circM (wVec k) * (circM (wVec k))ᵀ) +
        (∑ k : Fin w, circM (vVec k) * (circM (vVec k))ᵀ) +
        (∑ k : Fin w, circM (zVec k) * (circM (zVec k))ᵀ) =
        ((8 * q : ℕ) : ℤ) • (1 : Matrix (ZMod (2 * q)) (ZMod (2 * q)) ℤ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hterm : ∀ k : Fin w,
          circM (uVec k) * (circM (uVec k))ᵀ + circM (wVec k) * (circM (wVec k))ᵀ +
          circM (vVec k) * (circM (vVec k))ᵀ + circM (zVec k) * (circM (zVec k))ᵀ =
          ((8 * gAt k : ℕ) : ℤ) • (1 : Matrix (ZMod (2 * q)) (ZMod (2 * q)) ℤ) := by
        intro k
        have h := circM_palindromic_golay_sum (q := q) (hfit k) (aSeq k) (bSeq k) (hPair k)
        convert h using 1; abel
      rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.sum_smul]
      congr 1
      have hgsum : ∑ k : Fin w, gAt k = q := by
        simp [gAt, q, w, Fin.sum_univ_getElem]
      push_cast
      rw [← Finset.mul_sum]
      norm_cast
      rw [hgsum]
    ext p r
    have hcr := congrFun (congrFun hcirc_sum p.2) r.2
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      smul_eq_mul] at hcr ⊢
    by_cases h1 : p.1 = r.1
    · by_cases h2 : p.2 = r.2
      · have hp : p = r := Prod.ext h1 h2
        simp only [hp, ↓reduceIte, mul_one] at hcr ⊢
        push_cast at hcr ⊢
        linear_combination (2 ^ (4 * w) : ℤ) * hcr
      · have hp : p ≠ r := fun h => h2 (congrArg Prod.snd h)
        simp only [hp, h1, h2, ↓reduceIte, mul_zero] at hcr ⊢
        linear_combination ((2 ^ (4 * w) : ℕ) : ℤ) * hcr
    · have hp : p ≠ r := fun h => h1 (congrArg Prod.fst h)
      simp [hp, h1]
  have hAB : MA * MBᵀ = MB * MAᵀ := by
    have := hblk_cross (by decide +kernel : (0 : Fin 4) ≠ 1) uVec wVec 1 1 hpar_u hpar_w
    simpa using this
  have hCD : MC * MDᵀ = MD * MCᵀ := by
    have := hblk_cross (by decide +kernel : (2 : Fin 4) ≠ 3) vVec zVec (-1) (-1) hpar_v hpar_z
    simpa using this
  have hAC : MA * MCᵀ = -(MC * MAᵀ) := by
    have := hblk_cross (by decide +kernel : (0 : Fin 4) ≠ 2) uVec vVec 1 (-1) hpar_u hpar_v
    simpa using this
  have hAD : MA * MDᵀ = -(MD * MAᵀ) := by
    have := hblk_cross (by decide +kernel : (0 : Fin 4) ≠ 3) uVec zVec 1 (-1) hpar_u hpar_z
    simpa using this
  have hBC : MB * MCᵀ = -(MC * MBᵀ) := by
    have := hblk_cross (by decide +kernel : (1 : Fin 4) ≠ 2) wVec vVec 1 (-1) hpar_w hpar_v
    simpa using this
  have hBD : MB * MDᵀ = -(MD * MBᵀ) := by
    have := hblk_cross (by decide +kernel : (1 : Fin 4) ≠ 3) wVec zVec 1 (-1) hpar_w hpar_z
    simpa using this
  let blkMat : Fin 4 → Fin 4 → Matrix Blk Blk ℤ
    | 0, 0 => MA  | 0, 1 => MB  | 0, 2 => MC  | 0, 3 => MD
    | 1, 0 => -MB | 1, 1 => MA  | 1, 2 => MD  | 1, 3 => -MC
    | 2, 0 => MC  | 2, 1 => MD  | 2, 2 => MA  | 2, 3 => MB
    | 3, 0 => MD  | 3, 1 => -MC | 3, 2 => -MB | 3, 3 => MA
  let Hfinal : Matrix (Fin 4 × Blk) (Fin 4 × Blk) ℤ :=
    Matrix.of fun i j => blkMat i.1 j.1 i.2 j.2
  have hcard_final : Fintype.card (Fin 4 × Blk) = 2 ^ (4 * w + 3) * q := by
    simp only [Blk, SlotIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
      Fintype.card_bool, ZMod.card, Finset.prod_const, Finset.card_univ]
    have : (2 ^ w) ^ 4 = 2 ^ (4 * w) := by rw [← pow_mul, mul_comm]
    rw [this, pow_add]
    ring
  apply existsHadamard_of_equiv hcard_final Hfinal
  refine ⟨?_, ?_⟩
  · intro ⟨r, p⟩ ⟨c, s⟩
    fin_cases r <;> fin_cases c
    · exact hMA_e p s
    · exact hMB_e p s
    · exact hMC_e p s
    · exact hMD_e p s
    · rcases hMB_e p s with h | h <;> [right; left] <;> simp [Hfinal, blkMat, MB, h]
    · exact hMA_e p s
    · exact hMD_e p s
    · rcases hMC_e p s with h | h <;> [right; left] <;> simp [Hfinal, blkMat, MC, h]
    · exact hMC_e p s
    · exact hMD_e p s
    · exact hMA_e p s
    · exact hMB_e p s
    · exact hMD_e p s
    · rcases hMC_e p s with h | h <;> [right; left] <;> simp [Hfinal, blkMat, MC, h]
    · rcases hMB_e p s with h | h <;> [right; left] <;> simp [Hfinal, blkMat, MB, h]
    · exact hMA_e p s
  ·
    have hmul_blk : ∀ r c : Fin 4, ∀ p s : Blk,
        (Hfinal * Hfinalᵀ) (r, p) (c, s) =
        (∑ t : Fin 4, blkMat r t * (blkMat c t)ᵀ) p s := by
      intro r c p s
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Hfinal, Matrix.of_apply,
        Matrix.sum_apply]
      rw [Fintype.sum_prod_type]
    ext ⟨r, p⟩ ⟨c, s⟩
    rw [hmul_blk r c p s, hcard_final]
    have hdiag_val : ((2 ^ (4 * w) * (8 * q) : ℕ) : ℤ) = ((2 ^ (4 * w + 3) * q : ℕ) : ℤ) := by
      push_cast; rw [pow_add]; ring
    have hrow_block : ∀ r c : Fin 4,
        ∑ t : Fin 4, blkMat r t * (blkMat c t)ᵀ =
        if r = c then ((2 ^ (4 * w + 3) * q : ℕ) : ℤ) • (1 : Matrix Blk Blk ℤ) else 0 := by
      intro r c
      have hsq' : MA * MAᵀ + MB * MBᵀ + MC * MCᵀ + MD * MDᵀ =
          ((2 ^ (4 * w + 3) * q : ℕ) : ℤ) • (1 : Matrix Blk Blk ℤ) := by
        rw [hsq_sum, hdiag_val]
      fin_cases r <;> fin_cases c <;>
        simp only [Fin.sum_univ_four, blkMat, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.transpose_neg, neg_neg, ↓reduceIte]
      · exact hsq'
      · rw [hAB, hCD]; abel
      · rw [hAC, hBD]; abel
      · rw [hAD, hBC]; abel
      · rw [hAB, hCD]; abel
      · convert hsq' using 1; abel
      · rw [hBC, hAD]; abel
      · rw [hBD, hAC]; abel
      · rw [hAC, hBD]; abel
      · rw [hBC, hAD]; abel
      · convert hsq' using 1; abel
      · rw [hCD, hAB]; abel
      · rw [hAD, hBC]; abel
      · rw [hBD, hAC]; abel
      · rw [hCD, hAB]; abel
      · convert hsq' using 1; abel
    rw [hrow_block r c]
    by_cases hrc : r = c
    · subst hrc; simp [Matrix.one_apply]
    · simp [hrc]

end ApproxHadamard.GolayHadamard
