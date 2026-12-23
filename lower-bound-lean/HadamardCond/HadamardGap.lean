module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import HadamardCond.GolayClifford
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HadamardCond

open Constant23b

lemma pow_two_ne_pow_five (a b : ℕ) (hb : 1 ≤ b) : 2 ^ a ≠ 5 ^ b := by
  cases a with
  | zero =>
    have h5 : 5 ≤ 5 ^ b := by
      calc 5 = 5 ^ 1 := (pow_one 5).symm
        _ ≤ 5 ^ b := Nat.pow_le_pow_right (by omega) hb
    omega
  | succ a =>
    intro heq
    have hev : Even (2 ^ (a + 1)) := ⟨2 ^ a, by ring⟩
    have hodd : Odd (5 ^ b) := Odd.pow ⟨2, rfl⟩
    rw [heq] at hev
    obtain ⟨r, hr⟩ := hev
    obtain ⟨s, hs⟩ := hodd
    omega

lemma fract_mul_log2_5_injective :
    Function.Injective (fun b : ℕ => Int.fract ((b : ℝ) * (Real.log 5 / Real.log 2))) := by
  set θ : ℝ := Real.log 5 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hθ_pos : 0 < θ := div_pos hlog5_pos hlog2_pos
  intro b1 b2 heq
  by_contra hne
  have haux : ∀ a b : ℕ, a < b → Int.fract ((a : ℝ) * θ) = Int.fract ((b : ℝ) * θ) → False := by
    intro a b hlt hab
    have hdiff_int : ((b : ℝ) - (a : ℝ)) * θ = ((⌊(b : ℝ) * θ⌋ - ⌊(a : ℝ) * θ⌋ : ℤ) : ℝ) := by
      have h1 := Int.fract_add_floor ((a : ℝ) * θ)
      have h2 := Int.fract_add_floor ((b : ℝ) * θ)
      push_cast
      linarith
    set d : ℕ := b - a
    have hd : 1 ≤ d := by omega
    have hd_cast : ((b : ℝ) - (a : ℝ)) = (d : ℝ) := by
      dsimp [d]; rw [Nat.cast_sub (le_of_lt hlt)]
    set kZ : ℤ := ⌊(b : ℝ) * θ⌋ - ⌊(a : ℝ) * θ⌋
    have hkZ_pos : 0 < kZ := by
      have hpos : (0 : ℝ) < (kZ : ℝ) := by
        rw [← hdiff_int, hd_cast]
        exact mul_pos (by positivity) hθ_pos
      exact_mod_cast hpos
    set k : ℕ := kZ.toNat
    have hk_cast : (k : ℝ) = (kZ : ℝ) := by
      dsimp [k]; exact_mod_cast Int.toNat_of_nonneg (le_of_lt hkZ_pos)
    have hlog_eq : (k : ℝ) * Real.log 2 = (d : ℝ) * Real.log 5 := by
      have h1 : (d : ℝ) * (Real.log 5 / Real.log 2) = (k : ℝ) := by
        rw [hk_cast, ← hdiff_int, hd_cast]
      have h2 := congrArg (· * Real.log 2) h1
      field_simp [ne_of_gt hlog2_pos] at h2
      linarith
    have hexp_eq : ((2 : ℝ) ^ k) = ((5 : ℝ) ^ d) := by
      have h1 : Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have h2 : Real.exp ((d : ℝ) * Real.log 5) = (5 : ℝ) ^ d := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [← h1, ← h2, hlog_eq]
    have hnat : 2 ^ k = 5 ^ d := by exact_mod_cast hexp_eq
    exact pow_two_ne_pow_five k d hd hnat
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux b1 b2 hlt heq
  · exact haux b2 b1 hgt heq.symm

lemma exists_golay_approx (M : ℕ) (hM : 2 ≤ M) :
    ∃ B : ℕ, ∀ x : ℕ, 10 ^ B ≤ x →
      ∃ a b : ℕ, b ≤ B ∧
        (1 - 1 / (M : ℝ)) * (x : ℝ) ≤ ((2 ^ a * 10 ^ b : ℕ) : ℝ) ∧
        2 ^ a * 10 ^ b ≤ x := by
  set θ : ℝ := Real.log 5 / Real.log 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  let bucket : Fin (M + 1) → Fin M := fun b =>
    ⟨⌊(M : ℝ) * Int.fract ((b.1 : ℝ) * θ)⌋.toNat, by
      have hnn : 0 ≤ (M : ℝ) * Int.fract ((b.1 : ℝ) * θ) :=
        mul_nonneg (le_of_lt hM_pos) (Int.fract_nonneg _)
      have hlt : (M : ℝ) * Int.fract ((b.1 : ℝ) * θ) < (M : ℝ) := by
        calc (M : ℝ) * Int.fract ((b.1 : ℝ) * θ) < (M : ℝ) * 1 :=
              mul_lt_mul_of_pos_left (Int.fract_lt_one _) hM_pos
          _ = (M : ℝ) := mul_one _
      have hfl_lt : ⌊(M : ℝ) * Int.fract ((b.1 : ℝ) * θ)⌋ < (M : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hlt)
      have hfl_nn : 0 ≤ ⌊(M : ℝ) * Int.fract ((b.1 : ℝ) * θ)⌋ := Int.floor_nonneg.mpr hnn
      omega⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨u1, u2, hu_ne, hu_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hex_pair : ∃ b1 b2 : ℕ, b1 < b2 ∧
      |Int.fract ((b2 : ℝ) * θ) - Int.fract ((b1 : ℝ) * θ)| < 1 / (M : ℝ) := by
    have hclose : ∀ x y : Fin (M + 1), bucket x = bucket y →
        |Int.fract ((y.1 : ℝ) * θ) - Int.fract ((x.1 : ℝ) * θ)| < 1 / (M : ℝ) := by
      intro x y hxy
      have hval : ⌊(M : ℝ) * Int.fract ((x.1 : ℝ) * θ)⌋.toNat =
          ⌊(M : ℝ) * Int.fract ((y.1 : ℝ) * θ)⌋.toNat := congrArg Fin.val hxy
      have hnnx : 0 ≤ ⌊(M : ℝ) * Int.fract ((x.1 : ℝ) * θ)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hM_pos) (Int.fract_nonneg _))
      have hnny : 0 ≤ ⌊(M : ℝ) * Int.fract ((y.1 : ℝ) * θ)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hM_pos) (Int.fract_nonneg _))
      have hfl_eq : ⌊(M : ℝ) * Int.fract ((x.1 : ℝ) * θ)⌋ =
          ⌊(M : ℝ) * Int.fract ((y.1 : ℝ) * θ)⌋ := by omega
      set c : ℝ := (⌊(M : ℝ) * Int.fract ((x.1 : ℝ) * θ)⌋ : ℝ)
      have hx1 : c ≤ (M : ℝ) * Int.fract ((x.1 : ℝ) * θ) := Int.floor_le _
      have hx2 : (M : ℝ) * Int.fract ((x.1 : ℝ) * θ) < c + 1 := Int.lt_floor_add_one _
      have hy1 : c ≤ (M : ℝ) * Int.fract ((y.1 : ℝ) * θ) := by
        dsimp only [c]; rw [hfl_eq]; exact Int.floor_le _
      have hy2 : (M : ℝ) * Int.fract ((y.1 : ℝ) * θ) < c + 1 := by
        dsimp only [c]; rw [hfl_eq]; exact Int.lt_floor_add_one _
      have hM_mul : |(M : ℝ) * Int.fract ((y.1 : ℝ) * θ) - (M : ℝ) * Int.fract ((x.1 : ℝ) * θ)| < 1 :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [← mul_sub, abs_mul, abs_of_pos hM_pos] at hM_mul
      rwa [lt_div_iff₀' hM_pos]
    rcases lt_or_gt_of_ne (fun h => hu_ne (Fin.ext h)) with hlt | hgt
    · exact ⟨u1.1, u2.1, hlt, hclose u1 u2 hu_eq⟩
    · exact ⟨u2.1, u1.1, hgt, hclose u2 u1 hu_eq.symm⟩
  obtain ⟨b1, b2, hb_lt, hδ_lt⟩ := hex_pair
  set d : ℕ := b2 - b1
  have hd_pos : 1 ≤ d := by omega
  set δ : ℝ := Int.fract ((b2 : ℝ) * θ) - Int.fract ((b1 : ℝ) * θ)
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hfeq : Int.fract ((b2 : ℝ) * θ) = Int.fract ((b1 : ℝ) * θ) := sub_eq_zero.mp h0
    have := fract_mul_log2_5_injective hfeq
    omega
  set mZ : ℤ := ⌊(b2 : ℝ) * θ⌋ - ⌊(b1 : ℝ) * θ⌋
  have hδ_eq : δ = (d : ℝ) * θ - (mZ : ℝ) := by
    have h1 := Int.fract_add_floor ((b1 : ℝ) * θ)
    have h2 := Int.fract_add_floor ((b2 : ℝ) * θ)
    have hd_cast : (d : ℝ) = (b2 : ℝ) - (b1 : ℝ) := by
      dsimp [d]; exact Nat.cast_sub (le_of_lt hb_lt)
    dsimp [δ, mZ]
    rw [hd_cast]; push_cast; linarith
  have hδ_abs_pos : 0 < |δ| := abs_pos.mpr hδ_ne
  set K : ℕ := Nat.ceil (1 / |δ|) + 1
  set B : ℕ := K * d
  have hcover : ∀ y : ℝ, 0 ≤ y → y < 1 →
      ∃ (j : ℕ) (z : ℤ), j ≤ K ∧ 0 ≤ y - ((j * d : ℕ) : ℝ) * θ - (z : ℝ) ∧
        y - ((j * d : ℕ) : ℝ) * θ - (z : ℝ) < 1 / (M : ℝ) := by
    intro y hy0 hy1
    by_cases hδpos : 0 < δ
    · set j : ℕ := ⌊y / δ⌋.toNat
      have hj_nn : 0 ≤ y / δ := div_nonneg hy0 (le_of_lt hδpos)
      have hj_cast : (j : ℝ) = (⌊y / δ⌋ : ℝ) := by
        dsimp [j]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hj_nn)
      have hj_le_K : j ≤ K := by
        have h1 : (j : ℝ) ≤ y / δ := by rw [hj_cast]; exact Int.floor_le _
        have h2 : y / δ ≤ 1 / |δ| := by
          rw [abs_of_pos hδpos]; exact div_le_div_of_nonneg_right (le_of_lt hy1) (le_of_lt hδpos)
        have h3 : 1 / |δ| ≤ (Nat.ceil (1 / |δ|) : ℝ) := Nat.le_ceil _
        have : (j : ℝ) ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
        exact_mod_cast this
      have hj_lo : (j : ℝ) * δ ≤ y := by
        rw [hj_cast]; exact (le_div_iff₀ hδpos).mp (Int.floor_le _)
      have hj_hi : y < ((j : ℝ) + 1) * δ := by
        have h := Int.lt_floor_add_one (y / δ)
        rw [← hj_cast] at h
        exact (div_lt_iff₀ hδpos).mp h
      refine ⟨j, -((j : ℤ) * mZ), hj_le_K, ?_, ?_⟩
      · have hrew : ((j * d : ℕ) : ℝ) * θ + ((-(j : ℤ) * mZ : ℤ) : ℝ) = (j : ℝ) * δ := by
          rw [hδ_eq]; push_cast; ring
        have hrew' : y - ((j * d : ℕ) : ℝ) * θ - ((-((j : ℤ) * mZ) : ℤ) : ℝ) = y - (j : ℝ) * δ := by
          push_cast; rw [hδ_eq]; ring
        rw [hrew']; linarith
      · have hrew' : y - ((j * d : ℕ) : ℝ) * θ - ((-((j : ℤ) * mZ) : ℤ) : ℝ) = y - (j : ℝ) * δ := by
          push_cast; rw [hδ_eq]; ring
        rw [hrew']
        have hδ_lt' : δ < 1 / (M : ℝ) := by rwa [abs_of_pos hδpos] at hδ_lt
        linarith
    · have hδneg : δ < 0 := lt_of_le_of_ne (not_lt.mp hδpos) hδ_ne
      set δ' : ℝ := -δ
      have hδ'_pos : 0 < δ' := by linarith
      have hδ'_lt : δ' < 1 / (M : ℝ) := by
        simpa [δ', abs_of_neg hδneg] using hδ_lt
      set j : ℕ := ⌊(1 - y) / δ'⌋.toNat + 1
      have hj_nn : 0 ≤ (1 - y) / δ' := div_nonneg (by linarith) (le_of_lt hδ'_pos)
      have hj_le_K : j ≤ K := by
        have h1 : (⌊(1 - y) / δ'⌋.toNat : ℝ) ≤ (1 - y) / δ' := by
          have : (⌊(1 - y) / δ'⌋.toNat : ℝ) = (⌊(1 - y) / δ'⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hj_nn)
          rw [this]; exact Int.floor_le _
        have h2 : (1 - y) / δ' ≤ 1 / |δ| := by
          rw [abs_of_neg hδneg]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ'_pos)
        have h3 : 1 / |δ| ≤ (Nat.ceil (1 / |δ|) : ℝ) := Nat.le_ceil _
        have : (⌊(1 - y) / δ'⌋.toNat : ℝ) ≤ (Nat.ceil (1 / |δ|) : ℝ) := by linarith
        have hnat : ⌊(1 - y) / δ'⌋.toNat ≤ Nat.ceil (1 / |δ|) := by exact_mod_cast this
        dsimp [j, K]; omega
      have hlo : (1 - y) < (j : ℝ) * δ' := by
        have h := Int.lt_floor_add_one ((1 - y) / δ')
        have hj_eq : (j : ℝ) = (⌊(1 - y) / δ'⌋ : ℝ) + 1 := by
          dsimp [j]; push_cast
          have : (⌊(1 - y) / δ'⌋.toNat : ℝ) = (⌊(1 - y) / δ'⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hj_nn)
          rw [this]
        rw [← hj_eq] at h
        exact (div_lt_iff₀ hδ'_pos).mp h
      have hhi : ((j : ℝ) - 1) * δ' ≤ 1 - y := by
        have hj_eq : (j : ℝ) - 1 = (⌊(1 - y) / δ'⌋ : ℝ) := by
          dsimp [j]; push_cast
          have : (⌊(1 - y) / δ'⌋.toNat : ℝ) = (⌊(1 - y) / δ'⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hj_nn)
          linarith
        rw [hj_eq]
        exact (le_div_iff₀ hδ'_pos).mp (Int.floor_le _)
      refine ⟨j, 1 - (j : ℤ) * mZ, hj_le_K, ?_, ?_⟩
      · have hrew : y - ((j * d : ℕ) : ℝ) * θ - ((1 - (j : ℤ) * mZ : ℤ) : ℝ) =
            (j : ℝ) * δ' - (1 - y) := by
          push_cast; simp only [δ', hδ_eq]; ring
        rw [hrew]; linarith
      · have hrew : y - ((j * d : ℕ) : ℝ) * θ - ((1 - (j : ℤ) * mZ : ℤ) : ℝ) =
            (j : ℝ) * δ' - (1 - y) := by
          push_cast; simp only [δ', hδ_eq]; ring
        rw [hrew]; linarith
  refine ⟨B, ?_⟩
  intro x hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    have : 1 ≤ 10 ^ B := Nat.one_le_pow B 10 (by omega)
    have : 1 ≤ x := le_trans this hx
    positivity
  set L : ℝ := Real.log (x : ℝ) / Real.log 2
  set y : ℝ := Int.fract L
  obtain ⟨j, z, hj_le, hlo, hhi⟩ := hcover y (Int.fract_nonneg L) (Int.fract_lt_one L)
  set b : ℕ := j * d
  have hb_le : b ≤ B := Nat.mul_le_mul_right d hj_le
  set aZ : ℤ := ⌊L⌋ + z
  have hL_diff : L - ((aZ : ℝ) + (b : ℝ) * θ) = y - ((j * d : ℕ) : ℝ) * θ - (z : ℝ) := by
    have hfl := Int.fract_add_floor L
    dsimp [y, aZ, b]; push_cast; linarith
  have hdiff_nn : 0 ≤ L - ((aZ : ℝ) + (b : ℝ) * θ) := by rw [hL_diff]; exact hlo
  have hdiff_lt : L - ((aZ : ℝ) + (b : ℝ) * θ) < 1 / (M : ℝ) := by rw [hL_diff]; exact hhi
  have h10b_le : ((10 ^ b : ℕ) : ℝ) ≤ (x : ℝ) := by
    have : 10 ^ b ≤ 10 ^ B := Nat.pow_le_pow_right (by omega) hb_le
    exact_mod_cast le_trans this hx
  have hlog10 : Real.log ((10 ^ b : ℕ) : ℝ) / Real.log 2 = (b : ℝ) + (b : ℝ) * θ := by
    have h10 : ((10 ^ b : ℕ) : ℝ) = (2 : ℝ) ^ b * (5 : ℝ) ^ b := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
    rw [h10, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    dsimp [θ]; field_simp [ne_of_gt hlog2_pos]
  have hL_ge : (b : ℝ) + (b : ℝ) * θ ≤ L := by
    rw [← hlog10]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) h10b_le) (le_of_lt hlog2_pos)
  have h1M_lt1 : 1 / (M : ℝ) < 1 := by
    rw [div_lt_one hM_pos]; exact_mod_cast (show 1 < M by omega)
  have haZ_gt : ((b : ℤ) : ℝ) - 1 < (aZ : ℝ) := by push_cast; linarith
  have haZ_ge_b : (b : ℤ) ≤ aZ := by
    have : (b : ℤ) - 1 < aZ := by exact_mod_cast haZ_gt
    omega
  set a : ℕ := (aZ - b).toNat
  have ha_eq : (a : ℝ) + (b : ℝ) = (aZ : ℝ) := by
    have : (a : ℤ) = aZ - b := Int.toNat_of_nonneg (by omega)
    have h2 : (a : ℤ) + (b : ℤ) = aZ := by omega
    exact_mod_cast h2
  have hval_log : Real.log ((2 ^ a * 10 ^ b : ℕ) : ℝ) = ((aZ : ℝ) + (b : ℝ) * θ) * Real.log 2 := by
    have hcast : ((2 ^ a * 10 ^ b : ℕ) : ℝ) = (2 : ℝ) ^ (a + b) * (5 : ℝ) ^ b := by
      push_cast; rw [show (10 : ℝ) = 2 * 5 by norm_num, mul_pow, pow_add]; ring
    rw [hcast, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; rw [ha_eq]
    dsimp [θ]; field_simp [ne_of_gt hlog2_pos]
  refine ⟨a, b, hb_le, ?_, ?_⟩
  ·
    have hlog_lb : Real.log (x : ℝ) - Real.log 2 / (M : ℝ) ≤ Real.log ((2 ^ a * 10 ^ b : ℕ) : ℝ) := by
      rw [hval_log]
      have h1 : L * Real.log 2 - ((aZ : ℝ) + (b : ℝ) * θ) * Real.log 2 < (1 / (M : ℝ)) * Real.log 2 := by
        have := mul_lt_mul_of_pos_right hdiff_lt hlog2_pos
        linarith
      have hLmul : L * Real.log 2 = Real.log (x : ℝ) := div_mul_cancel₀ _ (ne_of_gt hlog2_pos)
      have hdiv : (1 / (M : ℝ)) * Real.log 2 = Real.log 2 / (M : ℝ) := by ring
      linarith
    have hexp_lb : Real.exp (Real.log (x : ℝ) - Real.log 2 / (M : ℝ)) ≤ ((2 ^ a * 10 ^ b : ℕ) : ℝ) := by
      calc Real.exp (Real.log (x : ℝ) - Real.log 2 / (M : ℝ))
          ≤ Real.exp (Real.log ((2 ^ a * 10 ^ b : ℕ) : ℝ)) := Real.exp_le_exp.mpr hlog_lb
        _ = ((2 ^ a * 10 ^ b : ℕ) : ℝ) := Real.exp_log (by positivity)
    rw [Real.exp_sub, Real.exp_log hx_pos] at hexp_lb
    have hlog2_lt1 : Real.log 2 < 1 := by
      have : Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) (by
        have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
        linarith)
      simpa using this
    have hexp_ge : 1 - 1 / (M : ℝ) ≤ Real.exp (-(Real.log 2 / (M : ℝ))) := by
      have h1 := Real.add_one_le_exp (-(Real.log 2 / (M : ℝ)))
      have h2 : Real.log 2 / (M : ℝ) ≤ 1 / (M : ℝ) :=
        div_le_div_of_nonneg_right (le_of_lt hlog2_lt1) (le_of_lt hM_pos)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (le_of_lt hx_pos)
    rw [Real.exp_neg, inv_mul_eq_div] at hmul
    rw [mul_comm] at hmul
    have hdiv_eq : (x : ℝ) / Real.exp (Real.log 2 / (M : ℝ)) = Real.exp (-(Real.log 2 / (M : ℝ))) * (x : ℝ) := by
      rw [Real.exp_neg, inv_mul_eq_div]
    linarith
  ·
    have hlog_ub : Real.log ((2 ^ a * 10 ^ b : ℕ) : ℝ) ≤ Real.log (x : ℝ) := by
      rw [hval_log]
      have h1 := mul_nonneg hdiff_nn (le_of_lt hlog2_pos)
      have hLmul : L * Real.log 2 = Real.log (x : ℝ) := div_mul_cancel₀ _ (ne_of_gt hlog2_pos)
      have hdiv : (1 / (M : ℝ)) * Real.log 2 = Real.log 2 / (M : ℝ) := by ring
      linarith
    have hreal : ((2 ^ a * 10 ^ b : ℕ) : ℝ) ≤ (x : ℝ) := by
      calc ((2 ^ a * 10 ^ b : ℕ) : ℝ)
          = Real.exp (Real.log ((2 ^ a * 10 ^ b : ℕ) : ℝ)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log (x : ℝ)) := Real.exp_le_exp.mpr hlog_ub
        _ = (x : ℝ) := Real.exp_log hx_pos
    exact_mod_cast hreal

private lemma binary_golay_sum : ∀ p : ℕ,
    ∃ (t : ℕ) (g : Fin t → ℕ),
      (∀ r : Fin t, ∃ a b : ℕ, g r = 2 ^ a * 10 ^ b) ∧
      (∑ r : Fin t, g r) = p ∧
      t ≤ p := by
  intro p
  induction p with
  | zero => exact ⟨0, Fin.elim0, fun r => r.elim0, by simp, le_rfl⟩
  | succ p ih =>
    obtain ⟨t, g, hg, hsum, hle⟩ := ih
    refine ⟨t + 1, Fin.cons 1 g, ?_, ?_, by omega⟩
    · intro r
      refine Fin.cases ?_ (fun r' => hg r') r
      exact ⟨0, 0, by norm_num⟩
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, hsum]
      omega

lemma greedy_golay_sum (M : ℕ) (hM : 2 ≤ M) :
    ∃ C : ℕ, ∀ p : ℕ, 1 ≤ p →
      ∃ (t : ℕ) (g : Fin t → ℕ),
        (∀ r : Fin t, ∃ a b : ℕ, g r = 2 ^ a * 10 ^ b) ∧
        (∑ r : Fin t, g r) = p ∧
        (t : ℝ) ≤ Real.log (p : ℝ) / Real.log (M : ℝ) + (C : ℝ) := by
  obtain ⟨B, hB⟩ := exists_golay_approx M hM
  refine ⟨10 ^ B + 1, ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp1
    by_cases hsmall : p < 10 ^ B
    · obtain ⟨t, g, hg, hsum, hle⟩ := binary_golay_sum p
      refine ⟨t, g, hg, hsum, ?_⟩
      have hlog_nn : 0 ≤ Real.log (p : ℝ) / Real.log (M : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) (le_of_lt hlogM_pos)
      have ht_le : (t : ℝ) ≤ ((10 ^ B + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show t ≤ 10 ^ B + 1 by omega)
      linarith
    · have hge : 10 ^ B ≤ p := not_lt.mp hsmall
      obtain ⟨a, b, _, hlo, hhi⟩ := hB p hge
      set g0 : ℕ := 2 ^ a * 10 ^ b
      have hg0_pos : 1 ≤ g0 := by dsimp [g0]; exact Nat.mul_pos (by positivity) (by positivity)
      set rem : ℕ := p - g0
      have hrem_lt : rem < p := by omega
      have hrem_le : (rem : ℝ) ≤ (p : ℝ) / (M : ℝ) := by
        have hcast : (rem : ℝ) = (p : ℝ) - (g0 : ℝ) := Nat.cast_sub hhi
        rw [hcast]
        have : (1 - 1 / (M : ℝ)) * (p : ℝ) = (p : ℝ) - (p : ℝ) / (M : ℝ) := by ring
        linarith
      by_cases hrem0 : rem = 0
      · have hp_eq : p = g0 := by omega
        refine ⟨1, fun _ => g0, fun _ => ⟨a, b, rfl⟩, by simp [hp_eq], ?_⟩
        have hlog_nn : 0 ≤ Real.log (p : ℝ) / Real.log (M : ℝ) :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) (le_of_lt hlogM_pos)
        have h1 : (1 : ℝ) ≤ ((10 ^ B + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (10 ^ B)
        linarith
      · have hrem1 : 1 ≤ rem := by omega
        obtain ⟨t, g, hg, hsum, ht_bd⟩ := ih rem hrem_lt hrem1
        refine ⟨t + 1, Fin.cons g0 g, ?_, ?_, ?_⟩
        · intro r
          refine Fin.cases ⟨a, b, rfl⟩ (fun r' => hg r') r
        · rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, hsum]
          omega
        · have hlog_rem : Real.log (rem : ℝ) ≤ Real.log (p : ℝ) - Real.log (M : ℝ) := by
            calc Real.log (rem : ℝ)
                ≤ Real.log ((p : ℝ) / (M : ℝ)) := Real.log_le_log (by positivity) hrem_le
              _ = Real.log (p : ℝ) - Real.log (M : ℝ) := Real.log_div (by positivity) (by positivity)
          have hdiv : Real.log (rem : ℝ) / Real.log (M : ℝ) ≤
              Real.log (p : ℝ) / Real.log (M : ℝ) - 1 := by
            have := div_le_div_of_nonneg_right hlog_rem (le_of_lt hlogM_pos)
            rw [sub_div, div_self (ne_of_gt hlogM_pos)] at this
            exact this
          push_cast at ht_bd ⊢
          linarith

theorem hadamard_gap (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ m : ℕ, n ≤ m ∧ (m : ℝ) ≤ (n : ℝ) + (n : ℝ) ^ ε ∧ HasHadamard m := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℕ := Nat.ceil (Real.exp (16 * Real.log 2 / ε)) + 2
  have hM2 : 2 ≤ M := by omega
  have hlogM_ge : 16 * Real.log 2 / ε ≤ Real.log (M : ℝ) := by
    have h1 : Real.exp (16 * Real.log 2 / ε) ≤ (M : ℝ) := by
      have hc := Nat.le_ceil (Real.exp (16 * Real.log 2 / ε))
      dsimp [M]; push_cast; linarith
    calc 16 * Real.log 2 / ε = Real.log (Real.exp (16 * Real.log 2 / ε)) := (Real.log_exp _).symm
      _ ≤ Real.log (M : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hlogM_pos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le (by positivity) hlogM_ge
  have hexp_ratio : 4 * Real.log 2 / Real.log (M : ℝ) ≤ ε / 4 := by
    rw [div_le_div_iff₀ hlogM_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 := mul_le_mul_of_nonneg_left hlogM_ge (le_of_lt hε)
    field_simp [ne_of_gt hε] at h1
    linarith
  obtain ⟨C, hC⟩ := greedy_golay_sum M hM2
  set K0 : ℝ := (2 : ℝ) ^ (4 * C + 3)
  have hK0_pos : 0 < K0 := by positivity
  have hmul_had : ∀ p : ℕ, 1 ≤ p →
      ∃ s : ℕ, ((2 ^ s : ℕ) : ℝ) ≤ K0 * (p : ℝ) ^ (ε / 4) ∧ HasHadamard (2 ^ s * p) := by
    intro p hp1
    obtain ⟨t, g, hg, hsum, ht_bd⟩ := hC p hp1
    have hg_golay : ∀ r : Fin t, 0 < g r ∧ ∃ u v : Fin (g r) → ℤ, IsGolayPair (g r) u v := by
      intro r
      obtain ⟨a, b, hr_eq⟩ := hg r
      rw [hr_eq]
      exact ⟨Nat.mul_pos (by positivity) (by positivity), golay_pow2_pow10 a b⟩
    have hH := hasHadamard_of_golay_sum t g hg_golay (by omega)
    rw [hsum] at hH
    refine ⟨4 * t + 3, ?_, hH⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hlog_p_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp1)
    have h1 : ((4 * t + 3 : ℕ) : ℝ) * Real.log 2 ≤
        ((4 * C + 3 : ℕ) : ℝ) * Real.log 2 + (ε / 4) * Real.log (p : ℝ) := by
      have h2 : (4 * (t : ℝ) + 3) * Real.log 2 ≤
          (4 * (Real.log (p : ℝ) / Real.log (M : ℝ) + (C : ℝ)) + 3) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlog2_pos)
      have h3 : 4 * (Real.log (p : ℝ) / Real.log (M : ℝ)) * Real.log 2 =
          (4 * Real.log 2 / Real.log (M : ℝ)) * Real.log (p : ℝ) := by ring
      have h4 : (4 * Real.log 2 / Real.log (M : ℝ)) * Real.log (p : ℝ) ≤ (ε / 4) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right hexp_ratio hlog_p_nn
      push_cast; linarith
    have hexp_le := Real.exp_le_exp.mpr h1
    have hL : Real.exp (((4 * t + 3 : ℕ) : ℝ) * Real.log 2) = ((2 ^ (4 * t + 3) : ℕ) : ℝ) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]; push_cast; rfl
    have hR : Real.exp (((4 * C + 3 : ℕ) : ℝ) * Real.log 2 + (ε / 4) * Real.log (p : ℝ)) =
        K0 * (p : ℝ) ^ (ε / 4) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num),
        mul_comm (ε / 4), Real.rpow_def_of_pos hp_pos]
    rwa [hL, hR] at hexp_le
  set N : ℕ := max 2 (Nat.ceil ((2 * K0) ^ (4 / (3 * ε))) + 1)
  refine ⟨N, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2K0_le : 2 * K0 * (n : ℝ) ^ (ε / 4) ≤ (n : ℝ) ^ ε := by
    have hpow_ge : 2 * K0 ≤ (n : ℝ) ^ (3 * ε / 4) := by
      have hbase : (2 * K0) ^ (4 / (3 * ε)) ≤ (n : ℝ) := by
        have hc := Nat.le_ceil ((2 * K0) ^ (4 / (3 * ε)))
        have : (Nat.ceil ((2 * K0) ^ (4 / (3 * ε))) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show Nat.ceil ((2 * K0) ^ (4 / (3 * ε))) ≤ n by omega)
        linarith
      have h34_pos : 0 < 3 * ε / 4 := by positivity
      have h1 := Real.rpow_le_rpow (by positivity) hbase (le_of_lt h34_pos)
      rw [← Real.rpow_mul (by positivity)] at h1
      have hmul1 : (4 / (3 * ε)) * (3 * ε / 4) = 1 := by field_simp [ne_of_gt hε]
      rw [hmul1, Real.rpow_one] at h1
      exact h1
    calc 2 * K0 * (n : ℝ) ^ (ε / 4)
        ≤ (n : ℝ) ^ (3 * ε / 4) * (n : ℝ) ^ (ε / 4) :=
          mul_le_mul_of_nonneg_right hpow_ge (by positivity)
      _ = (n : ℝ) ^ (3 * ε / 4 + ε / 4) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ ε := by congr 1; ring
  set T : ℝ := K0 * (n : ℝ) ^ (ε / 4)
  have hT_ge1 : 1 ≤ T := by
    have hK1 : (1 : ℝ) ≤ K0 := by
      dsimp [K0]; exact one_le_pow₀ (by norm_num)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 4) := Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
    nlinarith
  set flT : ℕ := Nat.floor T
  have hflT_pos : 1 ≤ flT := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt := Nat.lt_floor_add_one T
    have : flT = 0 := h0
    dsimp [flT] at this
    rw [this] at hlt
    norm_num at hlt; linarith)
  set q : ℕ := Nat.log 2 flT + 1
  have hT_le_2q : T ≤ ((2 ^ q : ℕ) : ℝ) := by
    have hlt : flT < 2 ^ q := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) flT
    have hfl_add : T < (flT : ℝ) + 1 := Nat.lt_floor_add_one T
    have hcast : (flT : ℝ) + 1 ≤ ((2 ^ q : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  have h2q_le_2T : ((2 ^ q : ℕ) : ℝ) ≤ 2 * T := by
    have hpow_le : 2 ^ Nat.log 2 flT ≤ flT := Nat.pow_log_le_self 2 (by omega)
    have h2q_eq : 2 ^ q = 2 * 2 ^ Nat.log 2 flT := by dsimp [q]; rw [pow_succ, mul_comm]
    have hfl_le : (flT : ℝ) ≤ T := Nat.floor_le (by linarith)
    have h1 : ((2 ^ q : ℕ) : ℝ) ≤ 2 * (flT : ℝ) := by
      rw [h2q_eq]; push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpow_le) (by norm_num)
    linarith
  have h2q_le_eps : ((2 ^ q : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by
    have h2T : 2 * T ≤ (n : ℝ) ^ ε := by dsimp [T]; linarith
    exact le_trans h2q_le_2T h2T
  set Q : ℕ := 2 ^ q
  have hQ_pos : 1 ≤ Q := Nat.one_le_pow q 2 (by omega)
  set p : ℕ := (n + Q - 1) / Q
  have hp1 : 1 ≤ p := by
    dsimp [p]
    exact Nat.div_pos (by omega) hQ_pos
  have hp_le_n : p ≤ n := by
    dsimp [p]
    have hmul_ge : n * 1 ≤ n * Q := Nat.mul_le_mul_left n hQ_pos
    have : n + Q - 1 < (n + 1) * Q := by
      have : (n + 1) * Q = n * Q + Q := by ring
      omega
    have := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at this)
    omega
  have hn_le_Qp : n ≤ Q * p := by
    have hmod := Nat.div_add_mod (n + Q - 1) Q
    have hmlt := Nat.mod_lt (n + Q - 1) hQ_pos
    have : Q * p + (n + Q - 1) % Q = n + Q - 1 := hmod
    omega
  have hQp_lt : Q * p < n + Q := by
    have hle : Q * p ≤ n + Q - 1 := Nat.mul_div_le (n + Q - 1) Q
    omega
  obtain ⟨s, hs_bd, hs_had⟩ := hmul_had p hp1
  have hp_rpow_le : (p : ℝ) ^ (ε / 4) ≤ (n : ℝ) ^ (ε / 4) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp_le_n) (by positivity)
  have h2s_le_2q : ((2 ^ s : ℕ) : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) := by
    calc ((2 ^ s : ℕ) : ℝ) ≤ K0 * (p : ℝ) ^ (ε / 4) := hs_bd
      _ ≤ K0 * (n : ℝ) ^ (ε / 4) := mul_le_mul_of_nonneg_left hp_rpow_le (le_of_lt hK0_pos)
      _ ≤ ((2 ^ q : ℕ) : ℝ) := hT_le_2q
  have hs_le_q : s ≤ q := by
    have hnat : 2 ^ s ≤ 2 ^ q := by exact_mod_cast h2s_le_2q
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hnat
  have hQp_had : HasHadamard (Q * p) := by
    have hlift := hasHadamard_pow2_mul (q - s) hs_had
    have heq : 2 ^ (q - s) * (2 ^ s * p) = Q * p := by
      dsimp [Q]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hs_le_q]
    rwa [heq] at hlift
  refine ⟨Q * p, hn_le_Qp, ?_, hQp_had⟩
  have hQp_cast : ((Q * p : ℕ) : ℝ) ≤ (n : ℝ) + (Q : ℝ) := by exact_mod_cast le_of_lt hQp_lt
  have hQ_eq : (Q : ℝ) = ((2 ^ q : ℕ) : ℝ) := rfl
  linarith

end HadamardCond
