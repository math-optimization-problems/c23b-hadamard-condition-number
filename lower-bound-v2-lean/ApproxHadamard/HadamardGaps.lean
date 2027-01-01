module

public import ApproxHadamard.GolayHadamard
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring


namespace ApproxHadamard.HadamardGaps

open Filter ApproxHadamard.GolayHadamard

private theorem two_pow_ne_five_pow {p q : ℕ} (hq : 0 < q) : 2 ^ p ≠ 5 ^ q := by
  intro h
  have h5odd : 5 ^ q % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  rcases p with _ | p
  · have h5ge : 5 ≤ 5 ^ q := by
      calc 5 = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ q := Nat.pow_le_pow_right (by omega) hq
    simp at h; omega
  · have h2even : 2 ^ (p + 1) % 2 = 0 := by
      rw [pow_succ, Nat.mul_mod_left]
    omega

private theorem fract_mul_log2_five_ne_zero {k : ℕ} (hk : 0 < k) :
    Int.fract ((k : ℝ) * (Real.log 5 / Real.log 2)) ≠ 0 := by
  intro h0
  rw [Int.fract_eq_zero_iff] at h0
  rcases h0 with ⟨m, hm⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5 : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    rw [hm]; positivity
  have hm_nonneg : (0 : ℤ) ≤ m := by
    exact_mod_cast le_of_lt hm_pos
  let p : ℕ := m.toNat
  have hp_eq : (m : ℝ) = (p : ℝ) := by
    have : (p : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
    exact_mod_cast this.symm
  have hlog_eq : Real.log ((2 ^ p : ℕ) : ℝ) = Real.log ((5 ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    have hmul : (m : ℝ) * Real.log 2 = (k : ℝ) * Real.log 5 := by
      rw [hm]; field_simp [ne_of_gt hlog2]
    rw [← hp_eq]
    simpa [Nat.cast_ofNat] using hmul
  have hreal_eq : ((2 ^ p : ℕ) : ℝ) = ((5 ^ k : ℕ) : ℝ) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hlog_eq
  exact two_pow_ne_five_pow hk (by exact_mod_cast hreal_eq)

private theorem kronecker_net_log2_five {M : ℕ} (hM : 2 ≤ M) :
    ∃ B : ℕ, ∀ y : ℝ, 0 ≤ y → y < 1 →
      ∃ b : ℕ, ∃ c : ℤ, b ≤ B ∧
        y - 1 / (M : ℝ) ≤ (c : ℝ) + (b : ℝ) * (Real.log 5 / Real.log 2) ∧
        (c : ℝ) + (b : ℝ) * (Real.log 5 / Real.log 2) ≤ y := by
  let θ : ℝ := Real.log 5 / Real.log 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let bin : Fin (M + 1) → Fin M := fun j =>
    ⟨min (M - 1) ⌊(M : ℝ) * Int.fract ((j.1 : ℝ) * θ)⌋.toNat, by omega⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt bin hcard with ⟨j₁, j₂, hne, hbin⟩
  wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
  · exact this j₂ j₁ hne.symm hbin.symm (lt_of_le_of_ne (le_of_not_gt hlt) (Fin.val_ne_of_ne hne).symm)
  have hbin_val : ∀ j : Fin (M + 1),
      ⌊(M : ℝ) * Int.fract ((j.1 : ℝ) * θ)⌋.toNat < M := by
    intro j
    have hlt1 : Int.fract ((j.1 : ℝ) * θ) < 1 := Int.fract_lt_one _
    have hmul : (M : ℝ) * Int.fract ((j.1 : ℝ) * θ) < (M : ℝ) := by nlinarith
    have hfl : ⌊(M : ℝ) * Int.fract ((j.1 : ℝ) * θ)⌋ < (M : ℤ) :=
      Int.floor_lt.mpr (by exact_mod_cast hmul)
    omega
  have hfl_eq : ⌊(M : ℝ) * Int.fract ((j₁.1 : ℝ) * θ)⌋ =
      ⌊(M : ℝ) * Int.fract ((j₂.1 : ℝ) * θ)⌋ := by
    have hv := congrArg Fin.val hbin
    simp only [bin] at hv
    have h1 := hbin_val j₁
    have h2 := hbin_val j₂
    rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)] at hv
    have hn1 : 0 ≤ ⌊(M : ℝ) * Int.fract ((j₁.1 : ℝ) * θ)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hM_pos) (Int.fract_nonneg _))
    have hn2 : 0 ≤ ⌊(M : ℝ) * Int.fract ((j₂.1 : ℝ) * θ)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hM_pos) (Int.fract_nonneg _))
    omega
  let d : ℕ := j₂.1 - j₁.1
  have hd_pos : 0 < d := by omega
  let δ : ℝ := Int.fract ((j₂.1 : ℝ) * θ) - Int.fract ((j₁.1 : ℝ) * θ)
  have hδ_lt : |δ| < 1 / (M : ℝ) := by
    have h1l : (⌊(M : ℝ) * Int.fract ((j₁.1 : ℝ) * θ)⌋ : ℝ) ≤
        (M : ℝ) * Int.fract ((j₁.1 : ℝ) * θ) := Int.floor_le _
    have h1u : (M : ℝ) * Int.fract ((j₁.1 : ℝ) * θ) <
        (⌊(M : ℝ) * Int.fract ((j₁.1 : ℝ) * θ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h2l : (⌊(M : ℝ) * Int.fract ((j₁.1 : ℝ) * θ)⌋ : ℝ) ≤
        (M : ℝ) * Int.fract ((j₂.1 : ℝ) * θ) := by rw [hfl_eq]; exact Int.floor_le _
    have h2u : (M : ℝ) * Int.fract ((j₂.1 : ℝ) * θ) <
        (⌊(M : ℝ) * Int.fract ((j₁.1 : ℝ) * θ)⌋ : ℝ) + 1 := by rw [hfl_eq]; exact Int.lt_floor_add_one _
    rw [abs_lt]
    constructor
    · rw [← neg_div, div_lt_iff₀ hM_pos]; linarith
    · rw [lt_div_iff₀ hM_pos]; linarith
  let m₀ : ℤ := ⌊(j₁.1 : ℝ) * θ⌋ - ⌊(j₂.1 : ℝ) * θ⌋
  have hδ_eq : δ = (m₀ : ℝ) + (d : ℝ) * θ := by
    have hd_cast : (d : ℝ) = (j₂.1 : ℝ) - (j₁.1 : ℝ) := by
      have : j₁.1 ≤ j₂.1 := le_of_lt hlt
      exact Nat.cast_sub this
    simp only [δ, m₀, Int.fract, Int.cast_sub, hd_cast]
    ring
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hfr : Int.fract ((d : ℝ) * θ) = 0 := by
      rw [Int.fract_eq_zero_iff]
      refine ⟨-m₀, ?_⟩
      push_cast; linarith
    exact fract_mul_log2_five_ne_zero hd_pos hfr
  rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
  ·
    let η : ℝ := -δ
    have hη_pos : 0 < η := by linarith
    have hη_lt : η < 1 / (M : ℝ) := by
      have := (abs_lt.mp hδ_lt).1; linarith
    let L : ℕ := ⌈1 / η⌉.toNat + 1
    refine ⟨L * d, fun y hy0 hy1 => ?_⟩
    by_cases hyz : y = 0
    · subst hyz
      refine ⟨0, 0, Nat.zero_le _, ?_, by simp⟩
      have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      linarith
    · have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyz)
      let k : ℕ := ⌈(1 - y) / η⌉.toNat
      have hk_nonneg : 0 ≤ ⌈(1 - y) / η⌉ :=
        Int.ceil_nonneg (div_nonneg (by linarith) (le_of_lt hη_pos))
      have hk_cast : (k : ℝ) = (⌈(1 - y) / η⌉ : ℝ) := by
        have : (k : ℤ) = ⌈(1 - y) / η⌉ := Int.toNat_of_nonneg hk_nonneg
        exact_mod_cast this
      have hk_le_L : k ≤ L := by
        have h1 : (1 - y) / η ≤ 1 / η := div_le_div_of_nonneg_right (by linarith) (le_of_lt hη_pos)
        have h2 : ⌈(1 - y) / η⌉ ≤ ⌈1 / η⌉ := Int.ceil_mono h1
        omega
      have hkl : 1 - y ≤ (k : ℝ) * η := by
        rw [hk_cast, ← div_le_iff₀ hη_pos]; exact Int.le_ceil _
      have hku : (k : ℝ) * η < 1 - y + η := by
        have hlt' : (⌈(1 - y) / η⌉ : ℝ) < (1 - y) / η + 1 := Int.ceil_lt_add_one _
        rw [hk_cast]
        have := mul_lt_mul_of_pos_right hlt' hη_pos
        rwa [add_mul, div_mul_cancel₀ _ (ne_of_gt hη_pos), one_mul] at this
      have hval : ((1 + (k : ℤ) * m₀ : ℤ) : ℝ) + ((k * d : ℕ) : ℝ) * θ = 1 - (k : ℝ) * η := by
        push_cast
        have hmd : (m₀ : ℝ) + (d : ℝ) * θ = -η := by linarith
        calc (1 : ℝ) + (k : ℝ) * (m₀ : ℝ) + (k : ℝ) * (d : ℝ) * θ
            = 1 + (k : ℝ) * ((m₀ : ℝ) + (d : ℝ) * θ) := by ring
          _ = 1 + (k : ℝ) * (-η) := by rw [hmd]
          _ = 1 - (k : ℝ) * η := by ring
      refine ⟨k * d, 1 + (k : ℤ) * m₀, Nat.mul_le_mul_right d hk_le_L, ?_, ?_⟩
      · rw [hval]; linarith
      · rw [hval]; linarith
  ·
    have hδ_lt' : δ < 1 / (M : ℝ) := (abs_lt.mp hδ_lt).2
    let L : ℕ := ⌈1 / δ⌉.toNat + 1
    refine ⟨L * d, fun y hy0 hy1 => ?_⟩
    let k : ℕ := ⌊y / δ⌋.toNat
    have hk_nonneg : 0 ≤ ⌊y / δ⌋ := Int.floor_nonneg.mpr (div_nonneg hy0 (le_of_lt hδ_pos))
    have hk_cast : (k : ℝ) = (⌊y / δ⌋ : ℝ) := by
      have : (k : ℤ) = ⌊y / δ⌋ := Int.toNat_of_nonneg hk_nonneg
      exact_mod_cast this
    have hk_le_L : k ≤ L := by
      have h1 : y / δ ≤ 1 / δ := div_le_div_of_nonneg_right (le_of_lt hy1) (le_of_lt hδ_pos)
      have h2 : ⌊y / δ⌋ ≤ ⌈1 / δ⌉ := le_trans (Int.floor_le_ceil _) (Int.ceil_mono h1)
      omega
    have hku : (k : ℝ) * δ ≤ y := by
      rw [hk_cast, ← le_div_iff₀ hδ_pos]; exact Int.floor_le _
    have hkl : y - δ < (k : ℝ) * δ := by
      have hlt' : y / δ < (⌊y / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      rw [hk_cast]
      have := mul_lt_mul_of_pos_right hlt' hδ_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hδ_pos), add_mul, one_mul] at this
      linarith
    refine ⟨k * d, (k : ℤ) * m₀, Nat.mul_le_mul_right d hk_le_L, ?_, ?_⟩
    · have hval : (((k : ℤ) * m₀ : ℤ) : ℝ) + ((k * d : ℕ) : ℝ) * θ = (k : ℝ) * δ := by
        push_cast; rw [hδ_eq]; ring
      rw [hval]; linarith
    · have hval : (((k : ℤ) * m₀ : ℤ) : ℝ) + ((k * d : ℕ) : ℝ) * θ = (k : ℝ) * δ := by
        push_cast; rw [hδ_eq]; ring
      rw [hval]; linarith

private theorem greedy_golay_step {M B : ℕ} (hM : 2 ≤ M)
    (hnet : ∀ y : ℝ, 0 ≤ y → y < 1 →
      ∃ b : ℕ, ∃ c : ℤ, b ≤ B ∧
        y - 1 / (M : ℝ) ≤ (c : ℝ) + (b : ℝ) * (Real.log 5 / Real.log 2) ∧
        (c : ℝ) + (b : ℝ) * (Real.log 5 / Real.log 2) ≤ y)
    {q : ℕ} (hq : 2 * 10 ^ B ≤ q) :
    ∃ a b : ℕ, 2 ^ a * 10 ^ b ≤ q ∧ M * (q - 2 ^ a * 10 ^ b) ≤ q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have : 0 < 2 * 10 ^ B := by positivity
    exact_mod_cast (show 0 < q by omega)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h := Real.log_two_lt_d9; linarith
  let x : ℝ := Real.log (q : ℝ) / Real.log 2
  rcases hnet (Int.fract x) (Int.fract_nonneg x) (Int.fract_lt_one x) with ⟨b, c₀, hbB, hlow, hhigh⟩
  let c : ℤ := ⌊x⌋ + c₀
  have hcx_low : x - 1 / (M : ℝ) ≤ (c : ℝ) + (b : ℝ) * (Real.log 5 / Real.log 2) := by
    simp only [c, Int.cast_add]; have := Int.floor_add_fract x; linarith
  have hcx_high : (c : ℝ) + (b : ℝ) * (Real.log 5 / Real.log 2) ≤ x := by
    simp only [c, Int.cast_add]; have := Int.floor_add_fract x; linarith
  have hexp_mul : Real.exp (((c : ℝ) + (b : ℝ) * (Real.log 5 / Real.log 2)) * Real.log 2) =
      (2 : ℝ) ^ c * (5 : ℝ) ^ b := by
    have h1 : ((c : ℝ) + (b : ℝ) * (Real.log 5 / Real.log 2)) * Real.log 2 =
        Real.log 2 * (c : ℝ) + Real.log 5 * (b : ℝ) := by
      field_simp [ne_of_gt hlog2]
    rw [h1, Real.exp_add, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5), Real.rpow_intCast, Real.rpow_natCast]
  have hexp_x : Real.exp (x * Real.log 2) = (q : ℝ) := by
    simp only [x, div_mul_cancel₀ _ (ne_of_gt hlog2)]
    exact Real.exp_log hq_pos
  have hupper : (2 : ℝ) ^ c * (5 : ℝ) ^ b ≤ (q : ℝ) := by
    rw [← hexp_mul, ← hexp_x]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcx_high (le_of_lt hlog2))
  have hlower : (q : ℝ) * Real.exp (-(Real.log 2 / (M : ℝ))) ≤ (2 : ℝ) ^ c * (5 : ℝ) ^ b := by
    rw [← hexp_mul, ← hexp_x, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right hcx_low (le_of_lt hlog2)
    linarith [show (x - 1 / (M : ℝ)) * Real.log 2 = x * Real.log 2 + -(Real.log 2 / (M : ℝ)) by ring]
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(Real.log 2 / (M : ℝ))) := by
    have h1 : -Real.log 2 ≤ -(Real.log 2 / (M : ℝ)) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      have : Real.log 2 / (M : ℝ) ≤ Real.log 2 := div_le_self (le_of_lt hlog2) hM1
      linarith
    calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
      _ ≤ Real.exp (-(Real.log 2 / (M : ℝ))) := Real.exp_le_exp.mpr h1
  have hcb_pow : ((2 : ℝ) ^ (b : ℤ)) ≤ (2 : ℝ) ^ c := by
    have h10 : ((10 ^ b : ℕ) : ℝ) ≤ (2 : ℝ) ^ c * (5 : ℝ) ^ b := by
      have h10B : ((10 ^ b : ℕ) : ℝ) ≤ ((10 ^ B : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) hbB
      have hq2 : ((10 ^ B : ℕ) : ℝ) ≤ (q : ℝ) * (1 / 2 : ℝ) := by
        have : ((2 * 10 ^ B : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        push_cast at this ⊢
        linarith
      have hq3 : (q : ℝ) * (1 / 2 : ℝ) ≤ (q : ℝ) * Real.exp (-(Real.log 2 / (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hhalf (le_of_lt hq_pos)
      linarith
    have h10eq : ((10 ^ b : ℕ) : ℝ) = (2 : ℝ) ^ (b : ℤ) * (5 : ℝ) ^ b := by
      rw [zpow_natCast, ← mul_pow]; norm_num
    rw [h10eq] at h10
    exact le_of_mul_le_mul_right h10 (by positivity)
  have hcb : (b : ℤ) ≤ c := by
    by_contra hlt
    push Not at hlt
    have : (2 : ℝ) ^ c < (2 : ℝ) ^ (b : ℤ) :=
      zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt
    linarith
  let a : ℕ := (c - b).toNat
  have ha_cast : (c : ℤ) = (a : ℤ) + (b : ℤ) := by omega
  have hg_real : ((2 ^ a * 10 ^ b : ℕ) : ℝ) = (2 : ℝ) ^ c * (5 : ℝ) ^ b := by
    rw [ha_cast, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
    push_cast
    rw [show (10 : ℝ) ^ b = (2 : ℝ) ^ b * (5 : ℝ) ^ b by rw [← mul_pow]; norm_num]
    ring
  have hg_le : 2 ^ a * 10 ^ b ≤ q := by
    exact_mod_cast (hg_real.symm ▸ hupper)
  have hexp_lb : 1 - 1 / (M : ℝ) ≤ Real.exp (-(Real.log 2 / (M : ℝ))) := by
    have hlin : -(Real.log 2 / (M : ℝ)) + 1 ≤ Real.exp (-(Real.log 2 / (M : ℝ))) :=
      Real.add_one_le_exp _
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hfrac : Real.log 2 / (M : ℝ) ≤ 1 / (M : ℝ) :=
      div_le_div_of_nonneg_right (le_of_lt hlog2_lt1) (le_of_lt hM_pos)
    linarith
  have hrem_real : (M : ℝ) * ((q - 2 ^ a * 10 ^ b : ℕ) : ℝ) ≤ (q : ℝ) := by
    rw [Nat.cast_sub hg_le, hg_real]
    have h1 : (q : ℝ) * (1 - 1 / (M : ℝ)) ≤ (2 : ℝ) ^ c * (5 : ℝ) ^ b :=
      le_trans (mul_le_mul_of_nonneg_left hexp_lb (le_of_lt hq_pos)) hlower
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have h2 : (q : ℝ) - (2 : ℝ) ^ c * (5 : ℝ) ^ b ≤ (q : ℝ) / (M : ℝ) := by
      have : (q : ℝ) * (1 - 1 / (M : ℝ)) = (q : ℝ) - (q : ℝ) / (M : ℝ) := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt hM_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at this
  exact ⟨a, b, hg_le, by exact_mod_cast hrem_real⟩

private theorem sparse_golay_sum {M : ℕ} (hM : 2 ≤ M) :
    ∃ C : ℕ, ∀ q : ℕ, 0 < q →
      ∃ gs : List ℕ, gs ≠ [] ∧ (∀ g ∈ gs, IsGolayLen g) ∧ gs.sum = q ∧
        M ^ (gs.length - C) ≤ q := by
  rcases kronecker_net_log2_five hM with ⟨B, hnet⟩
  refine ⟨2 * 10 ^ B + 1, fun q hq => ?_⟩
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hsmall : q < 2 * 10 ^ B
    · refine ⟨List.replicate q 1, ?_, ?_, ?_, ?_⟩
      · simp [Nat.ne_of_gt hq]
      · intro g hg
        rw [List.mem_replicate] at hg
        rw [hg.2]
        simpa using isGolayLen_pow_two_mul_pow_ten 0 0
      · simp
      · have hsub : (List.replicate q 1).length - (2 * 10 ^ B + 1) = 0 := by
          simp; omega
        rw [hsub, pow_zero]; omega
    · push Not at hsmall
      rcases greedy_golay_step hM hnet hsmall with ⟨a, b, hgle, hrem⟩
      let g : ℕ := 2 ^ a * 10 ^ b
      have hg_golay : IsGolayLen g := isGolayLen_pow_two_mul_pow_ten a b
      have hg_pos : 0 < g := by positivity
      by_cases heq : q - g = 0
      · refine ⟨[g], by simp, by simp [hg_golay], by simp; omega, ?_⟩
        have hsub : ([g].length) - (2 * 10 ^ B + 1) = 0 := by simp
        rw [hsub, pow_zero]; omega
      · have hrem_pos : 0 < q - g := by omega
        have hrem_lt : q - g < q := by omega
        rcases ih (q - g) hrem_lt hrem_pos with ⟨gs', _, hgol', hsum', hpow'⟩
        refine ⟨g :: gs', by simp, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hg_golay
          · exact hgol' x hx'
        · simp [hsum']; omega
        · simp only [List.length_cons]
          by_cases hlen : gs'.length < 2 * 10 ^ B + 1
          · have hsub : gs'.length + 1 - (2 * 10 ^ B + 1) = 0 := by omega
            rw [hsub, pow_zero]; omega
          · have hsub : gs'.length + 1 - (2 * 10 ^ B + 1) = (gs'.length - (2 * 10 ^ B + 1)) + 1 := by
              omega
            rw [hsub, pow_succ']
            exact le_trans (Nat.mul_le_mul_left M hpow') hrem

public theorem hadamard_gap_subpoly {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n ≤ m ∧ ((m - n : ℕ) : ℝ) ≤ (n : ℝ) ^ ε ∧ ExistsHadamard m := by
  let K : ℕ := max 5 (⌈8 / ε⌉.toNat + 1)
  have hK_ge5 : 5 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have h4K_lt : 4 / (K : ℝ) < ε / 2 := by
    have hK_gt : 8 / ε < (K : ℝ) := by
      have h1 : (⌈8 / ε⌉.toNat + 1 : ℕ) ≤ K := le_max_right _ _
      have h2 : (⌈8 / ε⌉ : ℝ) ≤ ((⌈8 / ε⌉.toNat : ℕ) : ℝ) := by
        have hnn : 0 ≤ ⌈8 / ε⌉ := Int.ceil_nonneg (by positivity)
        have : ((⌈8 / ε⌉.toNat : ℕ) : ℤ) = ⌈8 / ε⌉ := Int.toNat_of_nonneg hnn
        exact_mod_cast le_of_eq this.symm
      have h3 : 8 / ε ≤ (⌈8 / ε⌉ : ℝ) := Int.le_ceil _
      have h4 : ((⌈8 / ε⌉.toNat + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1
      push_cast at h4
      linarith
    rw [div_lt_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 2)]
    have := (div_lt_iff₀ hε).mp hK_gt
    linarith
  have hM_ge2 : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
  rcases sparse_golay_sum hM_ge2 with ⟨C, hsparse⟩
  let D : ℝ := ((2 ^ (4 * C + 3) : ℕ) : ℝ)
  have hD_pos : 0 < D := by positivity
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(ε / 2))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < ε / 2)).comp tendsto_natCast_atTop_atTop
  have hev_small : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-(ε / 2)) < 1 / (4 * D) := by
    have := htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * D)))
    exact this
  filter_upwards [eventually_ge_atTop 2, hev_small] with n hn hsmall
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let T : ℕ := ⌈D * (n : ℝ) ^ (4 / (K : ℝ))⌉.toNat
  have hT_pos : 1 ≤ T := by
    have h1 : 1 ≤ D * (n : ℝ) ^ (4 / (K : ℝ)) := by
      have hD1 : (1 : ℝ) ≤ D := by
        dsimp only [D]; exact_mod_cast Nat.one_le_pow (4 * C + 3) 2 (by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / (K : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
      nlinarith
    have hceil : (1 : ℤ) ≤ ⌈D * (n : ℝ) ^ (4 / (K : ℝ))⌉ :=
      Int.le_ceil_iff.mpr (by push_cast; linarith)
    omega
  let s : ℕ := Nat.clog 2 T
  have h2s_ge : T ≤ 2 ^ s := Nat.le_pow_clog (by omega) T
  have h2s_le : 2 ^ s ≤ 2 * T := by
    by_cases hT1 : T = 1
    · simp [s, hT1]
    · have hs_pos : 0 < s := by
        have : 1 < T := by omega
        exact Nat.clog_pos (by omega) this
      have hlt : 2 ^ (s - 1) < T := Nat.pow_pred_clog_lt_self 2 (by omega)
      have : 2 ^ s = 2 * 2 ^ (s - 1) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
      omega
  let q : ℕ := (n + 2 ^ s - 1) / 2 ^ s
  have h2s_pos : 0 < 2 ^ s := by positivity
  have hq_pos : 0 < q := by
    have : 2 ^ s ≤ n + 2 ^ s - 1 := by omega
    exact Nat.div_pos this h2s_pos
  have hq_le_n : q ≤ n := by
    have h1 : n + 2 ^ s - 1 ≤ 2 ^ s * n + (2 ^ s - 1) := by
      have : n ≤ 2 ^ s * n := Nat.le_mul_of_pos_left n h2s_pos
      omega
    calc q ≤ (2 ^ s * n + (2 ^ s - 1)) / 2 ^ s := Nat.div_le_div_right h1
      _ = n + (2 ^ s - 1) / 2 ^ s := by rw [Nat.mul_add_div h2s_pos]
      _ = n := by rw [Nat.div_eq_of_lt (by omega), add_zero]
  let m : ℕ := 2 ^ s * q
  have hm_ge : n ≤ m := by
    have hdiv := Nat.div_add_mod (n + 2 ^ s - 1) (2 ^ s)
    have hmod := Nat.mod_lt (n + 2 ^ s - 1) h2s_pos
    change 2 ^ s * q + (n + 2 ^ s - 1) % 2 ^ s = n + 2 ^ s - 1 at hdiv
    omega
  have hm_gap : m - n ≤ 2 ^ s := by
    have hdiv := Nat.div_add_mod (n + 2 ^ s - 1) (2 ^ s)
    change 2 ^ s * q + (n + 2 ^ s - 1) % 2 ^ s = n + 2 ^ s - 1 at hdiv
    omega
  rcases hsparse q hq_pos with ⟨gs, hne, hgol, hsum, hpow⟩
  have hHad_base : ExistsHadamard (2 ^ (4 * gs.length + 3) * q) := by
    simpa [hsum] using existsHadamard_of_golay_list gs hne hgol
  have hexp_le : 4 * gs.length + 3 ≤ s := by
    have h1 : ((2 ^ (4 * (gs.length - C)) : ℕ) : ℝ) ≤ (q : ℝ) ^ (4 / (K : ℝ)) := by
      have hpowK : ((2 ^ (4 * (gs.length - C)) : ℕ) : ℝ) ^ K ≤ ((q : ℝ) ^ 4) := by
        have hnat : (2 ^ (4 * (gs.length - C))) ^ K = ((2 ^ K) ^ (gs.length - C)) ^ 4 := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
        have hle : ((2 ^ K) ^ (gs.length - C)) ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hpow 4
        exact_mod_cast (hnat.symm ▸ hle)
      have hr : (q : ℝ) ^ (4 / (K : ℝ)) = ((q : ℝ) ^ 4) ^ (1 / (K : ℝ)) := by
        rw [← Real.rpow_natCast (q : ℝ) 4, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [hr]
      have hnn : (0 : ℝ) ≤ ((2 ^ (4 * (gs.length - C)) : ℕ) : ℝ) := by positivity
      calc ((2 ^ (4 * (gs.length - C)) : ℕ) : ℝ)
          = (((2 ^ (4 * (gs.length - C)) : ℕ) : ℝ) ^ (K : ℝ)) ^ (1 / (K : ℝ)) := by
            rw [← Real.rpow_mul hnn, mul_one_div_cancel (ne_of_gt hK_pos), Real.rpow_one]
        _ ≤ ((q : ℝ) ^ 4) ^ (1 / (K : ℝ)) := by
            rw [Real.rpow_natCast]
            exact Real.rpow_le_rpow (by positivity) hpowK (by positivity)
    have h2 : ((2 ^ (4 * gs.length + 3) : ℕ) : ℝ) ≤ D * (n : ℝ) ^ (4 / (K : ℝ)) := by
      have hle_w : 4 * gs.length + 3 ≤ (4 * C + 3) + 4 * (gs.length - C) := by omega
      have hpow_le : ((2 ^ (4 * gs.length + 3) : ℕ) : ℝ) ≤
          D * ((2 ^ (4 * (gs.length - C)) : ℕ) : ℝ) := by
        have : 2 ^ (4 * gs.length + 3) ≤ 2 ^ (4 * C + 3) * 2 ^ (4 * (gs.length - C)) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) hle_w
        dsimp only [D]
        exact_mod_cast this
      have hqn : (q : ℝ) ^ (4 / (K : ℝ)) ≤ (n : ℝ) ^ (4 / (K : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq_le_n) (by positivity)
      exact le_trans hpow_le (mul_le_mul_of_nonneg_left (le_trans h1 hqn) (le_of_lt hD_pos))
    have h3 : 2 ^ (4 * gs.length + 3) ≤ T := by
      have hceil : ((2 ^ (4 * gs.length + 3) : ℕ) : ℤ) ≤ ⌈D * (n : ℝ) ^ (4 / (K : ℝ))⌉ := by
        rw [Int.le_ceil_iff]
        have : ((2 ^ (4 * gs.length + 3) : ℕ) : ℝ) - 1 < D * (n : ℝ) ^ (4 / (K : ℝ)) := by linarith
        exact_mod_cast this
      omega
    have h4 : 2 ^ (4 * gs.length + 3) ≤ 2 ^ s := le_trans h3 h2s_ge
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h4
  have hHad_m : ExistsHadamard m := by
    have hm_eq : m = 2 ^ (s - (4 * gs.length + 3)) * (2 ^ (4 * gs.length + 3) * q) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hexp_le]
    rw [hm_eq]
    exact existsHadamard_mul (existsHadamard_pow_two _) hHad_base
  have hgap_real : ((m - n : ℕ) : ℝ) ≤ (n : ℝ) ^ ε := by
    have hT_ub : (T : ℝ) ≤ D * (n : ℝ) ^ (4 / (K : ℝ)) + 1 := by
      have hnn : 0 ≤ ⌈D * (n : ℝ) ^ (4 / (K : ℝ))⌉ := Int.ceil_nonneg (by positivity)
      have hcast : (T : ℝ) = (⌈D * (n : ℝ) ^ (4 / (K : ℝ))⌉ : ℝ) := by
        have : (T : ℤ) = ⌈D * (n : ℝ) ^ (4 / (K : ℝ))⌉ := Int.toNat_of_nonneg hnn
        exact_mod_cast this
      rw [hcast]
      exact le_of_lt (Int.ceil_lt_add_one _)
    have h1 : (1 : ℝ) ≤ D * (n : ℝ) ^ (4 / (K : ℝ)) := by
      have hD1 : (1 : ℝ) ≤ D := by
        dsimp only [D]; exact_mod_cast Nat.one_le_pow (4 * C + 3) 2 (by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (4 / (K : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
      nlinarith
    have h2 : ((m - n : ℕ) : ℝ) ≤ 4 * D * (n : ℝ) ^ (4 / (K : ℝ)) := by
      have hm1 : ((m - n : ℕ) : ℝ) ≤ (2 ^ s : ℝ) := by exact_mod_cast hm_gap
      have hm2 : (2 ^ s : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast h2s_le
      linarith
    have h3 : (n : ℝ) ^ (4 / (K : ℝ)) ≤ (n : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (le_of_lt h4K_lt)
    have h4 : 4 * D * (n : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ ε := by
      have hne : (n : ℝ) ^ (-(ε / 2)) * (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hmul := mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos hn_pos ε)
      rw [hne] at hmul
      have h4D : (0 : ℝ) < 4 * D := by positivity
      have := mul_lt_mul_of_pos_left hmul h4D
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt h4D), one_mul] at this
      exact le_of_lt this
    exact le_trans h2 (le_trans (mul_le_mul_of_nonneg_left h3 (by positivity)) h4)
  exact ⟨m, hm_ge, hgap_real, hHad_m⟩

end ApproxHadamard.HadamardGaps
