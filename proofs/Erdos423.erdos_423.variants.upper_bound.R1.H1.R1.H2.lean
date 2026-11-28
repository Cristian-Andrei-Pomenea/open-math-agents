import OMAReductions.R_Erdos423_erdos_423_variants_upper_bound_R1_H1_R1
import Mathlib

open Filter

-- The floor of m / 2 is between m / 3 and m once m >= 2.
-- The two signs of the real exponent require opposite monotonicity rules.

theorem OMA.solution : OMA.R_Erdos423_erdos_423_variants_upper_bound_R1_H1_R1.H2 := by
  intro b d hbd r hbound
  obtain ⟨C, hC, hCev⟩ := hbound
  obtain ⟨K, hK⟩ := eventually_atTop.1 hCev
  refine ⟨C * (3 : ℝ) ^ max r 0,
    mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  apply eventually_atTop.2
  refine ⟨2 * K + 2, fun m hm => ?_⟩
  let k : ℕ := m / 2
  have hk : K ≤ k := by dsimp [k]; omega
  have hkpos : 0 < k := by dsimp [k]; omega
  have hkm : k ≤ m := by dsimp [k]; omega
  have hm3 : m ≤ 3 * k := by dsimp [k]; omega
  have hkposR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hkmR : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hm3R : (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hm3
  have hbdR : (b k : ℝ) ≤ (d m : ℝ) := by
    exact_mod_cast (hbd m)
  have hpow : (k : ℝ) ^ r ≤ C * (b k : ℝ) := hK k hk
  by_cases hr : 0 ≤ r
  · rw [max_eq_left hr]
    calc
      (m : ℝ) ^ r ≤ (3 * (k : ℝ)) ^ r :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hm3R hr
      _ = (3 : ℝ) ^ r * (k : ℝ) ^ r :=
        Real.mul_rpow (by norm_num) hkposR.le
      _ ≤ (3 : ℝ) ^ r * (C * (b k : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (C * (3 : ℝ) ^ r) * (b k : ℝ) := by ring
      _ ≤ (C * (3 : ℝ) ^ r) * (d m : ℝ) :=
        mul_le_mul_of_nonneg_left hbdR (by positivity)
  · have hr' : r ≤ 0 := le_of_lt (lt_of_not_ge hr)
    rw [max_eq_right hr', Real.rpow_zero, mul_one]
    calc
      (m : ℝ) ^ r ≤ (k : ℝ) ^ r :=
        Real.rpow_le_rpow_of_nonpos hkposR hkmR hr'
      _ ≤ C * (b k : ℝ) := hpow
      _ ≤ C * (d m : ℝ) := mul_le_mul_of_nonneg_left hbdR hC.le
