import Mathlib

open Finset BigOperators

namespace Erdos423Draft

-- Interpolation between the first and third moments, with exponent 3/2.
theorem moment_three_halves {α : Type*} (S : Finset α)
    (r : α → ℝ) (hr : ∀ i ∈ S, 0 ≤ r i) :
    (∑ i ∈ S, (r i) ^ ((3 : ℝ) / 2)) ≤
      (∑ i ∈ S, r i) ^ ((3 : ℝ) / 4) *
        (∑ i ∈ S, (r i) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) := by
  have hc : Real.HolderConjugate (4 / 3) 4 := by
    apply (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).2
    norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S
    (f := fun i => (r i) ^ ((3 : ℝ) / 4))
    (g := fun i => (r i) ^ ((3 : ℝ) / 4)) hc
    (fun i hi => Real.rpow_nonneg (hr i hi) _)
    (fun i hi => Real.rpow_nonneg (hr i hi) _)
  have hleft :
      (∑ i ∈ S, (r i) ^ ((3 : ℝ) / 4) * (r i) ^ ((3 : ℝ) / 4)) =
        ∑ i ∈ S, (r i) ^ ((3 : ℝ) / 2) := by
    apply sum_congr rfl
    intro i hi
    rw [← Real.rpow_add_of_nonneg (hr i hi) (by norm_num) (by norm_num)]
    norm_num
  have hfirst :
      (∑ i ∈ S, ((r i) ^ ((3 : ℝ) / 4)) ^ ((4 : ℝ) / 3)) =
        ∑ i ∈ S, r i := by
    apply sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hr i hi)]
    norm_num
  have hthird :
      (∑ i ∈ S, ((r i) ^ ((3 : ℝ) / 4)) ^ (4 : ℝ)) =
        ∑ i ∈ S, (r i) ^ (3 : ℕ) := by
    apply sum_congr rfl
    intro i hi
    rw [← Real.rpow_mul (hr i hi)]
    norm_num [Real.rpow_ofNat]
  change (∑ i ∈ S, (r i) ^ ((3 : ℝ) / 4) * (r i) ^ ((3 : ℝ) / 4)) ≤
      (∑ i ∈ S, ((r i) ^ ((3 : ℝ) / 4)) ^ ((4 : ℝ) / 3)) ^
        (1 / ((4 : ℝ) / 3)) *
      (∑ i ∈ S, ((r i) ^ ((3 : ℝ) / 4)) ^ (4 : ℝ)) ^
        (1 / (4 : ℝ)) at h
  rw [hleft, hfirst, hthird] at h
  norm_num at h
  exact h

-- Finite convexity substitutes for repeated applications of Minkowski.
-- It incurs a factor |J|^(p-1), which is harmless for dyadic partitions.
theorem sum_layers_moment {α β : Type*}
    (S : Finset α) (J : Finset β) (f : β → α → ℝ)
    (p : ℝ) (hp : 1 ≤ p)
    (hf : ∀ j ∈ J, ∀ i ∈ S, 0 ≤ f j i) :
    (∑ i ∈ S, (∑ j ∈ J, f j i) ^ p) ≤
      (J.card : ℝ) ^ (p - 1) *
        ∑ j ∈ J, ∑ i ∈ S, (f j i) ^ p := by
  calc
    _ ≤ ∑ i ∈ S, (J.card : ℝ) ^ (p - 1) *
          ∑ j ∈ J, (f j i) ^ p := by
      apply sum_le_sum
      intro i hi
      exact Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg J
        (f := fun j => f j i) hp (fun j hj => hf j hj i hi)
    _ = _ := by
      rw [← mul_sum, sum_comm]

-- A uniform moment bound on every layer now gives a bound for their sum.
theorem sum_layers_of_bound {α β : Type*}
    (S : Finset α) (J : Finset β) (f : β → α → ℝ)
    (p K : ℝ) (hp : 1 ≤ p)
    (hf : ∀ j ∈ J, ∀ i ∈ S, 0 ≤ f j i)
    (hK : ∀ j ∈ J, (∑ i ∈ S, (f j i) ^ p) ≤ K) :
    (∑ i ∈ S, (∑ j ∈ J, f j i) ^ p) ≤
      (J.card : ℝ) ^ (p - 1) * ((J.card : ℝ) * K) := by
  refine (sum_layers_moment S J f p hp hf).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _j ∈ J, K := sum_le_sum hK
    _ = _ := by simp

end Erdos423Draft
