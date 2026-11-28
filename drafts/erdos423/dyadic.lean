import Mathlib

open Finset BigOperators

namespace Erdos423Draft

-- A common dyadic partition inequality for all positive real moments,
-- including weighted moments. The multiplicities are positive on S.
theorem dyadic_weighted {α : Type*} [DecidableEq α]
    (S : Finset α) (r : α → ℕ) (w : α → ℝ)
    (M : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hw : ∀ x ∈ S, 0 ≤ w x)
    (hr : ∀ x ∈ S, 0 < r x ∧ r x ≤ M) :
    (∑ x ∈ S, (r x : ℝ) ^ s * w x) ≤
      (2 : ℝ) ^ s *
        ∑ j ∈ range (Nat.log 2 M + 1),
          ((2 : ℝ) ^ j) ^ s *
            ∑ x ∈ S.filter (fun x => Nat.log 2 (r x) = j), w x := by
  let J := range (Nat.log 2 M + 1)
  have hmap : ∀ x ∈ S, Nat.log 2 (r x) ∈ J := by
    intro x hx
    apply mem_range.mpr
    have hh := Nat.log_mono_right (b := 2) (hr x hx).2
    omega
  calc
    (∑ x ∈ S, (r x : ℝ) ^ s * w x) =
        ∑ j ∈ J, ∑ x ∈ S.filter (fun x => Nat.log 2 (r x) = j),
          (r x : ℝ) ^ s * w x :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ j ∈ J, (2 : ℝ) ^ s *
        (((2 : ℝ) ^ j) ^ s *
          ∑ x ∈ S.filter (fun x => Nat.log 2 (r x) = j), w x) := by
      apply sum_le_sum
      intro j hj
      rw [← mul_assoc, mul_sum]
      apply sum_le_sum
      intro x hx
      obtain ⟨hxS, hxj⟩ := mem_filter.mp hx
      have hlt : r x < 2 ^ (j + 1) := by
        have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) (r x)
        simpa [hxj, Nat.succ_eq_add_one] using h
      have hle : (r x : ℝ) ≤ (2 : ℝ) * (2 : ℝ) ^ j := by
        rw [← pow_succ']
        exact_mod_cast hlt.le
      have hp := Real.rpow_le_rpow (Nat.cast_nonneg (r x)) hle hs
      rw [Real.mul_rpow (by norm_num) (by positivity)] at hp
      exact mul_le_mul_of_nonneg_right hp (hw x hxS)
    _ = _ := by rw [mul_sum]

-- The layer bound can be summed without an explicit pigeonhole witness.
theorem dyadic_weighted_of_layer_bound {α : Type*} [DecidableEq α]
    (S : Finset α) (r : α → ℕ) (w : α → ℝ)
    (M : ℕ) (s K : ℝ) (hs : 0 ≤ s)
    (hw : ∀ x ∈ S, 0 ≤ w x)
    (hr : ∀ x ∈ S, 0 < r x ∧ r x ≤ M)
    (hK : ∀ j ∈ range (Nat.log 2 M + 1),
      ((2 : ℝ) ^ j) ^ s *
        (∑ x ∈ S.filter (fun x => Nat.log 2 (r x) = j), w x) ≤ K) :
    (∑ x ∈ S, (r x : ℝ) ^ s * w x) ≤
      (2 : ℝ) ^ s * ((Nat.log 2 M + 1 : ℕ) : ℝ) * K := by
  refine (dyadic_weighted S r w M s hs hw hr).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _j ∈ range (Nat.log 2 M + 1), K := sum_le_sum hK
    _ = _ := by simp

-- Every log fiber sits inside the corresponding multiplicity tail.
theorem layer_subset_tail {α : Type*} [DecidableEq α]
    (S : Finset α) (r : α → ℕ) (j : ℕ)
    (hr : ∀ x ∈ S, 0 < r x) :
    S.filter (fun x => Nat.log 2 (r x) = j) ⊆
      S.filter (fun x => 2 ^ j ≤ r x) := by
  intro x hx
  obtain ⟨hxS, hxj⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hxS, ?_⟩
  have hh := Nat.pow_log_le_self 2 (Nat.ne_of_gt (hr x hxS))
  simpa [hxj] using hh

-- A cubic weak-tail bound implies a third-moment estimate.
-- This is the finite dyadic part of the Szemeredi-Trotter corollary.
theorem third_moment_of_tail {α : Type*} [DecidableEq α]
    (S : Finset α) (r : α → ℕ) (M : ℕ) (K : ℝ)
    (hr : ∀ x ∈ S, 0 < r x ∧ r x ≤ M)
    (hK : ∀ t : ℕ, 0 < t →
      (t : ℝ) ^ (3 : ℕ) *
        ((S.filter (fun x => t ≤ r x)).card : ℝ) ≤ K) :
    (∑ x ∈ S, (r x : ℝ) ^ (3 : ℕ)) ≤
      8 * ((Nat.log 2 M + 1 : ℕ) : ℝ) * K := by
  have hb (j : ℕ) (_hj : j ∈ range (Nat.log 2 M + 1)) :
      ((2 : ℝ) ^ j) ^ (3 : ℝ) *
        (∑ _x ∈ S.filter (fun x => Nat.log 2 (r x) = j), (1 : ℝ)) ≤ K := by
    have hc : (S.filter (fun x => Nat.log 2 (r x) = j)).card ≤
        (S.filter (fun x => 2 ^ j ≤ r x)).card :=
      card_le_card (layer_subset_tail S r j (fun x hx => (hr x hx).1))
    have hcR :
        ((S.filter (fun x => Nat.log 2 (r x) = j)).card : ℝ) ≤
        ((S.filter (fun x => 2 ^ j ≤ r x)).card : ℝ) := by
      exact_mod_cast hc
    have ht := hK (2 ^ j) (by positivity)
    simp only [Nat.cast_pow, Nat.cast_ofNat] at ht
    simp only [Real.rpow_ofNat, sum_const, nsmul_eq_mul, mul_one]
    exact (mul_le_mul_of_nonneg_left hcR (by positivity)).trans ht
  have h := dyadic_weighted_of_layer_bound S r (fun _ => (1 : ℝ))
    M 3 K (by norm_num) (fun _ _ => by norm_num) hr hb
  norm_num [Real.rpow_ofNat] at h
  simpa using h

end Erdos423Draft
