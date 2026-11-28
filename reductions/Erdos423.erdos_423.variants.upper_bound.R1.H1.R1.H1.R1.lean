import OMAReductions.R_Erdos423_erdos_423_variants_upper_bound_R1_H1_R1
import Mathlib

open Filter

namespace OMA.R_Erdos423_erdos_423_variants_upper_bound_R1_H1_R1_H1_R1

-- The two inequalities follow from Cushman, arXiv:2512.13849v2,
-- Section 6, after absorbing logarithmic factors into k ^ δ.
-- We count positive differences rather than signed differences.
-- For k >= 1 the signed difference count is 2*d(k)+1 <= 3*d(k).

private theorem energy_exponent
    (N D E C₁ C₂ δ η : ℝ)
    (hN : 0 < N) (hD : 0 ≤ D)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hδ : 244 * δ = 688 * η)
    (hlower : N ^ (5 - δ) ≤ C₁ * D * E)
    (hupper : E ^ (243 : ℕ) ≤
      C₂ * D ^ (445 : ℕ) * N ^ (114 + δ)) :
    N ^ ((1101 : ℝ) / 688 - η) ≤
      (C₁ ^ (243 : ℕ) * C₂) ^ ((1 : ℝ) / 688) * D := by
  have hh :
      N ^ ((5 - δ) * ((243 : ℕ) : ℝ)) ≤
        (C₁ ^ (243 : ℕ) * C₂ * D ^ (688 : ℕ)) *
          N ^ (114 + δ) := by
    rw [Real.rpow_mul_natCast hN.le]
    calc
      (N ^ (5 - δ)) ^ (243 : ℕ) ≤ (C₁ * D * E) ^ (243 : ℕ) :=
        pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) hlower 243
      _ = (C₁ ^ (243 : ℕ) * D ^ (243 : ℕ)) * E ^ (243 : ℕ) := by ring
      _ ≤ (C₁ ^ (243 : ℕ) * D ^ (243 : ℕ)) *
          (C₂ * D ^ (445 : ℕ) * N ^ (114 + δ)) :=
        mul_le_mul_of_nonneg_left hupper (by positivity)
      _ = _ := by ring
  have hsplit :
      N ^ ((5 - δ) * ((243 : ℕ) : ℝ)) =
        N ^ ((1101 : ℝ) - 244 * δ) * N ^ (114 + δ) := by
    rw [← Real.rpow_add hN]
    congr 1
    push_cast
    ring
  rw [hsplit] at hh
  have hcancel :
      N ^ ((1101 : ℝ) - 244 * δ) ≤
        C₁ ^ (243 : ℕ) * C₂ * D ^ (688 : ℕ) :=
    le_of_mul_le_mul_right hh (Real.rpow_pos_of_pos hN _)
  have hroot := Real.rpow_le_rpow
    (Real.rpow_nonneg hN.le _) hcancel
    (show (0 : ℝ) ≤ 1 / 688 by norm_num)
  have hleft :
      (N ^ ((1101 : ℝ) - 244 * δ)) ^ ((1 : ℝ) / 688) =
        N ^ ((1101 : ℝ) / 688 - η) := by
    rw [← Real.rpow_mul hN.le]
    congr 1
    linarith
  have hright :
      (D ^ (688 : ℕ)) ^ ((1 : ℝ) / 688) = D := by
    rw [← Real.rpow_natCast_mul hD 688]
    norm_num
  rw [hleft, Real.mul_rpow (by positivity) (pow_nonneg hD _), hright] at hroot
  exact hroot

-- Lower bound for the mixed energy with the popular difference set.
def H1 : Prop :=
  ∀ p : ℕ → ℕ, StrictMono p →
    StrictMono (fun k => p (k + 1) - p k) →
    ∀ δ : ℝ, 0 < δ →
    let d : ℕ → ℝ := fun k =>
      (({s : ℕ | ∃ i j : ℕ,
        i < j ∧ j ≤ k ∧ s = p j - p i}).ncard : ℝ)
    let e : ℕ → ℝ := fun k =>
      let A : Finset ℤ := (Finset.range (k + 1)).image (fun i => (p i : ℤ))
      let D := (A.product A).image (fun z => z.1 - z.2)
      let P := D.filter (fun x =>
        A.card ^ 2 ≤ 11 * D.card *
          ((A.product A).filter (fun z => z.1 - z.2 = x)).card)
      (((A.product P).product (A.product P)).filter
        (fun z => z.1.1 - z.1.2 = z.2.1 - z.2.2)).card
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      (k : ℝ) ^ (5 - δ) ≤ C * d k * e k

-- Upper bound for the same mixed energy, combining the two upper
-- estimates in Section 6, with integer powers.
def H2 : Prop :=
  ∀ p : ℕ → ℕ, StrictMono p →
    StrictMono (fun k => p (k + 1) - p k) →
    ∀ δ : ℝ, 0 < δ →
    let d : ℕ → ℝ := fun k =>
      (({s : ℕ | ∃ i j : ℕ,
        i < j ∧ j ≤ k ∧ s = p j - p i}).ncard : ℝ)
    let e : ℕ → ℝ := fun k =>
      let A : Finset ℤ := (Finset.range (k + 1)).image (fun i => (p i : ℤ))
      let D := (A.product A).image (fun z => z.1 - z.2)
      let P := D.filter (fun x =>
        A.card ^ 2 ≤ 11 * D.card *
          ((A.product A).filter (fun z => z.1 - z.2 = x)).card)
      (((A.product P).product (A.product P)).filter
        (fun z => z.1.1 - z.1.2 = z.2.1 - z.2.2)).card
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      (e k) ^ (243 : ℕ) ≤ C * (d k) ^ (445 : ℕ) * (k : ℝ) ^ (114 + δ)

theorem main : H1 → H2 →
    OMA.R_Erdos423_erdos_423_variants_upper_bound_R1_H1_R1.H1 := by
  intro hlower hupper p hp hc η hη
  let δ : ℝ := 688 * η / 244
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδeq : 244 * δ = 688 * η := by dsimp [δ]; ring
  let d : ℕ → ℝ := fun k =>
    (({s : ℕ | ∃ i j : ℕ,
      i < j ∧ j ≤ k ∧ s = p j - p i}).ncard : ℝ)
  let e : ℕ → ℝ := fun k =>
    let A : Finset ℤ := (Finset.range (k + 1)).image (fun i => (p i : ℤ))
    let D := (A.product A).image (fun z => z.1 - z.2)
    let P := D.filter (fun x =>
      A.card ^ 2 ≤ 11 * D.card *
        ((A.product A).filter (fun z => z.1 - z.2 = x)).card)
    (((A.product P).product (A.product P)).filter
      (fun z => z.1.1 - z.1.2 = z.2.1 - z.2.2)).card
  obtain ⟨C₁, hC₁, he₁⟩ := hlower p hp hc δ hδpos
  obtain ⟨C₂, hC₂, he₂⟩ := hupper p hp hc δ hδpos
  change ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (5 - δ) ≤ C₁ * d k * e k at he₁
  change ∀ᶠ k : ℕ in atTop,
    (e k) ^ (243 : ℕ) ≤ C₂ * (d k) ^ (445 : ℕ) * (k : ℝ) ^ (114 + δ) at he₂
  refine ⟨(C₁ ^ (243 : ℕ) * C₂) ^ ((1 : ℝ) / 688),
    Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  filter_upwards [he₁, he₂, eventually_ge_atTop (1 : ℕ)] with k h₁ h₂ hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hd : 0 ≤ d k := by dsimp [d]; positivity
  exact energy_exponent (k : ℝ) (d k) (e k) C₁ C₂ δ η
    hkpos hd hC₁ hC₂ hδeq h₁ h₂

end OMA.R_Erdos423_erdos_423_variants_upper_bound_R1_H1_R1_H1_R1
