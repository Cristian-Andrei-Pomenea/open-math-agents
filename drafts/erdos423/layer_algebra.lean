import Mathlib

namespace Erdos423Draft

-- Proposition 6.1: raise the two layer inequalities to integer powers.
-- x is the multiplicity threshold; X is the number of differences
-- in the layer. The left hand side equals (x^(12/5)*X)^45.
theorem self_layer_algebra
    (x X N D C K : ℝ)
    (hx : 0 ≤ x) (hX : 0 ≤ X) (hN : 0 ≤ N)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (h₁ : x^3 * X ≤ C * N^3)
    (h₂ : x^30 * X^19 ≤ K * N^36 * D^4) :
    x^108 * X^45 ≤ C^26 * K * N^114 * D^4 := by
  have hp :
      (x^3 * X)^26 ≤ (C * N^3)^26 :=
    pow_le_pow_left₀ (by positivity) h₁ 26
  calc
    x^108 * X^45 = (x^3 * X)^26 * (x^30 * X^19) := by ring
    _ ≤ (C * N^3)^26 * (K * N^36 * D^4) :=
      mul_le_mul hp h₂ (by positivity) (by positivity)
    _ = _ := by ring

-- Equation (6.10) raised to the sixth power, followed by the
-- third-moment estimate raised to the eighth power.
-- No fractional powers or division are needed in this calculation.
theorem mixed_layer_algebra
    (x X N D F C K : ℝ)
    (hx : 0 ≤ x) (hX : 0 ≤ X) (hN : 0 < N)
    (hD : 0 ≤ D) (hF : 0 ≤ F) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (h₁ : x^3 * X ≤ C * N * D^2)
    (h₂ : N^8 * (x^30 * X^19) ≤ K * D^33 * F^5) :
    (x^2 * X)^27 ≤ C^8 * K * D^49 * F^5 := by
  have hp :
      (x^3 * X)^8 ≤ (C * N * D^2)^8 :=
    pow_le_pow_left₀ (by positivity) h₁ 8
  have h :
      N^8 * (x^2 * X)^27 ≤
        N^8 * (C^8 * K * D^49 * F^5) := by
    calc
      N^8 * (x^2 * X)^27 =
        (x^3 * X)^8 * (N^8 * (x^30 * X^19)) := by ring
      _ ≤ (C * N * D^2)^8 * (K * D^33 * F^5) :=
        mul_le_mul hp h₂ (by positivity) (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_left h (pow_pos hN 8)

-- Combine the two final estimates, eliminating the 12/5 moment.
theorem upper_energy_algebra
    (E F D N C K : ℝ)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hD : 0 ≤ D)
    (hN : 0 ≤ N) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (h₁ : E^27 ≤ C * D^49 * F^5)
    (h₂ : F^45 ≤ K * N^114 * D^4) :
    E^243 ≤ C^9 * K * D^445 * N^114 := by
  calc
    E^243 = (E^27)^9 := by ring
    _ ≤ (C * D^49 * F^5)^9 :=
      pow_le_pow_left₀ (by positivity) h₁ 9
    _ = (C^9 * D^441) * F^45 := by ring
    _ ≤ (C^9 * D^441) * (K * N^114 * D^4) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

end Erdos423Draft
