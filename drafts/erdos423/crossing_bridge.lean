import Mathlib

namespace Erdos423Draft

-- Arithmetic adapter to the crossing-lemma estimate in HongJin HE's
-- erdos-lean, ErdosLean/Erdos956Upper/Parts/CrossingLemma.lean.
-- This is an independently written adapter, not a port of that file.
-- The geometric assumptions must still be discharged by the drawing.
-- V is the point count, L the curve count, e the edge count.
theorem crossing_estimate_to_cubic
    (V L e : ℝ) (hV : 0 < V) (hL : 0 ≤ L)
    (he : 0 ≤ e)
    (hc : ∀ p : ℝ, 0 < p → p ≤ 1 / 4 →
      e ≤ 8 * V / p + p ^ 2 * L ^ 2) :
    e ≤ 64 * V ∨ e ^ 3 ≤ 512 * V ^ 2 * L ^ 2 := by
  by_cases hs : e ≤ 64 * V
  · exact Or.inl hs
  · right
    have hep : 0 < e := by linarith
    let p : ℝ := 16 * V / e
    have hp : 0 < p := by dsimp [p]; positivity
    have hpq : p ≤ 1 / 4 := by
      dsimp [p]
      apply (div_le_iff₀ hep).2
      linarith
    have h := hc p hp hpq
    have hfirst : 8 * V / p = e / 2 := by
      dsimp [p]
      field_simp [ne_of_gt hV, ne_of_gt hep] <;> ring
    rw [hfirst] at h
    have hhalf : e / 2 ≤ p ^ 2 * L ^ 2 := by linarith
    have hm := mul_le_mul_of_nonneg_right hhalf
      (show 0 ≤ 2 * e ^ 2 by positivity)
    have hl : (e / 2) * (2 * e ^ 2) = e ^ 3 := by ring
    have hr : (p ^ 2 * L ^ 2) * (2 * e ^ 2) =
        512 * V ^ 2 * L ^ 2 := by
      dsimp [p]
      field_simp [ne_of_gt hep] <;> ring
    rw [hl, hr] at hm
    exact hm

-- Specialization to the translated-curve construction, without any
-- further analytic inequalities. For rich differences of multiplicity k,
-- N = |A|, b = |B|, q = |rich differences|.
theorem crossing_estimate_to_rich_tail
    (N b k q V L e : ℝ)
    (hN : 0 < N) (hb : 0 ≤ b) (hk : 2 ≤ k)
    (hkN : k ≤ N) (hkb : k ≤ b) (hq : 0 < q)
    (hV : 0 < V) (hL : 0 ≤ L) (he : 0 ≤ e)
    (hVb : V ≤ 2 * N * b) (hLq : L ≤ N * q)
    (hI : N * k * q ≤ L + e)
    (hc : ∀ p : ℝ, 0 < p → p ≤ 1 / 4 →
      e ≤ 8 * V / p + p ^ 2 * L ^ 2) :
    k ^ 3 * q ≤ 16384 * N * b ^ 2 := by
  have hk0 : 0 ≤ k := by linarith
  have h2 : 2 * (N * q) ≤ N * k * q := by
    calc
      _ = N * 2 * q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk hN.le) hq.le
  have hE : N * k * q ≤ 2 * e := by linarith
  rcases crossing_estimate_to_cubic V L e hV hL he hc with hs | hl
  · have hm : N * (k * q) ≤ N * (256 * b) := by
      calc
        _ = N * k * q := by ring
        _ ≤ 2 * e := hE
        _ ≤ 128 * V := by linarith
        _ ≤ 128 * (2 * N * b) :=
          mul_le_mul_of_nonneg_left hVb (by norm_num)
        _ = _ := by ring
    have hm' := le_of_mul_le_mul_left hm hN
    have hkk : k * k ≤ N * b :=
      mul_le_mul hkN hkb hk0 hN.le
    calc
      k ^ 3 * q = (k * k) * (k * q) := by ring
      _ ≤ (N * b) * (256 * b) :=
        mul_le_mul hkk hm' (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hN.le (sq_nonneg b)]
  · have hv := pow_le_pow_left₀ hV.le hVb 2
    have hq' := pow_le_pow_left₀ hL hLq 2
    have hcross : e ^ 3 ≤ 2048 * N ^ 4 * b ^ 2 * q ^ 2 := by
      calc
        _ ≤ 512 * V ^ 2 * L ^ 2 := hl
        _ = 512 * (V ^ 2 * L ^ 2) := by ring
        _ ≤ 512 * ((2 * N * b) ^ 2 * (N * q) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hv hq' (by positivity) (by positivity))
            (by norm_num)
        _ = _ := by ring
    have hp := pow_le_pow_left₀
      (show 0 ≤ N * k * q by positivity) hE 3
    have hc' : (N ^ 3 * q ^ 2) * (k ^ 3 * q) ≤
        (N ^ 3 * q ^ 2) * (16384 * N * b ^ 2) := by
      calc
        _ = (N * k * q) ^ 3 := by ring
        _ ≤ (2 * e) ^ 3 := hp
        _ = 8 * e ^ 3 := by ring
        _ ≤ 8 * (2048 * N ^ 4 * b ^ 2 * q ^ 2) :=
          mul_le_mul_of_nonneg_left hcross (by norm_num)
        _ = _ := by ring
    exact le_of_mul_le_mul_left hc' (by positivity)

end Erdos423Draft
