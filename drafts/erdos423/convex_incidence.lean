import Mathlib

open Finset BigOperators

namespace Erdos423Draft

-- Strict convexity gives strict monotonicity of every fixed-length
-- increment, not only the successive differences.
theorem convex_increment (p : ℕ → ℤ)
    (hp : StrictMono (fun i => p (i + 1) - p i))
    {d : ℕ} (hd : 0 < d) :
    StrictMono (fun i => p (i + d) - p i) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h := hp (show i < i + d by omega)
  change p (i + 1) - p i < p (i + d + 1) - p (i + d) at h
  change p (i + d) - p i < p (i + 1 + d) - p (i + 1)
  rw [show i + 1 + d = i + d + 1 by omega]
  omega

-- Two translates with distinct horizontal shifts can agree at at most
-- one common integer abscissa.
theorem shifted_intersection (p : ℕ → ℤ)
    (hp : StrictMono (fun i => p (i + 1) - p i))
    {s t x y : ℕ} (hst : s < t) (hx : t ≤ x) (hxy : x < y)
    (u v : ℤ)
    (h₁ : p (x - s) - u = p (x - t) - v)
    (h₂ : p (y - s) - u = p (y - t) - v) : False := by
  have hd : 0 < t - s := by omega
  have hm := convex_increment p hp hd
    (show x - t < y - t by omega)
  change p (x - t + (t - s)) - p (x - t) <
    p (y - t + (t - s)) - p (y - t) at hm
  rw [show x - t + (t - s) = x - s by omega,
      show y - t + (t - s) = y - s by omega] at hm
  omega

-- Discrete point sets on the translates. This is only the integer
-- intersection property, not the continuous crossing lemma.
theorem translate_card_inter (p : ℕ → ℤ) (N : ℕ)
    (hp : StrictMono (fun i => p (i + 1) - p i))
    (s t : ℕ) (u v : ℤ) (hne : (s, u) ≠ (t, v)) :
    (((range N).image (fun i => (i + s, p i - u))) ∩
      ((range N).image (fun i => (i + t, p i - v)))).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha₁, ha₂⟩ := mem_inter.mp ha
  obtain ⟨hb₁, hb₂⟩ := mem_inter.mp hb
  obtain ⟨i, _, hi⟩ := mem_image.mp ha₁
  obtain ⟨j, _, hj⟩ := mem_image.mp ha₂
  obtain ⟨k, _, hk⟩ := mem_image.mp hb₁
  obtain ⟨l, _, hl⟩ := mem_image.mp hb₂
  have hi₁ : i + s = a.1 := congrArg Prod.fst hi
  have hj₁ : j + t = a.1 := congrArg Prod.fst hj
  have hk₁ : k + s = b.1 := congrArg Prod.fst hk
  have hl₁ : l + t = b.1 := congrArg Prod.fst hl
  have hi₂ : p i - u = a.2 := congrArg Prod.snd hi
  have hj₂ : p j - v = a.2 := congrArg Prod.snd hj
  have hk₂ : p k - u = b.2 := congrArg Prod.snd hk
  have hl₂ : p l - v = b.2 := congrArg Prod.snd hl
  have hae : p (a.1 - s) - u = p (a.1 - t) - v := by
    rw [show a.1 - s = i by omega, show a.1 - t = j by omega]
    omega
  have hbe : p (b.1 - s) - u = p (b.1 - t) - v := by
    rw [show b.1 - s = k by omega, show b.1 - t = l by omega]
    omega
  by_cases he : s = t
  · have hij : i = j := by omega
    have huv : u = v := by rw [hij] at hi₂; omega
    exact (hne (Prod.ext he huv)).elim
  · have hab : a.1 = b.1 := by
      rcases lt_or_gt_of_ne he with hst | hts
      · rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
        · exact (shifted_intersection p hp hst (by omega) hlt u v hae hbe).elim
        · exact heq
        · exact (shifted_intersection p hp hst (by omega) hgt u v hbe hae).elim
      · rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
        · exact (shifted_intersection p hp hts (by omega) hlt v u hae.symm hbe.symm).elim
        · exact heq
        · exact (shifted_intersection p hp hts (by omega) hgt v u hbe.symm hae.symm).elim
    have hik : i = k := by omega
    apply Prod.ext hab
    rw [hik] at hi₂
    omega

-- For every pair (i,b) whose difference is in T, and every horizontal
-- shift in range N, construct one distinct point-curve incidence.
theorem translated_incidence_lower (p : ℕ → ℤ) (N : ℕ)
    (B T : Finset ℤ) :
    let R := ((range N).product B).filter (fun z => p z.1 - z.2 ∈ T)
    let L := (range N).product T
    let V := (range (2 * N)).product B
    let I := (L.product V).filter
      (fun z => z.1.1 ≤ z.2.1 ∧ z.2.1 - z.1.1 < N ∧
        p (z.2.1 - z.1.1) - z.1.2 = z.2.2)
    N * R.card ≤ I.card := by
  dsimp only
  let R := ((range N).product B).filter (fun z => p z.1 - z.2 ∈ T)
  let L := (range N).product T
  let V := (range (2 * N)).product B
  let I := (L.product V).filter
    (fun z => z.1.1 ≤ z.2.1 ∧ z.2.1 - z.1.1 < N ∧
      p (z.2.1 - z.1.1) - z.1.2 = z.2.2)
  change N * R.card ≤ I.card
  rw [← card_range N, ← card_product]
  let f : ℕ × (ℕ × ℤ) → (ℕ × ℤ) × (ℕ × ℤ) :=
    fun z => ((z.1, p z.2.1 - z.2.2), (z.2.1 + z.1, z.2.2))
  refine card_le_card_of_injOn f ?_ ?_
  · intro z hz
    change z ∈ (range N).product R at hz
    change f z ∈ I
    simp only [R, product_eq_sprod, mem_product, mem_filter, mem_range] at hz
    simp only [I, L, V, f, product_eq_sprod, mem_product, mem_filter, mem_range]
    obtain ⟨hs, ⟨hi, hb⟩, ht⟩ := hz
    refine ⟨⟨⟨hs, ht⟩, by omega, hb⟩, by omega, by omega, ?_⟩
    rw [show z.2.1 + z.1 - z.1 = z.2.1 by omega]
    omega
  · rintro ⟨s, i, b⟩ _ ⟨t, j, c⟩ _ h
    simp only [f, Prod.mk.injEq] at h ⊢
    obtain ⟨⟨hst, _⟩, hij, hbc⟩ := h
    exact ⟨hst, by omega, hbc⟩

-- Pure arithmetic part of the rich-difference estimate.
-- The geometric input is I <= C+4P+X with X^3 <= 64 P^2 C^2,
-- P <= 2 N b, C <= N q; these imply the two hypotheses below.
theorem cubic_tail_algebra (N b k q X : ℝ)
    (hN : 0 < N) (hb : 0 ≤ b) (hk : 2 ≤ k)
    (hkN : k ≤ N) (hkb : k ≤ b)
    (hq : 0 < q) (hX : 0 ≤ X)
    (hI : N * k * q ≤ N * q + 8 * N * b + X)
    (hcross : X^3 ≤ 256 * N^4 * b^2 * q^2) :
    k^3 * q ≤ 16384 * N * b^2 := by
  have hk0 : 0 ≤ k := by linarith
  by_cases hs : N * k * q ≤ 32 * N * b
  · have hsmall : k * q ≤ 32 * b := by
      apply le_of_mul_le_mul_left _ hN
      calc
        N * (k * q) = N * k * q := by ring
        _ ≤ 32 * N * b := hs
        _ = N * (32 * b) := by ring
    have hkk : k * k ≤ N * b := mul_le_mul hkN hkb hk0 hN.le
    calc
      k^3 * q = (k * k) * (k * q) := by ring
      _ ≤ (N * b) * (32 * b) :=
        mul_le_mul hkk hsmall (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hN.le (sq_nonneg b)]
  · have hhalf : 2 * (N * q) ≤ N * k * q := by
      calc
        _ = N * 2 * q := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk hN.le) hq.le
    have hlarge : N * k * q ≤ 4 * X := by linarith
    have hp : (N * k * q)^3 ≤ (4 * X)^3 :=
      pow_le_pow_left₀ (by positivity) hlarge 3
    have hcancel : (N^3 * q^2) * (k^3 * q) ≤
        (N^3 * q^2) * (16384 * N * b^2) := by
      calc
        _ = (N * k * q)^3 := by ring
        _ ≤ (4 * X)^3 := hp
        _ = 64 * X^3 := by ring
        _ ≤ 64 * (256 * N^4 * b^2 * q^2) :=
          mul_le_mul_of_nonneg_left hcross (by norm_num)
        _ = _ := by ring
    exact le_of_mul_le_mul_left hcancel (by positivity)

end Erdos423Draft
