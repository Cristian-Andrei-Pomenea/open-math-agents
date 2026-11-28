import Mathlib

open Set

namespace Erdos423Draft

-- Piecewise affine extension of a sequence to the nonnegative real line.
noncomputable def linearInterp (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  a ⌊x⌋₊ + (x - (⌊x⌋₊ : ℝ)) * (a (⌊x⌋₊ + 1) - a ⌊x⌋₊)

theorem linearInterp_nat (a : ℕ → ℝ) (i : ℕ) :
    linearInterp a (i : ℝ) = a i := by
  simp [linearInterp, Nat.floor_natCast]

-- Include the right endpoint, where the natural floor jumps.
theorem linearInterp_cell (a : ℕ → ℝ) (i : ℕ) {x : ℝ}
    (hx : x ∈ Icc (i : ℝ) ((i : ℝ) + 1)) :
    linearInterp a x = a i + (x - i) * (a (i + 1) - a i) := by
  rcases lt_or_eq_of_le hx.2 with hlt | heq
  · have hf : ⌊x⌋₊ = i :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg i) hx.1)).2 ⟨hx.1, hlt⟩
    simp [linearInterp, hf]
  · have hx' : x = ((i + 1 : ℕ) : ℝ) := by push_cast; exact heq
    rw [hx', linearInterp_nat]
    push_cast
    ring

theorem linearInterp_continuous_cell (a : ℕ → ℝ) (i : ℕ) :
    ContinuousOn (linearInterp a) (Icc (i : ℝ) ((i : ℝ) + 1)) := by
  have hc : Continuous (fun x : ℝ =>
      a i + (x - (i : ℝ)) * (a (i + 1) - a i)) := by
    fun_prop
  exact hc.continuousOn.congr (fun _ hx => linearInterp_cell a i hx)

theorem linearInterp_continuous_prefix (a : ℕ → ℝ) (n : ℕ) :
    ContinuousOn (linearInterp a) (Icc (0 : ℝ) (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih.union_of_isClosed (linearInterp_continuous_cell a n)
      isClosed_Icc isClosed_Icc
    have hu : Icc (0 : ℝ) (n : ℝ) ∪ Icc (n : ℝ) ((n : ℝ) + 1) =
        Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) := by
      ext x
      simp only [mem_union, mem_Icc, Nat.cast_add, Nat.cast_one]
      constructor
      · rintro (hx | hx)
        · exact ⟨hx.1, by linarith [hx.2]⟩
        · exact ⟨le_trans (Nat.cast_nonneg n) hx.1, hx.2⟩
      · intro hx
        by_cases hn : x ≤ (n : ℝ)
        · exact Or.inl ⟨hx.1, hn⟩
        · exact Or.inr ⟨le_of_lt (lt_of_not_ge hn), hx.2⟩
    rw [hu] at h
    exact h

theorem linearInterp_strictMono (a : ℕ → ℝ) (ha : StrictMono a) :
    StrictMonoOn (linearInterp a) (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  let i := ⌊x⌋₊
  let j := ⌊y⌋₊
  have hi : (i : ℝ) ≤ x := Nat.floor_le hx
  have hi' : x < (i : ℝ) + 1 := Nat.lt_floor_add_one x
  have hj : (j : ℝ) ≤ y := Nat.floor_le hy
  have hj' : y < (j : ℝ) + 1 := Nat.lt_floor_add_one y
  have hij : i ≤ j := Nat.floor_mono hxy.le
  have hxi := linearInterp_cell a i ⟨hi, hi'.le⟩
  have hyj := linearInterp_cell a j ⟨hj, hj'.le⟩
  have hdi : 0 < a (i + 1) - a i :=
    sub_pos.mpr (ha (Nat.lt_succ_self i))
  have hdj : 0 < a (j + 1) - a j :=
    sub_pos.mpr (ha (Nat.lt_succ_self j))
  rw [hxi, hyj]
  rcases lt_or_eq_of_le hij with hlt | heq
  · have hx1 : a i + (x - i) * (a (i + 1) - a i) < a (i + 1) := by
      have hh := mul_lt_mul_of_pos_right (show x - (i : ℝ) < 1 by linarith) hdi
      linarith
    have hmid : a (i + 1) ≤ a j := ha.monotone (by omega)
    have hy1 : a j ≤ a j + (y - j) * (a (j + 1) - a j) := by
      linarith [mul_nonneg (sub_nonneg.mpr hj) hdj.le]
    exact lt_of_lt_of_le hx1 (hmid.trans hy1)
  · rw [← heq]
    have hh := mul_lt_mul_of_pos_right
      (show x - (i : ℝ) < y - i by linarith) hdi
    simpa only [add_comm] using add_lt_add_left hh (a i)

-- Integer shifts commute with interpolation.
theorem linearInterp_shift_diff (a : ℕ → ℝ) (d : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    linearInterp a (x + d) - linearInterp a x =
      linearInterp (fun i => a (i + d) - a i) x := by
  unfold linearInterp
  rw [Nat.floor_add_natCast hx d]
  push_cast
  rw [show ⌊x⌋₊ + d + 1 = ⌊x⌋₊ + 1 + d by omega]
  ring

theorem increment_strict (a : ℕ → ℝ)
    (ha : StrictMono (fun i => a (i + 1) - a i))
    {d : ℕ} (hd : 0 < d) :
    StrictMono (fun i => a (i + d) - a i) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h := ha (show i < i + d by omega)
  change a (i + 1) - a i < a (i + d + 1) - a (i + d) at h
  change a (i + d) - a i < a (i + 1 + d) - a (i + 1)
  rw [show i + 1 + d = i + d + 1 by omega]
  linarith

-- Two curves with distinct integer horizontal shifts meet at most
-- once on their common real domain, including between grid points.
theorem continuous_translate_unique (a : ℕ → ℝ)
    (ha : StrictMono (fun i => a (i + 1) - a i))
    {s t : ℕ} (hst : s < t) (u v : ℝ)
    {x y : ℝ} (hx : (t : ℝ) ≤ x) (hxy : x < y)
    (h1 : linearInterp a (x - s) - u = linearInterp a (x - t) - v)
    (h2 : linearInterp a (y - s) - u = linearInterp a (y - t) - v) :
    False := by
  let d := t - s
  have hd : 0 < d := by dsimp [d]; omega
  have hdc : (d : ℝ) = (t : ℝ) - s := by
    dsimp [d]
    exact Nat.cast_sub hst.le
  have hx0 : 0 ≤ x - (t : ℝ) := sub_nonneg.mpr hx
  have hy0 : 0 ≤ y - (t : ℝ) := by linarith
  have hmx := linearInterp_shift_diff a d hx0
  have hmy := linearInterp_shift_diff a d hy0
  rw [show x - (t : ℝ) + (d : ℝ) = x - s by linarith] at hmx
  rw [show y - (t : ℝ) + (d : ℝ) = y - s by linarith] at hmy
  have hm := linearInterp_strictMono (fun i => a (i + d) - a i)
    (increment_strict a ha hd)
  have hc := hm (show x - (t : ℝ) ∈ Ici (0 : ℝ) from hx0)
    (show y - (t : ℝ) ∈ Ici (0 : ℝ) from hy0)
    (show x - (t : ℝ) < y - t by linarith)
  rw [← hmx, ← hmy] at hc
  linarith

end Erdos423Draft
