import Mathlib

open Set

namespace Erdos423Draft

noncomputable def translatedFun (a : ℕ → ℝ) (l : ℕ × ℤ) (x : ℝ) : ℝ :=
  linearInterp a (x - (l.1 : ℝ)) - (l.2 : ℝ)

def translatedSupport (a : ℕ → ℝ) (N : ℕ) (l : ℕ × ℤ) : Set Plane :=
  graphArc (translatedFun a l) (l.1 : ℝ) ((l.1 : ℝ) + N)

theorem translatedFun_continuous (a : ℕ → ℝ) (N : ℕ) (l : ℕ × ℤ) :
    ContinuousOn (translatedFun a l) (Icc (l.1 : ℝ) ((l.1 : ℝ) + N)) := by
  have hc : Continuous (fun x : ℝ => x - (l.1 : ℝ)) := by fun_prop
  have hm : MapsTo (fun x : ℝ => x - (l.1 : ℝ))
      (Icc (l.1 : ℝ) ((l.1 : ℝ) + N)) (Icc (0 : ℝ) (N : ℝ)) := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact ((linearInterp_continuous_prefix a N).comp' hc.continuousOn hm).sub continuousOn_const

theorem translatedFun_at_nat (a : ℕ → ℝ) (l : ℕ × ℤ) (i : ℕ) :
    translatedFun a l ((l.1 : ℝ) + i) = a i - (l.2 : ℝ) := by
  unfold translatedFun
  rw [show (l.1 : ℝ) + (i : ℝ) - (l.1 : ℝ) = i by ring, linearInterp_nat]

theorem translatedSupport_unique (a : ℕ → ℝ) (N : ℕ)
    (ha : StrictMono (fun i => a (i + 1) - a i))
    {l m : ℕ × ℤ} (hne : l ≠ m)
    {z w : Plane}
    (hzl : z ∈ translatedSupport a N l) (hzm : z ∈ translatedSupport a N m)
    (hwl : w ∈ translatedSupport a N l) (hwm : w ∈ translatedSupport a N m) :
    z = w := by
  change (l.1 : ℝ) ≤ z 0 ∧ z 0 ≤ (l.1 : ℝ) + N ∧
    z 1 = translatedFun a l (z 0) at hzl
  change (m.1 : ℝ) ≤ z 0 ∧ z 0 ≤ (m.1 : ℝ) + N ∧
    z 1 = translatedFun a m (z 0) at hzm
  change (l.1 : ℝ) ≤ w 0 ∧ w 0 ≤ (l.1 : ℝ) + N ∧
    w 1 = translatedFun a l (w 0) at hwl
  change (m.1 : ℝ) ≤ w 0 ∧ w 0 ≤ (m.1 : ℝ) + N ∧
    w 1 = translatedFun a m (w 0) at hwm
  have hz := hzl.2.2.symm.trans hzm.2.2
  have hw := hwl.2.2.symm.trans hwm.2.2
  unfold translatedFun at hz hw
  have hx : z 0 = w 0 := by
    rcases lt_trichotomy l.1 m.1 with hlt | heq | hgt
    · rcases lt_trichotomy (z 0) (w 0) with h | h | h
      · exact (continuous_translate_unique a ha hlt (l.2 : ℝ) (m.2 : ℝ)
          hzm.1 h hz hw).elim
      · exact h
      · exact (continuous_translate_unique a ha hlt (l.2 : ℝ) (m.2 : ℝ)
          hwm.1 h hw hz).elim
    · exfalso
      rw [heq] at hz
      have hy : (l.2 : ℝ) = (m.2 : ℝ) := by linarith
      exact hne (Prod.ext heq (by exact_mod_cast hy))
    · rcases lt_trichotomy (z 0) (w 0) with h | h | h
      · exact (continuous_translate_unique a ha hgt (m.2 : ℝ) (l.2 : ℝ)
          hzl.1 h hz.symm hw.symm).elim
      · exact h
      · exact (continuous_translate_unique a ha hgt (m.2 : ℝ) (l.2 : ℝ)
          hwl.1 h hw.symm hz.symm).elim
  have hy : z 1 = w 1 := by rw [hzl.2.2,hwl.2.2,hx]
  rw [← planePoint_coords z, ← planePoint_coords w, hx, hy]

-- The subarc between two consecutive vertices contains no other vertex.
theorem graphArc_avoids_vertices (Q : Finset Plane) (S : Finset ℝ)
    (f : ℝ → ℝ) {l r : ℝ}
    (hpair : (l,r) ∈ consecutivePairs S)
    (hvertices : ∀ z ∈ Q, z ∈ graphArc f l r → z 0 ∈ S)
    {z : Plane} (hzQ : z ∈ Q) (hz : z ∈ graphArc f l r) :
    z = planePoint l (f l) ∨ z = planePoint r (f r) := by
  have hs := hvertices z hzQ hz
  change l ≤ z 0 ∧ z 0 ≤ r ∧ z 1 = f (z 0) at hz
  have hn := (Finset.mem_filter.mp hpair).2.2
  have he : z 0 = l ∨ z 0 = r := by
    by_contra! h
    exact hn ⟨z 0,hs,lt_of_le_of_ne hz.1 (Ne.symm h.1),
      lt_of_le_of_ne hz.2.1 h.2⟩
  rcases he with he | he
  · left
    calc
      z = planePoint (z 0) (z 1) := (planePoint_coords z).symm
      _ = planePoint l (f l) := by rw [hz.2.2,he]
  · right
    calc
      z = planePoint (z 0) (z 1) := (planePoint_coords z).symm
      _ = planePoint r (f r) := by rw [hz.2.2,he]

-- If two consecutive edges on the same curve meet, their common point
-- is an endpoint of both; there is no nonvertex crossing.
theorem same_curve_no_proper_crossing (Q : Finset Plane) (S : Finset ℝ)
    (f : ℝ → ℝ) {l r u v : ℝ}
    (h₁ : (l,r) ∈ consecutivePairs S)
    (h₂ : (u,v) ∈ consecutivePairs S)
    (hne : (l,r) ≠ (u,v))
    (hQ : ∀ x ∈ S, planePoint x (f x) ∈ Q)
    {z : Plane} (hz₁ : z ∈ graphArc f l r) (hz₂ : z ∈ graphArc f u v) :
    z ∈ Q := by
  change l ≤ z 0 ∧ z 0 ≤ r ∧ z 1 = f (z 0) at hz₁
  change u ≤ z 0 ∧ z 0 ≤ v ∧ z 1 = f (z 0) at hz₂
  have hm₁ := Finset.mem_product.mp (Finset.mem_filter.mp h₁).1
  have hm₂ := Finset.mem_product.mp (Finset.mem_filter.mp h₂).1
  rcases consecutive_interiors_disjoint h₁ h₂ hne with h | h
  · have hx : z 0 = r := by linarith [hz₁.2.1,hz₂.1]
    have he : z = planePoint r (f r) := by
      calc
        z = planePoint (z 0) (z 1) := (planePoint_coords z).symm
        _ = _ := by rw [hz₁.2.2,hx]
    rw [he]
    exact hQ r hm₁.2
  · have hx : z 0 = l := by linarith [hz₁.1,hz₂.2.1]
    have he : z = planePoint l (f l) := by
      calc
        z = planePoint (z 0) (z 1) := (planePoint_coords z).symm
        _ = _ := by rw [hz₁.2.2,hx]
    rw [he]
    exact hQ l hm₁.1

theorem translated_subarc_path (a : ℕ → ℝ) (N : ℕ) (l : ℕ × ℤ)
    {u v : ℝ} (hu : (l.1 : ℝ) ≤ u) (hv : v ≤ (l.1 : ℝ) + N)
    (huv : u < v) :
    ∃ γ : Path (planePoint u (translatedFun a l u))
        (planePoint v (translatedFun a l v)),
      Function.Injective γ ∧ graphArc (translatedFun a l) u v = range γ := by
  apply graphArc_path _ huv
  exact (translatedFun_continuous a N l).mono
    (fun x hx => ⟨hu.trans hx.1,hx.2.trans hv⟩)

end Erdos423Draft
