import Mathlib

open Finset
open Classical

namespace Erdos423Draft

abbrev CurveLabel := ℕ × ℤ
abbrev CurveEdge := Sigma (fun _ : CurveLabel => ℝ × ℝ)

noncomputable def curveVertices (a : ℕ → ℝ) (N : ℕ)
    (Q : Finset Plane) (l : CurveLabel) : Finset ℝ := by
  classical
  exact (Q.filter (fun z => z ∈ translatedSupport a N l)).image (fun z => z 0)

noncomputable def curveEdges (a : ℕ → ℝ) (N : ℕ)
    (Q : Finset Plane) (L : Finset CurveLabel) : Finset CurveEdge :=
  L.sigma (fun l => consecutivePairs (curveVertices a N Q l))

def curveEdgeArc (a : ℕ → ℝ) (e : CurveEdge) : Set Plane :=
  graphArc (translatedFun a e.1) e.2.1 e.2.2

noncomputable def curveEdgeEnds (a : ℕ → ℝ) (e : CurveEdge) : Finset Plane := by
  classical
  exact {planePoint e.2.1 (translatedFun a e.1 e.2.1),
         planePoint e.2.2 (translatedFun a e.1 e.2.2)}

theorem curveVertices_spec (a : ℕ → ℝ) (N : ℕ)
    (Q : Finset Plane) (l : CurveLabel) {x : ℝ} :
    x ∈ curveVertices a N Q l ↔
      planePoint x (translatedFun a l x) ∈ Q ∧
      (l.1 : ℝ) ≤ x ∧ x ≤ (l.1 : ℝ) + N := by
  classical
  unfold curveVertices
  constructor
  · intro hx
    obtain ⟨z,hz,he⟩ := mem_image.mp hx
    obtain ⟨hzQ,hzs⟩ := mem_filter.mp hz
    change (l.1 : ℝ) ≤ z 0 ∧ z 0 ≤ (l.1 : ℝ) + N ∧
      z 1 = translatedFun a l (z 0) at hzs
    have hh : planePoint x (translatedFun a l x) = z := by
      rw [← he, ← hzs.2.2]
      exact planePoint_coords z
    refine ⟨?_,?_,?_⟩
    · rw [hh]; exact hzQ
    · rw [← he]; exact hzs.1
    · rw [← he]; exact hzs.2.1
  · rintro ⟨hq,hl,hr⟩
    refine mem_image.mpr ⟨planePoint x (translatedFun a l x),mem_filter.mpr ⟨hq,?_⟩,by simp⟩
    change (l.1 : ℝ) ≤ planePoint x (translatedFun a l x) 0 ∧
      planePoint x (translatedFun a l x) 0 ≤ (l.1 : ℝ) + N ∧
      planePoint x (translatedFun a l x) 1 =
        translatedFun a l (planePoint x (translatedFun a l x) 0)
    simpa using And.intro hl hr

theorem curveVertices_card (a : ℕ → ℝ) (N : ℕ)
    (Q : Finset Plane) (l : CurveLabel) :
    (curveVertices a N Q l).card =
      (Q.filter (fun z => z ∈ translatedSupport a N l)).card := by
  classical
  unfold curveVertices
  apply card_image_of_injOn
  intro x hx y hy he
  change x 0 = y 0 at he
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  change (l.1 : ℝ) ≤ x 0 ∧ x 0 ≤ (l.1 : ℝ) + N ∧
    x 1 = translatedFun a l (x 0) at hx'
  change (l.1 : ℝ) ≤ y 0 ∧ y 0 ≤ (l.1 : ℝ) + N ∧
    y 1 = translatedFun a l (y 0) at hy'
  have he' : x 1 = y 1 := by rw [hx'.2.2,hy'.2.2,he]
  rw [← planePoint_coords x, ← planePoint_coords y, he, he']

theorem curveEdge_data (a : ℕ → ℝ) (N : ℕ)
    (Q : Finset Plane) (L : Finset CurveLabel)
    {e : CurveEdge} (he : e ∈ curveEdges a N Q L) :
    e.1 ∈ L ∧ e.2.1 < e.2.2 ∧
      planePoint e.2.1 (translatedFun a e.1 e.2.1) ∈ Q ∧
      planePoint e.2.2 (translatedFun a e.1 e.2.2) ∈ Q ∧
      (e.1.1 : ℝ) ≤ e.2.1 ∧ e.2.2 ≤ (e.1.1 : ℝ) + N := by
  obtain ⟨hl,he'⟩ := mem_sigma.mp he
  obtain ⟨hm,hs,_⟩ := mem_filter.mp he'
  obtain ⟨hu,hv⟩ := mem_product.mp hm
  obtain ⟨huQ,huL,_⟩ := (curveVertices_spec a N Q e.1).mp hu
  obtain ⟨hvQ,_,hvR⟩ := (curveVertices_spec a N Q e.1).mp hv
  exact ⟨hl,hs,huQ,hvQ,huL,hvR⟩

theorem curveEdge_contained (a : ℕ → ℝ) (N : ℕ)
    (Q : Finset Plane) (L : Finset CurveLabel)
    {e : CurveEdge} (he : e ∈ curveEdges a N Q L) :
    curveEdgeArc a e ⊆ translatedSupport a N e.1 := by
  obtain ⟨_,_,_,_,hl,hr⟩ := curveEdge_data a N Q L he
  intro z hz
  change e.2.1 ≤ z 0 ∧ z 0 ≤ e.2.2 ∧
    z 1 = translatedFun a e.1 (z 0) at hz
  exact ⟨hl.trans hz.1,hz.2.1.trans hr,hz.2.2⟩

theorem curveEdge_ends_data (a : ℕ → ℝ) (N : ℕ)
    (Q : Finset Plane) (L : Finset CurveLabel)
    {e : CurveEdge} (he : e ∈ curveEdges a N Q L) :
    (curveEdgeEnds a e).card = 2 ∧
      ∀ z ∈ curveEdgeEnds a e, z ∈ Q ∧ z ∈ curveEdgeArc a e := by
  classical
  obtain ⟨_,hlt,hlQ,hrQ,_,_⟩ := curveEdge_data a N Q L he
  unfold curveEdgeEnds
  constructor
  · apply card_pair
    intro h
    have h' := congrArg (fun z : Plane => z 0) h
    simp only [planePoint_zero] at h'
    exact hlt.ne h'
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨hlQ,by
        change e.2.1 ≤ _ ∧ _ ≤ e.2.2 ∧ _
        simp [hlt.le]⟩
    · rw [mem_singleton] at hz
      subst z
      exact ⟨hrQ,by
        change e.2.1 ≤ _ ∧ _ ≤ e.2.2 ∧ _
        simp [hlt.le]⟩

theorem curveEdge_avoids (a : ℕ → ℝ) (N : ℕ)
    (Q : Finset Plane) (L : Finset CurveLabel)
    {e : CurveEdge} (he : e ∈ curveEdges a N Q L)
    {z : Plane} (hzQ : z ∈ Q) (hz : z ∈ curveEdgeArc a e) :
    z ∈ curveEdgeEnds a e := by
  classical
  have hp := (mem_sigma.mp he).2
  have hverts : ∀ w ∈ Q, w ∈ graphArc (translatedFun a e.1) e.2.1 e.2.2 →
      w 0 ∈ curveVertices a N Q e.1 := by
    intro w hwQ hw
    have hws := curveEdge_contained a N Q L he hw
    unfold curveVertices
    exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hwQ,hws⟩,rfl⟩
  have h := graphArc_avoids_vertices Q (curveVertices a N Q e.1)
    (translatedFun a e.1) hp hverts hzQ hz
  simpa [curveEdgeEnds] using h

theorem curveEdge_same_label (a : ℕ → ℝ) (N : ℕ)
    (Q : Finset Plane) (L : Finset CurveLabel)
    {i j : CurveEdge} (hi : i ∈ curveEdges a N Q L)
    (hj : j ∈ curveEdges a N Q L) (hp : i.1 = j.1)
    {z : Plane} (hzi : z ∈ curveEdgeArc a i) (hzj : z ∈ curveEdgeArc a j)
    (hzQ : z ∉ Q) : i = j := by
  rcases i with ⟨l,u⟩
  rcases j with ⟨m,v⟩
  change l = m at hp
  subst m
  by_contra hne
  have huv : u ≠ v := by
    intro h
    subst v
    exact hne rfl
  have hQ : ∀ x ∈ curveVertices a N Q l, planePoint x (translatedFun a l x) ∈ Q :=
    fun x hx => ((curveVertices_spec a N Q l).mp hx).1
  exact hzQ (same_curve_no_proper_crossing Q (curveVertices a N Q l)
    (translatedFun a l) (mem_sigma.mp hi).2 (mem_sigma.mp hj).2 huv hQ hzi hzj)

theorem curveEdge_crossing_bound (a : ℕ → ℝ) (N : ℕ)
    (Q : Finset Plane) (L : Finset CurveLabel)
    (ha : StrictMono (fun i => a (i+1) - a i)) :
    (properCrossings Q (curveEdges a N Q L) (curveEdgeArc a)).card ≤ L.card^2 := by
  classical
  apply crossing_count_by_labels Q (curveEdges a N Q L) L
    (curveEdgeArc a) (fun e => e.1) (translatedSupport a N)
  · intro e he
    exact (mem_sigma.mp he).1
  · intro e he
    exact curveEdge_contained a N Q L he
  · intro i hi j hj hp z hzi hzj hzQ
    exact curveEdge_same_label a N Q L hi hj hp hzi hzj hzQ
  · intro l _ m _ hne x hx y hy hxm hym
    exact translatedSupport_unique a N ha hne hx hxm hy hym

theorem curve_incidence_edge_bound (a : ℕ → ℝ) (N : ℕ)
    (Q : Finset Plane) (L : Finset CurveLabel) :
    (∑ l ∈ L, (Q.filter (fun z => z ∈ translatedSupport a N l)).card) ≤
      (curveEdges a N Q L).card + L.card := by
  classical
  simpa only [curveEdges,curveVertices_card] using
    tagged_edge_count L (curveVertices a N Q)

end Erdos423Draft
