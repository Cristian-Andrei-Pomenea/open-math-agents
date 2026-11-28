import Mathlib

open Finset

namespace Erdos423Draft

section CrossingBookkeeping

variable {X Edge Label : Type*} [DecidableEq X] [DecidableEq Edge]
  [DecidableEq Label]

-- Count ordered pairs of distinct arcs meeting outside the vertex set.
-- The arcs themselves are arbitrary sets; the geometry enters only
-- through the hypotheses on their intersections.
noncomputable def properCrossings (Q : Finset X) (E : Finset Edge)
    (arc : Edge → Set X) : Finset (Edge × Edge) := by
  classical
  exact (E.product E).filter
    (fun ij => ij.1 ≠ ij.2 ∧
      ∃ x : X, x ∉ Q ∧ x ∈ arc ij.1 ∧ x ∈ arc ij.2)

theorem mem_properCrossings {Q : Finset X} {E : Finset Edge}
    {arc : Edge → Set X} {i j : Edge} :
    (i,j) ∈ properCrossings Q E arc ↔
      i ∈ E ∧ j ∈ E ∧ i ≠ j ∧
        ∃ x : X, x ∉ Q ∧ x ∈ arc i ∧ x ∈ arc j := by
  classical
  simp [properCrossings, and_assoc]

-- A single proper crossing determines the two participating subarcs
-- once their parent curves are specified.
theorem crossing_count_by_labels
    (Q : Finset X) (E : Finset Edge) (L : Finset Label)
    (arc : Edge → Set X) (parent : Edge → Label)
    (support : Label → Set X)
    (hlabel : ∀ i ∈ E, parent i ∈ L)
    (hcontain : ∀ i ∈ E, arc i ⊆ support (parent i))
    (hsame : ∀ i ∈ E, ∀ j ∈ E, parent i = parent j →
      ∀ x ∈ arc i, x ∈ arc j → x ∉ Q → i = j)
    (hunique : ∀ l ∈ L, ∀ m ∈ L, l ≠ m →
      ∀ x ∈ support l, ∀ y ∈ support l,
        x ∈ support m → y ∈ support m → x = y) :
    (properCrossings Q E arc).card ≤ L.card ^ 2 := by
  classical
  let C := properCrossings Q E arc
  let f : Edge × Edge → Label × Label :=
    fun ij => (parent ij.1, parent ij.2)
  have hmap : (↑C : Set (Edge × Edge)).MapsTo f
      (↑(L.product L) : Set (Label × Label)) := by
    rintro ⟨i,j⟩ hij
    change (i,j) ∈ properCrossings Q E arc at hij
    obtain ⟨hi,hj,_,_⟩ := mem_properCrossings.mp hij
    exact mem_product.mpr ⟨hlabel i hi,hlabel j hj⟩
  have hinj : (↑C : Set (Edge × Edge)).InjOn f := by
    rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' heq
    change (i,j) ∈ properCrossings Q E arc at hij
    change (i',j') ∈ properCrossings Q E arc at hij'
    obtain ⟨hi,hj,hijne,x,hxQ,hxi,hxj⟩ :=
      mem_properCrossings.mp hij
    obtain ⟨hi',hj',_,y,hyQ,hyi,hyj⟩ :=
      mem_properCrossings.mp hij'
    have hpi : parent i = parent i' := congrArg Prod.fst heq
    have hpj : parent j = parent j' := congrArg Prod.snd heq
    have hpne : parent i ≠ parent j := by
      intro hp
      exact hijne (hsame i hi j hj hp x hxi hxj hxQ)
    have hyi' : y ∈ support (parent i) := by
      rw [hpi]
      exact hcontain i' hi' hyi
    have hyj' : y ∈ support (parent j) := by
      rw [hpj]
      exact hcontain j' hj' hyj
    have hxy : x = y :=
      hunique (parent i) (hlabel i hi) (parent j) (hlabel j hj) hpne
        x (hcontain i hi hxi) y hyi' (hcontain j hj hxj) hyj'
    subst y
    exact Prod.ext (hsame i hi i' hi' hpi x hxi hyi hxQ)
      (hsame j hj j' hj' hpj x hxj hyj hxQ)
  have hh := card_le_card_of_injOn f hmap hinj
  simpa [C, card_product, pow_two] using hh

-- Properly crossing subarcs have four distinct endpoints.
theorem properCrossing_four_endpoints
    (Q : Finset X) (E : Finset Edge) (L : Finset Label)
    (arc : Edge → Set X) (parent : Edge → Label)
    (support : Label → Set X) (ends : Edge → Finset X)
    (hlabel : ∀ i ∈ E, parent i ∈ L)
    (hcontain : ∀ i ∈ E, arc i ⊆ support (parent i))
    (hsame : ∀ i ∈ E, ∀ j ∈ E, parent i = parent j →
      ∀ x ∈ arc i, x ∈ arc j → x ∉ Q → i = j)
    (hunique : ∀ l ∈ L, ∀ m ∈ L, l ≠ m →
      ∀ x ∈ support l, ∀ y ∈ support l,
        x ∈ support m → y ∈ support m → x = y)
    (hends : ∀ i ∈ E, ∀ x ∈ ends i, x ∈ Q ∧ x ∈ arc i)
    (htwo : ∀ i ∈ E, (ends i).card = 2)
    {i j : Edge} (hij : (i,j) ∈ properCrossings Q E arc) :
    (ends i ∪ ends j).card = 4 := by
  classical
  obtain ⟨hi,hj,hne,x,hxQ,hxi,hxj⟩ :=
    mem_properCrossings.mp hij
  have hpne : parent i ≠ parent j := by
    intro hp
    exact hne (hsame i hi j hj hp x hxi hxj hxQ)
  have hdis : Disjoint (ends i) (ends j) := by
    rw [Finset.disjoint_left]
    intro y hyi hyj
    obtain ⟨hyQ,hyia⟩ := hends i hi y hyi
    have hyja := (hends j hj y hyj).2
    have hxy := hunique (parent i) (hlabel i hi)
      (parent j) (hlabel j hj) hpne
      x (hcontain i hi hxi) y (hcontain i hi hyia)
      (hcontain j hj hxj) (hcontain j hj hyja)
    exact hxQ (hxy ▸ hyQ)
  rw [card_union_of_disjoint hdis, htwo i hi, htwo j hj]

-- Crossing deletion for an arbitrary induced vertex set. The planar
-- theorem is a separate explicit input, not an additional axiom.
theorem induced_drawing_bound
    (Q : Finset X) (E : Finset Edge)
    (arc : Edge → Set X) (ends : Edge → Finset X)
    (hvertex : ∀ i ∈ E, ∀ x ∈ Q, x ∈ arc i → x ∈ ends i)
    (planar : ∀ S : Finset X, ∀ F : Finset Edge, F ⊆ E →
      (∀ i ∈ F, ends i ⊆ S) →
      (∀ i ∈ F, ∀ j ∈ F, i ≠ j →
        arc i ∩ arc j ⊆ (↑(ends i ∩ ends j) : Set X)) →
      F.card ≤ 3 * S.card)
    (S : Finset X) :
    (E.filter (fun i => ends i ⊆ S)).card ≤ 3 * S.card +
      ((properCrossings Q E arc).filter
        (fun ij => ends ij.1 ∪ ends ij.2 ⊆ S)).card := by
  classical
  let F := E.filter (fun i => ends i ⊆ S)
  let K := (properCrossings Q E arc).filter
    (fun ij => ends ij.1 ∪ ends ij.2 ⊆ S)
  let G := F \ K.image Prod.fst
  have hG {i : Edge} (hi : i ∈ G) : i ∈ F :=
    (mem_sdiff.mp hi).1
  have hE {i : Edge} (hi : i ∈ G) : i ∈ E :=
    (mem_filter.mp (hG hi)).1
  have hS {i : Edge} (hi : i ∈ G) : ends i ⊆ S :=
    (mem_filter.mp (hG hi)).2
  have hplan : G.card ≤ 3 * S.card := by
    apply planar S G (fun _ hi => hE hi) (fun _ hi => hS hi)
    intro i hi j hj hne x hx
    by_cases hxQ : x ∈ Q
    · exact mem_inter.mpr ⟨hvertex i (hE hi) x hxQ hx.1,
        hvertex j (hE hj) x hxQ hx.2⟩
    · exfalso
      have hc : (i,j) ∈ properCrossings Q E arc :=
        mem_properCrossings.mpr ⟨hE hi,hE hj,hne,x,hxQ,hx.1,hx.2⟩
      have hk : (i,j) ∈ K :=
        mem_filter.mpr ⟨hc, union_subset (hS hi) (hS hj)⟩
      exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨(i,j),hk,rfl⟩)
  change F.card ≤ 3 * S.card + K.card
  calc
    F.card ≤ G.card + (K.image Prod.fst).card := card_le_card_sdiff_add_card
    _ ≤ 3 * S.card + K.card := Nat.add_le_add hplan card_image_le

end CrossingBookkeeping

end Erdos423Draft
