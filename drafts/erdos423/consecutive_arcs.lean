import Mathlib

open Finset

namespace Erdos423Draft

-- Consecutive pairs of points in a finite, linearly ordered set.
def consecutivePairs {α : Type*} [LinearOrder α] (S : Finset α) :
    Finset (α × α) :=
  (S.product S).filter (fun z =>
    z.1 < z.2 ∧ ¬ ∃ x ∈ S, z.1 < x ∧ x < z.2)

-- Every point except the maximum has a unique successor.
theorem next_point_exists {α : Type*} [LinearOrder α] {S : Finset α}
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    ∃ c, (a, c) ∈ consecutivePairs S := by
  classical
  let T := S.filter (fun x => a < x)
  have hT : T.Nonempty := ⟨b, mem_filter.mpr ⟨hb, hab⟩⟩
  let c := T.min' hT
  have hc : c ∈ T := T.min'_mem hT
  have hc' : c ∈ S ∧ a < c := mem_filter.mp hc
  refine ⟨c, mem_filter.mpr ⟨mem_product.mpr ⟨ha, hc'.1⟩, hc'.2, ?_⟩⟩
  rintro ⟨x, hx, hax, hxc⟩
  have hxT : x ∈ T := mem_filter.mpr ⟨hx, hax⟩
  exact (not_lt_of_ge (T.min'_le x hxT)) hxc

theorem consecutive_count_lower {α : Type*} [LinearOrder α] (S : Finset α) :
    S.card ≤ (consecutivePairs S).card + 1 := by
  classical
  by_cases hS : S.Nonempty
  · let m := S.max' hS
    have hm : m ∈ S := S.max'_mem hS
    let T := S.erase m
    have hex (a : T) : ∃ c, (a.val, c) ∈ consecutivePairs S := by
      exact next_point_exists (mem_of_mem_erase a.property) hm
        (lt_max'_of_mem_erase_max' a.property)
    let f : T → α × α := fun a => (a.val, Classical.choose (hex a))
    have hmap : ∀ a : T, f a ∈ consecutivePairs S :=
      fun a => Classical.choose_spec (hex a)
    have hfi : Function.Injective f := by
      intro a b h
      exact Subtype.ext (congrArg Prod.fst h)
    have hcard : T.card ≤ (consecutivePairs S).card := by
      have hh := card_le_card_of_injOn f
        (s := (univ : Finset T)) (t := consecutivePairs S)
        (fun a _ => hmap a) hfi.injOn
      simpa using hh
    have hc : T.card + 1 = S.card := card_erase_add_one hm
    omega
  · have hs : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    simp [hs]

-- Interiors of two different consecutive intervals cannot overlap.
theorem consecutive_interiors_disjoint {α : Type*} [LinearOrder α]
    {S : Finset α} {a b c d : α}
    (h₁ : (a,b) ∈ consecutivePairs S) (h₂ : (c,d) ∈ consecutivePairs S)
    (hne : (a,b) ≠ (c,d)) :
    b ≤ c ∨ d ≤ a := by
  simp only [consecutivePairs, mem_filter, mem_product] at h₁ h₂
  rcases h₁ with ⟨⟨ha,hb⟩, hab, hgap₁⟩
  rcases h₂ with ⟨⟨hc,hd⟩, hcd, hgap₂⟩
  rcases lt_trichotomy a c with hac | heq | hca
  · left
    by_contra! hbc
    exact hgap₁ ⟨c,hc,hac,hbc⟩
  · subst c
    exfalso
    rcases lt_trichotomy b d with hbd | hbd | hdb
    · exact hgap₂ ⟨b,hb,hab,hbd⟩
    · exact hne (Prod.ext rfl hbd)
    · exact hgap₁ ⟨d,hd,hcd,hdb⟩
  · right
    by_contra! hda
    exact hgap₂ ⟨a,ha,hca,hda⟩

end Erdos423Draft
