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
        (lt_max'_of_mem_erase_max' S hS a.property)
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
  simp only [consecutivePairs, product_eq_sprod, mem_filter, mem_product] at h₁ h₂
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


-- Tag each edge with its parent curve. The incidence count is at most
-- the number of these edges plus the number of curves.
theorem tagged_edge_count {L α : Type*} [LinearOrder α]
    (C : Finset L) (S : L → Finset α) :
    (∑ l ∈ C, (S l).card) ≤
      (C.sigma (fun l => consecutivePairs (S l))).card + C.card := by
  classical
  calc
    _ ≤ ∑ l ∈ C, ((consecutivePairs (S l)).card + 1) :=
      sum_le_sum (fun l _ => consecutive_count_lower (S l))
    _ = _ := by
      rw [card_sigma, sum_add_distrib]
      simp

-- Connect the exact integer crossing inequality used in the upstream
-- Erdős 1069 proof to a convex difference-set multiplicity estimate.
-- The geometric construction has to establish the incidence and
-- crossing hypotheses; the following step is purely finite arithmetic.
theorem rich_tail_from_cubic_nat
    (N b k q v l e c : ℕ)
    (hN : 0 < N) (hk : 2 ≤ k) (hkN : k ≤ N) (hkb : k ≤ b)
    (hV : v ≤ 2 * N * b) (hL : l ≤ N * q) (hC : c ≤ l^2)
    (hI : N * k * q ≤ l + e)
    (hcross : 12 * v ≤ e → e^3 ≤ 288 * v^2 * c) :
    k^3 * q ≤ 9216 * N * b^2 := by
  by_cases hq : q = 0
  · simp [hq]
  have h2 : 2 * (N * q) ≤ N * k * q := by
    calc
      _ = (N * 2) * q := by ring
      _ ≤ _ := Nat.mul_le_mul_right q (Nat.mul_le_mul_left N hk)
  have he : N * k * q ≤ 2 * e := by
    nlinarith only [h2, hI, hL]
  by_cases hd : 12 * v ≤ e
  · have hpow := Nat.pow_le_pow_left he 3
    have hc' : e^3 ≤ 1152 * N^4 * b^2 * q^2 := by
      calc
        _ ≤ 288 * v^2 * c := hcross hd
        _ ≤ 288 * (2 * N * b)^2 * (N * q)^2 := by
          exact Nat.mul_le_mul
            (Nat.mul_le_mul_left 288 (Nat.pow_le_pow_left hV 2))
            (hC.trans (Nat.pow_le_pow_left hL 2))
        _ = _ := by ring
    have hcancel : (N^3 * q^2) * (k^3 * q) ≤
        (N^3 * q^2) * (9216 * N * b^2) := by
      calc
        _ = (N * k * q)^3 := by ring
        _ ≤ (2 * e)^3 := hpow
        _ = 8 * e^3 := by ring
        _ ≤ 8 * (1152 * N^4 * b^2 * q^2) :=
          Nat.mul_le_mul_left 8 hc'
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hcancel (by positivity)
  · have hsmall : N * (k * q) ≤ N * (48 * b) := by
      calc
        _ = N * k * q := by ring
        _ ≤ 2 * e := he
        _ ≤ 24 * v := by omega
        _ ≤ 24 * (2 * N * b) := Nat.mul_le_mul_left 24 hV
        _ = _ := by ring
    have hkq := Nat.le_of_mul_le_mul_left hsmall hN
    calc
      k^3 * q = (k * k) * (k * q) := by ring
      _ ≤ (N * b) * (48 * b) :=
        Nat.mul_le_mul (Nat.mul_le_mul hkN hkb) hkq
      _ = 48 * N * b^2 := by ring
      _ ≤ _ := by nlinarith only [Nat.zero_le (N * b^2)]

end Erdos423Draft
