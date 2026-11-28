import Mathlib

open Finset BigOperators

namespace Erdos423Draft

-- A finite form of the projection inequality.
theorem projection_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (f : α → β)
    (hf : ∀ x ∈ X, f x ∈ Y) :
    X.card ^ 2 ≤ Y.card *
      ((X.product X).filter (fun z => f z.1 = f z.2)).card := by
  let C := (X.product X).filter (fun z => f z.1 = f z.2)
  let F : β → Finset α := fun y => X.filter (fun x => f x = y)
  have hmap : (↑X : Set α).MapsTo f (↑Y : Set β) := by
    intro x hx
    exact hf x hx
  have hmapC : (↑C : Set (α × α)).MapsTo (fun z => f z.1) (↑Y : Set β) := by
    intro z hz
    exact hf z.1 (mem_product.mp (mem_filter.mp hz).1).1
  have hX : X.card = ∑ y ∈ Y, (F y).card :=
    card_eq_sum_card_fiberwise hmap
  have hC : C.card = ∑ y ∈ Y, (F y).card ^ 2 := by
    calc
      C.card = ∑ y ∈ Y, (C.filter (fun z => f z.1 = y)).card :=
        card_eq_sum_card_fiberwise hmapC
      _ = _ := by
        apply sum_congr rfl
        intro y hy
        have hprod :
            C.filter (fun z => f z.1 = y) = (F y).product (F y) := by
          ext z
          simp only [C, F, mem_filter, mem_product]
          constructor
          · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
            exact ⟨⟨h₁, h₄⟩, h₂, h₃.symm.trans h₄⟩
          · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
            exact ⟨⟨⟨h₁, h₃⟩, h₂.trans h₄.symm⟩, h₂⟩
        rw [hprod, card_product, pow_two]
  change X.card ^ 2 ≤ Y.card * C.card
  rw [hX, hC]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) Y 1
    (fun y => (F y).card)

-- The collision set of the triple projection injects into the set
-- of three ordered pairs with a common difference.
theorem triple_projection (A P : Finset ℤ) :
    let X := (A.product (A.product A)).filter
      (fun z => z.1 - z.2.1 ∈ P ∧ z.1 - z.2.2 ∈ P ∧
        z.2.1 - z.2.2 ∈ P)
    let T := (P.product P).filter (fun z => z.2 - z.1 ∈ P)
    let W := (A.product A).product ((A.product A).product (A.product A))
      |>.filter (fun z => z.1.1 - z.1.2 = z.2.1.1 - z.2.1.2 ∧
        z.1.1 - z.1.2 = z.2.2.1 - z.2.2.2)
    X.card ^ 2 ≤ T.card * W.card := by
  dsimp only
  let X := (A.product (A.product A)).filter
    (fun z => z.1 - z.2.1 ∈ P ∧ z.1 - z.2.2 ∈ P ∧
      z.2.1 - z.2.2 ∈ P)
  let T := (P.product P).filter (fun z => z.2 - z.1 ∈ P)
  let W := ((A.product A).product ((A.product A).product (A.product A))).filter
    (fun z => z.1.1 - z.1.2 = z.2.1.1 - z.2.1.2 ∧
      z.1.1 - z.1.2 = z.2.2.1 - z.2.2.2)
  change X.card ^ 2 ≤ T.card * W.card
  let f : ℤ × ℤ × ℤ → ℤ × ℤ := fun z =>
    (z.1 - z.2.1, z.1 - z.2.2)
  have hf : ∀ z ∈ X, f z ∈ T := by
    intro z hz
    simp only [X, mem_filter, mem_product] at hz
    simp only [T, f, mem_filter, mem_product]
    refine ⟨⟨hz.2.1, hz.2.2.1⟩, ?_⟩
    convert hz.2.2.2 using 1 <;> ring
  let C := (X.product X).filter (fun z => f z.1 = f z.2)
  let g : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) →
      (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
    fun z => ((z.1.1, z.2.1),
      (z.1.2.1, z.2.2.1), (z.1.2.2, z.2.2.2))
  have hg : (↑C : Set ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))).MapsTo g ↑W := by
    intro z hz
    change z ∈ C at hz
    change g z ∈ W
    simp only [C, X, f, mem_filter, mem_product, Prod.mk.injEq] at hz
    simp only [W, g, mem_filter, mem_product]
    omega
  have hgi : (↑C : Set ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))).InjOn g := by
    rintro ⟨⟨a, b, c⟩, ⟨d, e, f'⟩⟩ _
      ⟨⟨a', b', c'⟩, ⟨d', e', f''⟩⟩ _ h
    simp only [g, Prod.mk.injEq] at h ⊢
    tauto
  have hcard : C.card ≤ W.card := card_le_card_of_injOn g hg hgi
  exact (projection_count X T f hf).trans
    (Nat.mul_le_mul_left T.card hcard)

-- Quantify the number of ordered pairs with an unpopular difference.
theorem unpopular_pairs (A : Finset ℤ) :
    let D := (A.product A).image (fun z => z.1 - z.2)
    let P := D.filter (fun x => A.card ^ 2 ≤
      11 * D.card * ((A.product A).filter (fun z => z.1 - z.2 = x)).card)
    11 * ((A.product A).filter (fun z => z.1 - z.2 ∉ P)).card ≤
      A.card ^ 2 := by
  dsimp only
  let D := (A.product A).image (fun z => z.1 - z.2)
  let P := D.filter (fun x => A.card ^ 2 ≤
    11 * D.card * ((A.product A).filter (fun z => z.1 - z.2 = x)).card)
  let B := (A.product A).filter (fun z => z.1 - z.2 ∉ P)
  change 11 * B.card ≤ A.card ^ 2
  by_cases hD : D.card = 0
  · have hB : B = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro z hz
      have hd : z.1 - z.2 ∈ D :=
        mem_image.mpr ⟨z, (mem_filter.mp hz).1, rfl⟩
      have hempty := card_eq_zero.mp hD
      rw [hempty] at hd
      exact notMem_empty _ hd
    simp [hB]
  · have hmap : (↑B : Set (ℤ × ℤ)).MapsTo
        (fun z => z.1 - z.2) (↑D : Set ℤ) := by
      intro z hz
      exact mem_image.mpr ⟨z, (mem_filter.mp hz).1, rfl⟩
    have hsum : B.card = ∑ x ∈ D,
        (B.filter (fun z => z.1 - z.2 = x)).card :=
      card_eq_sum_card_fiberwise hmap
    have hlocal (x : ℤ) (hx : x ∈ D) :
        (11 * D.card) * (B.filter (fun z => z.1 - z.2 = x)).card ≤
          A.card ^ 2 := by
      by_cases hp : x ∈ P
      · have hzero : B.filter (fun z => z.1 - z.2 = x) = ∅ := by
          apply eq_empty_iff_forall_notMem.2
          intro z hz
          rcases mem_filter.mp hz with ⟨hb, heq⟩
          exact (mem_filter.mp hb).2 (heq.symm ▸ hp)
        simp [hzero]
      · have hlt : 11 * D.card *
            ((A.product A).filter (fun z => z.1 - z.2 = x)).card <
              A.card ^ 2 := by
          have hh := hp
          simp only [P, mem_filter, hx, true_and, not_le] at hh
          exact hh
        have hsub : B.filter (fun z => z.1 - z.2 = x) ⊆
            (A.product A).filter (fun z => z.1 - z.2 = x) := by
          intro z hz
          exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,
            (mem_filter.mp hz).2⟩
        exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans hlt.le
    have htotal : D.card * (11 * B.card) ≤ D.card * A.card ^ 2 := by
      calc
        D.card * (11 * B.card) = (11 * D.card) * B.card := by ring
        _ = ∑ x ∈ D, (11 * D.card) *
            (B.filter (fun z => z.1 - z.2 = x)).card := by
          rw [hsum, mul_sum]
        _ ≤ ∑ _x ∈ D, A.card ^ 2 := sum_le_sum hlocal
        _ = D.card * A.card ^ 2 := by simp
    exact Nat.le_of_mul_le_mul_left htotal (Nat.pos_of_ne_zero hD)

end Erdos423Draft
