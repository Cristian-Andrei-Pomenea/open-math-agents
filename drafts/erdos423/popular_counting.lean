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
          simp only [C, F, product_eq_sprod, mem_filter, mem_product]
          constructor
          · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
            exact ⟨⟨h₁, h₄⟩, h₂, h₃.symm.trans h₄⟩
          · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
            exact ⟨⟨⟨h₁, h₃⟩, h₂.trans h₄.symm⟩, h₂⟩
        rw [hprod, product_eq_sprod, card_product, pow_two]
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
    simp only [X, product_eq_sprod, mem_filter, mem_product] at hz
    simp only [T, f, product_eq_sprod, mem_filter, mem_product]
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
    simp only [C, X, f, product_eq_sprod, mem_filter, mem_product, Prod.mk.injEq] at hz
    simp only [W, g, product_eq_sprod, mem_filter, mem_product]
    rcases hz with ⟨⟨⟨⟨ha,hb,hc⟩, _⟩, ⟨⟨hd,he,hf⟩, _⟩⟩, h₁, h₂⟩
    exact ⟨⟨⟨ha,hd⟩, ⟨hb,he⟩, hc,hf⟩, by omega, by omega⟩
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


-- Every failed pair condition eliminates at most |A| times the number
-- of bad pairs; use the union bound on the three bad conditions.
theorem good_triples (A P : Finset ℤ)
    (hbad : 11 * ((A.product A).filter
      (fun z => z.1 - z.2 ∉ P)).card ≤ A.card ^ 2) :
    8 * A.card ^ 3 ≤ 11 * ((A.product (A.product A)).filter
      (fun z => z.1 - z.2.1 ∈ P ∧ z.1 - z.2.2 ∈ P ∧
        z.2.1 - z.2.2 ∈ P)).card := by
  let U := A.product (A.product A)
  let B := (A.product A).filter (fun z => z.1 - z.2 ∉ P)
  let X := U.filter (fun z => z.1 - z.2.1 ∈ P ∧
    z.1 - z.2.2 ∈ P ∧ z.2.1 - z.2.2 ∈ P)
  let B₁ := U.filter (fun z => z.1 - z.2.1 ∉ P)
  let B₂ := U.filter (fun z => z.1 - z.2.2 ∉ P)
  let B₃ := U.filter (fun z => z.2.1 - z.2.2 ∉ P)
  change 11 * B.card ≤ A.card ^ 2 at hbad
  change 8 * A.card ^ 3 ≤ 11 * X.card
  have h₁ : B₁.card ≤ B.card * A.card := by
    rw [← card_product]
    refine card_le_card_of_injOn
      (fun z : ℤ × ℤ × ℤ => ((z.1, z.2.1), z.2.2)) ?_ ?_
    · intro z hz
      change z ∈ B₁ at hz
      change ((z.1, z.2.1), z.2.2) ∈ B.product A
      simp only [B₁, B, U, product_eq_sprod, mem_filter, mem_product] at hz ⊢
      tauto
    · rintro ⟨a, b, c⟩ _ ⟨d, e, f⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      tauto
  have h₂ : B₂.card ≤ B.card * A.card := by
    rw [← card_product]
    refine card_le_card_of_injOn
      (fun z : ℤ × ℤ × ℤ => ((z.1, z.2.2), z.2.1)) ?_ ?_
    · intro z hz
      change z ∈ B₂ at hz
      change ((z.1, z.2.2), z.2.1) ∈ B.product A
      simp only [B₂, B, U, product_eq_sprod, mem_filter, mem_product] at hz ⊢
      tauto
    · rintro ⟨a, b, c⟩ _ ⟨d, e, f⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      tauto
  have h₃ : B₃.card ≤ B.card * A.card := by
    rw [← card_product]
    refine card_le_card_of_injOn
      (fun z : ℤ × ℤ × ℤ => ((z.2.1, z.2.2), z.1)) ?_ ?_
    · intro z hz
      change z ∈ B₃ at hz
      change ((z.2.1, z.2.2), z.1) ∈ B.product A
      simp only [B₃, B, U, product_eq_sprod, mem_filter, mem_product] at hz ⊢
      tauto
    · rintro ⟨a, b, c⟩ _ ⟨d, e, f⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      tauto
  have hcover : U ⊆ X ∪ (B₁ ∪ (B₂ ∪ B₃)) := by
    intro z hz
    simp only [mem_union, X, B₁, B₂, B₃, mem_filter, hz, true_and]
    tauto
  have hU : U.card = A.card ^ 3 := by
    simp only [U, product_eq_sprod, card_product]
    ring
  have hcount : A.card ^ 3 ≤ X.card + 3 * (B.card * A.card) := by
    have hu := card_le_card hcover
    rw [hU] at hu
    have hv := card_union_le X (B₁ ∪ (B₂ ∪ B₃))
    have hw := card_union_le B₁ (B₂ ∪ B₃)
    have hz := card_union_le B₂ B₃
    omega
  have hbad' : 11 * (B.card * A.card) ≤ A.card ^ 3 := by
    calc
      _ = (11 * B.card) * A.card := by ring
      _ ≤ A.card ^ 2 * A.card := Nat.mul_le_mul_right _ hbad
      _ = _ := by ring
  omega

-- Each ordered pair of popular differences whose difference is popular
-- yields many witnesses in the mixed energy.
theorem popular_energy (A : Finset ℤ) :
    let D := (A.product A).image (fun z => z.1 - z.2)
    let P := D.filter (fun x => A.card ^ 2 ≤
      11 * D.card * ((A.product A).filter (fun z => z.1 - z.2 = x)).card)
    let T := (P.product P).filter (fun z => z.2 - z.1 ∈ P)
    let E := ((A.product P).product (A.product P)).filter
      (fun z => z.1.1 - z.1.2 = z.2.1 - z.2.2)
    A.card ^ 2 * T.card ≤ 11 * D.card * E.card := by
  dsimp only
  let D := (A.product A).image (fun z => z.1 - z.2)
  let P := D.filter (fun x => A.card ^ 2 ≤
    11 * D.card * ((A.product A).filter (fun z => z.1 - z.2 = x)).card)
  let T := (P.product P).filter (fun z => z.2 - z.1 ∈ P)
  let E := ((A.product P).product (A.product P)).filter
    (fun z => z.1.1 - z.1.2 = z.2.1 - z.2.2)
  let Q := (T.product (A.product A)).filter
    (fun z => z.2.1 - z.2.2 = z.1.2 - z.1.1)
  change A.card ^ 2 * T.card ≤ 11 * D.card * E.card
  have hmap : (↑Q : Set ((ℤ × ℤ) × (ℤ × ℤ))).MapsTo
      Prod.fst (↑T : Set (ℤ × ℤ)) := by
    intro z hz
    change z ∈ Q at hz
    exact (mem_product.mp (mem_filter.mp hz).1).1
  have hQ : Q.card = ∑ t ∈ T,
      ((A.product A).filter (fun z => z.1 - z.2 = t.2 - t.1)).card := by
    calc
      Q.card = ∑ t ∈ T, (Q.filter (fun z => z.1 = t)).card :=
        card_eq_sum_card_fiberwise hmap
      _ = _ := by
        apply sum_congr rfl
        intro t ht
        have hprod :
            Q.filter (fun z => z.1 = t) =
              ({t} : Finset (ℤ × ℤ)).product
                ((A.product A).filter (fun z => z.1 - z.2 = t.2 - t.1)) := by
          ext z
          simp only [Q, product_eq_sprod, mem_filter, mem_product, mem_singleton]
          constructor
          · rintro ⟨⟨⟨_, hz⟩, h⟩, rfl⟩
            exact ⟨rfl, hz, h⟩
          · rintro ⟨rfl, hz, h⟩
            exact ⟨⟨⟨ht, hz⟩, h⟩, rfl⟩
        rw [hprod, product_eq_sprod, card_product, card_singleton, one_mul]
  have hQE : Q.card ≤ E.card := by
    refine card_le_card_of_injOn
      (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
        ((z.2.1, z.1.2), (z.2.2, z.1.1))) ?_ ?_
    · intro z hz
      change z ∈ Q at hz
      change ((z.2.1, z.1.2), (z.2.2, z.1.1)) ∈ E
      simp only [Q, T, E, product_eq_sprod, mem_filter, mem_product] at hz ⊢
      rcases hz with ⟨⟨⟨⟨hp₁,hp₂⟩,_⟩,ha,hb⟩,he⟩
      exact ⟨⟨⟨ha,hp₂⟩,hb,hp₁⟩,by omega⟩
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _ ⟨⟨e, f⟩, ⟨g, h⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq ⊢
      tauto
  have hlocal (t : ℤ × ℤ) (ht : t ∈ T) :
      A.card ^ 2 ≤ 11 * D.card *
        ((A.product A).filter (fun z => z.1 - z.2 = t.2 - t.1)).card := by
    have hp : t.2 - t.1 ∈ P := (mem_filter.mp ht).2
    exact (mem_filter.mp hp).2
  calc
    A.card ^ 2 * T.card = ∑ _t ∈ T, A.card ^ 2 := by
      simp [mul_comm]
    _ ≤ ∑ t ∈ T, 11 * D.card *
        ((A.product A).filter (fun z => z.1 - z.2 = t.2 - t.1)).card :=
      sum_le_sum hlocal
    _ = 11 * D.card * Q.card := by rw [hQ, mul_sum]
    _ ≤ 11 * D.card * E.card := Nat.mul_le_mul_left _ hQE

-- Integer-only form of the lower mixed-energy bound before applying
-- any convexity or incidence estimate.
theorem mixed_energy_lower (A : Finset ℤ) :
    let D := (A.product A).image (fun z => z.1 - z.2)
    let P := D.filter (fun x => A.card ^ 2 ≤
      11 * D.card * ((A.product A).filter (fun z => z.1 - z.2 = x)).card)
    let W := ((A.product A).product ((A.product A).product (A.product A))).filter
      (fun z => z.1.1 - z.1.2 = z.2.1.1 - z.2.1.2 ∧
        z.1.1 - z.1.2 = z.2.2.1 - z.2.2.2)
    let E := ((A.product P).product (A.product P)).filter
      (fun z => z.1.1 - z.1.2 = z.2.1 - z.2.2)
    64 * A.card ^ 8 ≤ 1331 * D.card * W.card * E.card := by
  dsimp only
  let D := (A.product A).image (fun z => z.1 - z.2)
  let P := D.filter (fun x => A.card ^ 2 ≤
    11 * D.card * ((A.product A).filter (fun z => z.1 - z.2 = x)).card)
  let X := (A.product (A.product A)).filter
    (fun z => z.1 - z.2.1 ∈ P ∧ z.1 - z.2.2 ∈ P ∧ z.2.1 - z.2.2 ∈ P)
  let T := (P.product P).filter (fun z => z.2 - z.1 ∈ P)
  let W := ((A.product A).product ((A.product A).product (A.product A))).filter
    (fun z => z.1.1 - z.1.2 = z.2.1.1 - z.2.1.2 ∧
      z.1.1 - z.1.2 = z.2.2.1 - z.2.2.2)
  let E := ((A.product P).product (A.product P)).filter
    (fun z => z.1.1 - z.1.2 = z.2.1 - z.2.2)
  change 64 * A.card ^ 8 ≤ 1331 * D.card * W.card * E.card
  have hbad : 11 * ((A.product A).filter
      (fun z => z.1 - z.2 ∉ P)).card ≤ A.card ^ 2 :=
    unpopular_pairs A
  have hX : 8 * A.card ^ 3 ≤ 11 * X.card := good_triples A P hbad
  have hT : X.card ^ 2 ≤ T.card * W.card := triple_projection A P
  have hE : A.card ^ 2 * T.card ≤ 11 * D.card * E.card := popular_energy A
  have hsq : (8 * A.card ^ 3) ^ 2 ≤ (11 * X.card) ^ 2 :=
    Nat.pow_le_pow_left hX 2
  calc
    64 * A.card ^ 8 = A.card ^ 2 * (8 * A.card ^ 3) ^ 2 := by ring
    _ ≤ A.card ^ 2 * (11 * X.card) ^ 2 := Nat.mul_le_mul_left _ hsq
    _ = (121 * A.card ^ 2) * X.card ^ 2 := by ring
    _ ≤ (121 * A.card ^ 2) * (T.card * W.card) :=
      Nat.mul_le_mul_left _ hT
    _ = (121 * W.card) * (A.card ^ 2 * T.card) := by ring
    _ ≤ (121 * W.card) * (11 * D.card * E.card) :=
      Nat.mul_le_mul_left _ hE
    _ = _ := by ring


-- Common rectangle-counting argument for Proposition 6.1 and (6.6).
-- R is the incidence relation b+t in A.  Two applications of the
-- projection inequality give a fourth power of the number of incidences.
-- The last collision injects into a mixed third-order energy count.
theorem rectangle_count (A B T : Finset ℤ) :
    let R := (B.product T).filter (fun z => z.1 + z.2 ∈ A)
    let D := (A.product A).image (fun z => z.1 - z.2)
    let U := (T.product T).filter (fun z => z.1 - z.2 ∈ D)
    let W := ((B.product B).product ((A.product A).product (A.product A))).filter
      (fun z => z.1.1 - z.1.2 = z.2.1.1 - z.2.1.2 ∧
        z.1.1 - z.1.2 = z.2.2.1 - z.2.2.2)
    R.card ^ 4 ≤ B.card ^ 2 * U.card * W.card := by
  dsimp only
  let R := (B.product T).filter (fun z => z.1 + z.2 ∈ A)
  let D := (A.product A).image (fun z => z.1 - z.2)
  let U := (T.product T).filter (fun z => z.1 - z.2 ∈ D)
  let W := ((B.product B).product ((A.product A).product (A.product A))).filter
    (fun z => z.1.1 - z.1.2 = z.2.1.1 - z.2.1.2 ∧
      z.1.1 - z.1.2 = z.2.2.1 - z.2.2.2)
  let C := (R.product R).filter (fun z => z.1.1 = z.2.1)
  let f : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ := fun z => (z.1.2, z.2.2)
  let Q := (C.product C).filter (fun z => f z.1 = f z.2)
  change R.card ^ 4 ≤ B.card ^ 2 * U.card * W.card
  have hB : ∀ x ∈ R, x.1 ∈ B := by
    intro x hx
    exact (mem_product.mp (mem_filter.mp hx).1).1
  have hC : R.card ^ 2 ≤ B.card * C.card :=
    projection_count R B Prod.fst hB
  have hf : ∀ z ∈ C, f z ∈ U := by
    intro z hz
    obtain ⟨hm, he⟩ := mem_filter.mp hz
    obtain ⟨h₁, h₂⟩ := mem_product.mp hm
    obtain ⟨h₁m, ha₁⟩ := mem_filter.mp h₁
    obtain ⟨h₂m, ha₂⟩ := mem_filter.mp h₂
    change (z.1.2, z.2.2) ∈ U
    refine mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_product.mp h₁m).2, (mem_product.mp h₂m).2⟩, ?_⟩
    change z.1.2 - z.2.2 ∈ D
    apply mem_image.mpr
    refine ⟨(z.1.1 + z.1.2, z.2.1 + z.2.2),
      mem_product.mpr ⟨ha₁, ha₂⟩, ?_⟩
    change z.1.1 + z.1.2 - (z.2.1 + z.2.2) = z.1.2 - z.2.2
    omega
  have hQ : C.card ^ 2 ≤ U.card * Q.card :=
    projection_count C U f hf
  let g : (((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))) →
      (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
    fun z =>
      ((z.1.1.1, z.2.1.1),
       (z.1.1.1 + z.1.1.2, z.2.1.1 + z.2.1.2),
       (z.1.2.1 + z.1.2.2, z.2.2.1 + z.2.2.2))
  have hg : (↑Q : Set (((ℤ × ℤ) × (ℤ × ℤ)) ×
      ((ℤ × ℤ) × (ℤ × ℤ)))).MapsTo g ↑W := by
    intro z hz
    change z ∈ Q at hz
    change g z ∈ W
    simp only [Q, C, R, f, product_eq_sprod, mem_filter, mem_product, Prod.mk.injEq] at hz
    simp only [W, g, product_eq_sprod, mem_filter, mem_product]
    rcases hz with ⟨⟨hleft, hright⟩, ht₁, ht₂⟩
    rcases hleft with ⟨⟨⟨⟨hb₁, _⟩, ha₁⟩, ⟨⟨_, _⟩, ha₂⟩⟩, he₁⟩
    rcases hright with ⟨⟨⟨⟨hb₂, _⟩, ha₃⟩, ⟨⟨_, _⟩, ha₄⟩⟩, he₂⟩
    exact ⟨⟨⟨hb₁, hb₂⟩, ⟨ha₁, ha₃⟩, ha₂, ha₄⟩,
      by omega, by omega⟩
  have hgi : (↑Q : Set (((ℤ × ℤ) × (ℤ × ℤ)) ×
      ((ℤ × ℤ) × (ℤ × ℤ)))).InjOn g := by
    rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f'⟩,⟨h,i⟩⟩⟩ hx
      ⟨⟨⟨a',b'⟩,⟨c',d'⟩⟩,⟨⟨e',f''⟩,⟨h',i'⟩⟩⟩ hy he
    change _ ∈ Q at hx hy
    simp only [Q, C, f, product_eq_sprod, mem_filter, mem_product, Prod.mk.injEq] at hx hy
    simp only [g, Prod.mk.injEq] at he ⊢
    omega
  have hW : Q.card ≤ W.card := card_le_card_of_injOn g hg hgi
  calc
    R.card ^ 4 = (R.card ^ 2) ^ 2 := by ring
    _ ≤ (B.card * C.card) ^ 2 := Nat.pow_le_pow_left hC 2
    _ = B.card ^ 2 * C.card ^ 2 := by ring
    _ ≤ B.card ^ 2 * (U.card * Q.card) := Nat.mul_le_mul_left _ hQ
    _ ≤ B.card ^ 2 * (U.card * W.card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW)
    _ = _ := by ring

end Erdos423Draft
