import Mathlib

open Set

namespace Erdos423Draft

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def planePoint (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x,y]

@[simp] theorem planePoint_zero (x y : ℝ) :
    planePoint x y 0 = x := rfl

@[simp] theorem planePoint_one (x y : ℝ) :
    planePoint x y 1 = y := rfl

theorem planePoint_coords (z : Plane) :
    planePoint (z 0) (z 1) = z := by
  ext i
  fin_cases i <;> simp

theorem continuous_planePoint {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => planePoint (f x) (g x)) := by
  unfold planePoint
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg

-- The closed graph of a function restricted to one consecutive-point
-- interval, with the same Euclidean plane used by the upstream theorem.
def graphArc (f : ℝ → ℝ) (l r : ℝ) : Set Plane :=
  {z | l ≤ z 0 ∧ z 0 ≤ r ∧ z 1 = f (z 0)}

def arcAbscissa (l r : ℝ) (t : unitInterval) : ℝ :=
  l + (r-l) * (t : ℝ)

theorem arcAbscissa_mem {l r : ℝ} (hlr : l ≤ r) (t : unitInterval) :
    arcAbscissa l r t ∈ Icc l r := by
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  have hd : 0 ≤ r-l := sub_nonneg.mpr hlr
  have h0 := mul_nonneg hd ht0
  have h1 := mul_le_mul_of_nonneg_left ht1 hd
  change l ≤ l + (r-l)*(t : ℝ) ∧ l + (r-l)*(t : ℝ) ≤ r
  constructor <;> linarith

theorem arcAbscissa_injective {l r : ℝ} (hlr : l < r) :
    Function.Injective (arcAbscissa l r) := by
  intro t u he
  apply Subtype.ext
  change l + (r-l)*(t : ℝ) = l + (r-l)*(u : ℝ) at he
  have hh : (r-l)*(t : ℝ) = (r-l)*(u : ℝ) := by linarith
  exact mul_left_cancel₀ (ne_of_gt (sub_pos.mpr hlr)) hh

theorem arcAbscissa_surj {l r x : ℝ} (hlr : l < r)
    (hx : x ∈ Icc l r) : ∃ t : unitInterval, arcAbscissa l r t = x := by
  have hd : 0 < r-l := sub_pos.mpr hlr
  let t : unitInterval := ⟨(x-l)/(r-l),
    div_nonneg (sub_nonneg.mpr hx.1) hd.le,
    (div_le_iff₀ hd).mpr (by linarith [hx.2])⟩
  refine ⟨t, ?_⟩
  change l + (r-l)*((x-l)/(r-l)) = x
  field_simp [ne_of_gt hd] <;> ring

-- No geometric theorem assumed here: explicitly parametrize the graph
-- by the closed unit interval and prove that its range is exactly the arc.
theorem graphArc_path (f : ℝ → ℝ) {l r : ℝ} (hlr : l < r)
    (hf : ContinuousOn f (Icc l r)) :
    ∃ γ : Path (planePoint l (f l)) (planePoint r (f r)),
      Function.Injective γ ∧ graphArc f l r = range γ := by
  have hab : Continuous (arcAbscissa l r) := by
    unfold arcAbscissa
    fun_prop
  have hfg : Continuous (fun t : unitInterval => f (arcAbscissa l r t)) := by
    apply hf.comp_continuous hab
    intro t
    exact arcAbscissa_mem hlr.le t
  let γ : Path (planePoint l (f l)) (planePoint r (f r)) :=
    { toFun := fun t => planePoint (arcAbscissa l r t) (f (arcAbscissa l r t))
      continuous_toFun := continuous_planePoint hab hfg
      source' := by
        have h : arcAbscissa l r 0 = l := by simp [arcAbscissa]
        rw [h]
      target' := by
        have h : arcAbscissa l r 1 = r := by simp [arcAbscissa]
        rw [h] }
  refine ⟨γ, ?_, ?_⟩
  · intro t u h
    apply arcAbscissa_injective hlr
    simpa [γ] using congrArg (fun z : Plane => z 0) h
  · ext z
    constructor
    · intro hz
      change l ≤ z 0 ∧ z 0 ≤ r ∧ z 1 = f (z 0) at hz
      obtain ⟨t, ht⟩ := arcAbscissa_surj hlr ⟨hz.1,hz.2.1⟩
      refine ⟨t, ?_⟩
      change planePoint (arcAbscissa l r t) (f (arcAbscissa l r t)) = z
      rw [ht, ← hz.2.2]
      exact planePoint_coords z
    · rintro ⟨t,rfl⟩
      change planePoint (arcAbscissa l r t) (f (arcAbscissa l r t)) ∈ graphArc f l r
      simp only [graphArc, mem_ofPred_eq, planePoint_zero, planePoint_one]
      exact ⟨(arcAbscissa_mem hlr.le t).1,(arcAbscissa_mem hlr.le t).2,True.intro⟩

end Erdos423Draft
