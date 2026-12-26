module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-!
# Volume preservation for a shear

The increment in direction `v` is constant on lines parallel to `v`. The derivative
is a transvection, so the global change of variables has unit Jacobian.
-/

noncomputable section

namespace Kirchhoff.Domains.Shear

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} {g : E → ℝ}

theorem hasDerivAt_line (x v : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x

theorem fderiv_zero (hg : Differentiable ℝ g)
    (hf : ∀ x : E, ∀ t : ℝ, g (x + t • v) = g x) (x : E) :
    fderiv ℝ g x v = 0 := by
  have h := (hg _).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_line x v 0)
  simp only [Function.comp_def, hf, zero_smul, add_zero] at h
  exact h.unique (hasDerivAt_const _ _)

theorem fderiv_flat (hg : Differentiable ℝ g)
    (hf : ∀ x : E, ∀ t : ℝ, g (x + t • v) = g x) (x : E) (t : ℝ) :
    fderiv ℝ g (x + t • v) = fderiv ℝ g x := by
  have h := (hg _).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (t • v))
  simpa only [Function.comp_def, id_eq, hf, ContinuousLinearMap.comp_id] using h.fderiv.symm

theorem hasFDerivAt_shear (hg : Differentiable ℝ g) (v x : E) :
    HasFDerivAt (fun y => y + g y • v)
      (ContinuousLinearMap.id ℝ E + (fderiv ℝ g x).smulRight v) x :=
  (hasFDerivAt_id x).add ((hg x).hasFDerivAt.smul_const v)

variable [FiniteDimensional ℝ E]

theorem det_shear (hg : Differentiable ℝ g)
    (hf : ∀ x : E, ∀ t : ℝ, g (x + t • v) = g x) (x : E) :
    (ContinuousLinearMap.id ℝ E + (fderiv ℝ g x).smulRight v).det = 1 := by
  change (LinearMap.transvection (fderiv ℝ g x).toLinearMap v).det = 1
  rw [LinearMap.transvection.det]
  exact add_eq_left.mpr (fderiv_zero hg hf x)

variable [MeasurableSpace E] [BorelSpace E]

/-- A global vertical change of coordinates preserves every additive Haar measure. -/
theorem measurePreserving (m : Measure E) [m.IsAddHaarMeasure] (hg : Differentiable ℝ g)
    (hf : ∀ x : E, ∀ t : ℝ, g (x + t • v) = g x) :
    MeasurePreserving (fun x => x + g x • v) m m := by
  let F : E → E := fun x => x + g x • v
  let G : E → E := fun x => x + (-g x) • v
  have hL : Function.LeftInverse G F := by
    intro x
    simp [G, F, hf]
  have hR : Function.LeftInverse F G := by
    intro x
    simp only [G, F, hf]
    simp
  refine ⟨(continuous_id.add (hg.continuous.smul continuous_const)).measurable, ?_⟩
  have h := map_withDensity_abs_det_fderiv_eq_addHaar m MeasurableSet.univ.nullMeasurableSet
    (fun x _ => (hasFDerivAt_shear hg v x).hasFDerivWithinAt) hL.injective.injOn
  have hden : (fun x => ENNReal.ofReal |(ContinuousLinearMap.id ℝ E +
      (fderiv ℝ g x).smulRight v).det|) = (1 : E → ENNReal) := by
    funext x
    simp [det_shear hg hf]
  rw [hden, withDensity_one, Measure.restrict_univ, image_univ, hR.surjective.range_eq,
    Measure.restrict_univ] at h
  exact h

end Kirchhoff.Domains.Shear
