module

public import Kirchhoff.Domains.Difference.Extension
public import Kirchhoff.Domains.Shear.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# The isometric shear group and the two signed differences

The normalization in the adjoint difference has the same denominator as
the forward one. Only the direction of the pullback is reversed.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Chart

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace Topology

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d} (c : Chart Ω p)

/-- Pullback on ambient functions. No boundary condition is needed here. -/
def pull (k : Fin d) (h : ℝ) : Full d →ₗᵢ[ℝ] Full d :=
  Lp.compMeasurePreservingₗᵢ ℝ (c.shift k h) (c.measurePreserving_shift k h)

theorem pull_ae (k : Fin d) (h : ℝ) (f : Full d) :
    c.pull k h f =ᵐ[volume] fun x => f (c.shift k h x) :=
  Lp.coeFn_compMeasurePreserving _ _

theorem pull_ae_of (k : Fin d) (h : ℝ) {f : Full d} {F : Space d → ℝ}
    (hf : f =ᵐ[volume] F) :
    c.pull k h f =ᵐ[volume] fun x => F (c.shift k h x) :=
  (c.pull_ae k h f).trans ((c.measurePreserving_shift k h).quasiMeasurePreserving.ae_eq_comp hf)

theorem pull_continuous (k : Fin d) (f : Full d) :
    Continuous (fun h => c.pull k h f) := by
  let s : ℝ → C(Space d, Space d) := fun h => ⟨c.shift k h, (c.smooth_shift k h).continuous⟩
  have hs : Continuous s :=
    ContinuousMap.continuous_of_continuous_uncurry s (c.smooth_shift_joint k).continuous
  exact (continuous_const (y := f)).compMeasurePreservingLp hs
    (fun h => c.measurePreserving_shift k h) (by simp)

@[simp] theorem pull_zero (k : Fin d) (f : Full d) : c.pull k 0 f = f := by
  apply Lp.ext
  simpa only [c.shift_zero] using c.pull_ae k 0 f

theorem pull_add (k : Fin d) (s t : ℝ) (f : Full d) :
    c.pull k (s + t) f = c.pull k t (c.pull k s f) := by
  apply Lp.ext
  refine (c.pull_ae k (s + t) f).trans ?_
  simpa only [c.shift_add] using (c.pull_ae_of k t (c.pull_ae k s f)).symm

@[simp] theorem pull_neg_pull (k : Fin d) (h : ℝ) (f : Full d) :
    c.pull k (-h) (c.pull k h f) = f := by
  rw [← c.pull_add, add_neg_cancel, c.pull_zero]

@[simp] theorem pull_pull_neg (k : Fin d) (h : ℝ) (f : Full d) :
    c.pull k h (c.pull k (-h) f) = f := by
  rw [← c.pull_add, neg_add_cancel, c.pull_zero]

theorem pull_inner (k : Fin d) (h : ℝ) (f g : Full d) :
    ⟪c.pull k h f, g⟫_ℝ = ⟪f, c.pull k (-h) g⟫_ℝ := by
  rw [← (c.pull k h).inner_map_map f (c.pull k (-h) g), c.pull_pull_neg]

/-- Quotient of a component of the shear gradient. -/
def dq (k j : Fin d) (h : ℝ) (x : Space d) :=
  h⁻¹ * (partialD j c.g (x + h • dir k) - partialD j c.g x)

theorem dq_continuous (k j : Fin d) (h : ℝ) : Continuous (c.dq k j h) := by
  have hg : Continuous (partialD j c.g) :=
    ((c.smooth.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := dir j))).continuous
  exact continuous_const.mul ((hg.comp (continuous_id.add continuous_const)).sub hg)

theorem dq_eq_shift (k j : Fin d) (h : ℝ) (x : Space d) :
    c.dq k j h x = h⁻¹ * (partialD j c.g (c.shift k h x) - partialD j c.g x) := by
  rw [dq, c.partialD_shift]

def delta (k : Fin d) (h : ℝ) (f : Full d) : Full d :=
  h⁻¹ • (c.pull k h f - f)

def deltaAdj (k : Fin d) (h : ℝ) (f : Full d) : Full d :=
  h⁻¹ • (c.pull k (-h) f - f)

theorem delta_inner (k : Fin d) (h : ℝ) (f g : Full d) :
    ⟪c.delta k h f, g⟫_ℝ = ⟪f, c.deltaAdj k h g⟫_ℝ := by
  rw [delta, deltaAdj, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, c.pull_inner]

theorem delta_ae_of (k : Fin d) (h : ℝ) {f : Full d} {F : Space d → ℝ}
    (hf : f =ᵐ[volume] F) :
    c.delta k h f =ᵐ[volume] fun x => h⁻¹ * (F (c.shift k h x) - F x) := by
  filter_upwards [Lp.coeFn_smul h⁻¹ (c.pull k h f - f), Lp.coeFn_sub (c.pull k h f) f,
    c.pull_ae_of k h hf, hf] with x h₁ h₂ hx hu
  simp only [delta, h₁, Pi.smul_apply, smul_eq_mul, h₂, Pi.sub_apply, hx, hu]

theorem deltaAdj_ae_of (k : Fin d) (h : ℝ) {f : Full d} {F : Space d → ℝ}
    (hf : f =ᵐ[volume] F) :
    c.deltaAdj k h f =ᵐ[volume] fun x => h⁻¹ * (F (c.shift k (-h) x) - F x) := by
  filter_upwards [Lp.coeFn_smul h⁻¹ (c.pull k (-h) f - f), Lp.coeFn_sub (c.pull k (-h) f) f,
    c.pull_ae_of k (-h) hf, hf] with x h₁ h₂ hx hu
  simp only [deltaAdj, h₁, Pi.smul_apply, smul_eq_mul, h₂, Pi.sub_apply, hx, hu]

end Kirchhoff.Domains.Chart
