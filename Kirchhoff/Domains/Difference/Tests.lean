module

public import Kirchhoff.Domains.Difference.Transport

/-!
# Local differences on smooth compactly supported functions

The forward difference places its cutoff outside the pullback. For the
adjoint it is inside. Both outputs are tests under the same condition
on the shifted support, independent of the input test.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Chart

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d} (c : Chart Ω p)

def Safe (k : Fin d) (h : ℝ) : Prop :=
  ∀ x ∈ tsupport c.cutoff, c.shift k h x ∈ Ω ↔ x ∈ Ω

theorem eventually_safe {k : Fin d} (hk : k ≠ c.i) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), c.Safe k h := by
  filter_upwards [(c.eventually_shift_mem hk c.compact_cutoff
    c.inside_cutoff).filter_mono nhdsWithin_le_nhds] with h hh x hx
  exact (hh x hx).2

variable {k : Fin d} {h : ℝ}

def stepTest (hh : c.Safe k h) (φ : Test Ω) : Test Ω where
  f x := c.cutoff x * (h⁻¹ * (φ.f (c.shift k h x) - φ.f x))
  smooth := c.smooth_cutoff.mul (contDiff_const.mul
    ((φ.smooth.comp (c.smooth_shift k h)).sub φ.smooth))
  compact := c.compact_cutoff.mul_right
  inside := by
    intro x hx
    have ha : x ∈ tsupport c.cutoff := tsupport_mul_subset_left hx
    have hm : x ∈ tsupport (fun y => φ.f (c.shift k h y) - φ.f y) :=
      tsupport_mul_subset_right (tsupport_mul_subset_right hx)
    rcases tsupport_sub (φ.f ∘ c.shift k h) φ.f hm with h₁|h₁
    · exact (hh x ha).mp (φ.inside (tsupport_comp_subset_preimage φ.f
        (c.smooth_shift k h).continuous h₁))
    · exact φ.inside h₁

def backTest (hh : c.Safe k h) (φ : Test Ω) : Test Ω where
  f x := h⁻¹ * (c.cutoff (c.shift k (-h) x) * φ.f (c.shift k (-h) x) -
    c.cutoff x * φ.f x)
  smooth := contDiff_const.mul
    (((c.smooth_cutoff.mul φ.smooth).comp (c.smooth_shift k (-h))).sub
      (c.smooth_cutoff.mul φ.smooth))
  compact := by
    have ha : HasCompactSupport (c.cutoff * φ.f) := c.compact_cutoff.mul_right
    exact ((ha.comp_homeomorph (c.shiftHomeomorph k (-h))).sub ha).mul_left
  inside := by
    intro x hx
    have hm : x ∈ tsupport (fun y =>
        (c.cutoff * φ.f) (c.shift k (-h) y) - (c.cutoff * φ.f) y) :=
      tsupport_mul_subset_right hx
    rcases tsupport_sub ((c.cutoff * φ.f) ∘ c.shift k (-h)) (c.cutoff * φ.f) hm with h₁|h₁
    · have hs : c.shift k (-h) x ∈ tsupport (c.cutoff * φ.f) :=
        tsupport_comp_subset_preimage _ (c.smooth_shift k (-h)).continuous h₁
      have ht := (hh _ (tsupport_mul_subset_left hs)).mpr
        (φ.inside (tsupport_mul_subset_right hs))
      rwa [c.shift_shift_neg] at ht
    · exact φ.inside (tsupport_mul_subset_right h₁)

private theorem pd_mul (j : Fin d) (x : Space d) {f g : Space d → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    partialD j (fun y => f y * g y) x = f x * partialD j g x + g x * partialD j f x := by
  rw [partialD, fderiv_fun_mul (hf x) (hg x)]
  rfl

private theorem pd_scale (j : Fin d) (x : Space d) (a : ℝ) {f : Space d → ℝ}
    (hf : Differentiable ℝ f) :
    partialD j (fun y => a * f y) x = a * partialD j f x := by
  rw [partialD, fderiv_const_mul (hf x)]
  rfl

private theorem pd_sub (j : Fin d) (x : Space d) {f g : Space d → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    partialD j (fun y => f y - g y) x = partialD j f x - partialD j g x := by
  rw [partialD, fderiv_fun_sub (hf x) (hg x)]
  rfl

theorem partialD_stepTest (hh : c.Safe k h) (φ : Test Ω) (j : Fin d) (x : Space d) :
    partialD j (c.stepTest hh φ).f x =
      c.cutoff x * (h⁻¹ * (partialD j φ.f (c.shift k h x) - partialD j φ.f x)) +
      (c.cutoff x * c.dq k j h x) * partialD c.i φ.f (c.shift k h x) +
      partialD j c.cutoff x * (h⁻¹ * (φ.f (c.shift k h x) - φ.f x)) := by
  have ha := c.smooth_cutoff.differentiable (by simp)
  have hf := φ.smooth.differentiable (by simp)
  have hs : Differentiable ℝ (fun y => φ.f (c.shift k h y)) :=
    hf.comp ((c.smooth_shift k h).differentiable (by simp))
  have hd : Differentiable ℝ (fun y => φ.f (c.shift k h y) - φ.f y) := hs.sub hf
  simp only [stepTest]
  rw [pd_mul j x ha (hd.const_mul _), pd_scale j x _ hd, pd_sub j x hs hf,
    c.partialD_comp_shift k j h x (hf _), c.dq_eq_shift]
  ring

theorem partialD_backTest (hh : c.Safe k h) (φ : Test Ω) (j : Fin d) (x : Space d) :
    partialD j (c.backTest hh φ).f x =
      h⁻¹ * (c.cutoff (c.shift k (-h) x) * partialD j φ.f (c.shift k (-h) x) -
        c.cutoff x * partialD j φ.f x) +
      h⁻¹ * (partialD j c.cutoff (c.shift k (-h) x) * φ.f (c.shift k (-h) x) -
        partialD j c.cutoff x * φ.f x) -
      ((c.cutoff (c.shift k (-h) x) * c.dq k j h (c.shift k (-h) x)) *
          partialD c.i φ.f (c.shift k (-h) x) +
        (partialD c.i c.cutoff (c.shift k (-h) x) * c.dq k j h (c.shift k (-h) x)) *
          φ.f (c.shift k (-h) x)) := by
  have ha := c.smooth_cutoff.differentiable (by simp)
  have hf := φ.smooth.differentiable (by simp)
  have hp : Differentiable ℝ (fun y => c.cutoff y * φ.f y) := ha.mul hf
  have hs : Differentiable ℝ (fun y => c.cutoff (c.shift k (-h) y) * φ.f (c.shift k (-h) y)) :=
    hp.comp ((c.smooth_shift k (-h)).differentiable (by simp))
  have hd : Differentiable ℝ (fun y => c.cutoff (c.shift k (-h) y) * φ.f (c.shift k (-h) y) -
      c.cutoff y * φ.f y) := hs.sub hp
  simp only [backTest]
  rw [pd_scale j x _ hd, pd_sub j x hs hp,
    c.partialD_comp_shift k j (-h) x (f := fun y => c.cutoff y * φ.f y) (hp _),
    pd_mul j _ ha hf, pd_mul c.i _ ha hf, pd_mul j _ ha hf, c.dq_eq_shift, c.shift_shift_neg]
  ring

end Kirchhoff.Domains.Chart
