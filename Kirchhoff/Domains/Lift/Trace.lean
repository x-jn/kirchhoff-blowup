module

public import Kirchhoff.Domains.Lift.Powers
public import Kirchhoff.Domains.Reconstruction.Joint

@[expose] public section

/-!
# Smooth representatives of the terminal state

The terminal coefficients are rapidly decreasing in their own right.
We apply the closed-cylinder series estimate to a constant family. This
does not require any uniform control of high norms up to the blow-up time.
-/

noncomputable section

namespace Kirchhoff.Domains.DirichletBasis

open Set RealModes MeasureTheory
open scoped ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {B : DirichletBasis Ω}
  {f : B.ι → Space d → ℝ} {e : ℕ ↪ B.ι}

private theorem stationary {a : ℕ → ℝ} (ha : RapidOn 1 (fun _ => a)) (k : ℕ) :
    TimeJet.Jet 1 k (fun _ => a) := by
  induction k generalizing a with
  | zero => exact ha
  | succ k ih =>
    have h0 : RapidOn 1 (fun _ _ => 0) := (ha.const_mul 0).congr fun _ _ _ => zero_mul _
    exact ⟨ha, fun _ _ => 0, fun _ _ _ => hasDerivWithinAt_const .., ih h0⟩

/-- Spatial smoothness of a single rapidly decreasing expansion. -/
theorem Regular.smooth_static (h : B.Regular f) (hΩ : SmoothBounded Ω)
    (o : Orbit (B.ν ∘ e)) {a : ℕ → ℝ} (ha : RapidOn 1 (fun _ => a)) :
    ContDiffOn ℝ ∞ (B.series e f a) (closure Ω) := by
  have hs := h.smooth_series hΩ o (stationary ha)
  have hg : ContDiffOn ℝ ∞ (fun x : Space d => ((0 : ℝ), x)) (closure Ω) :=
    contDiffOn_const.prodMk contDiffOn_id
  exact hs.comp hg (fun _ hx => ⟨⟨le_rfl, zero_lt_one⟩, hx⟩)

/-- The two components of the physical weak limit have smooth,
zero-boundary representatives in the same selected family. -/
theorem Regular.smooth_trace (h : B.Regular f) (hΩ : SmoothBounded Ω)
    (o : Orbit (B.ν ∘ e)) :
    ∃ u v : Space d → ℝ, ContDiffOn ℝ ∞ u (closure Ω) ∧ ContDiffOn ℝ ∞ v (closure Ω) ∧
      (∀ x ∈ frontier Ω, u x = 0 ∧ v x = 0) ∧
      (V.val (B.state e o.p o.q).1 : Space d → ℝ) =ᵐ[μ Ω] u ∧
      ((B.state e o.p o.q).2 : Space d → ℝ) =ᵐ[μ Ω] v := by
  have hp : Summable o.p := o.rapidP.summable ⟨le_rfl, zero_lt_one⟩
  have hq : Summable o.q := o.rapidQ.summable ⟨le_rfl, zero_lt_one⟩
  let a := fun n => o.p n / B.ν (e n)
  have hr : RapidOn 1 (fun _ => a) := o.rapid_div_freq o.rapidP
  refine ⟨B.series e f a, B.series e f o.q, h.smooth_static hΩ o hr,
    h.smooth_static hΩ o o.rapidQ, fun _ hx => ⟨h.series_zero e _ hx, h.series_zero e _ hx⟩,
    ?_, B.liftH_ae e f h.ae hq⟩
  rw [B.val_state e o.bounds hp]
  exact B.liftH_ae e f h.ae (B.summable_div e o.bounds hp)

end Kirchhoff.Domains.DirichletBasis
