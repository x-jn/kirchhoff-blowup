module

public import Kirchhoff.Second.ApproxBasic
public import Kirchhoff.Second.Relative

@[expose] public section

/-! # Strong convergence on compact regular time intervals

Global finite-mode trajectories conserve their own energies. The relative
energy estimate therefore applies with one constant whenever their initial
states approach the same regular initial state.
-/

noncomputable section
namespace Kirchhoff.Second

open Set Filter
open scoped Topology

variable {τ : ℝ} {Y : ℝ → X} {Z : ℕ → ℝ → X}

/-- Uniform convergence measured by the square root of the sum of the
squared strain and velocity differences. -/
theorem Regular.uniform_gap (h : Regular τ Y) (hτ : 0 < τ)
    (hZ : ∀ j, Global (Z j)) (h0 : Tendsto (fun j => Z j 0) atTop (𝓝 (Y 0))) :
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ t ∈ Icc 0 τ, gap (Z j t) (Y t) < ε :=
  Approx.gap_of_stability (h.stability hτ) hZ h0

theorem Regular.uniform_convergence (h : Regular τ Y) (hτ : 0 < τ)
    (hZ : ∀ j, Global (Z j)) (h0 : Tendsto (fun j => Z j 0) atTop (𝓝 (Y 0))) :
    TendstoUniformlyOn Z Y atTop (Icc 0 τ) :=
  Approx.uniform_of_gap (h.uniform_gap hτ hZ h0)

theorem Regular.pointwise_convergence (h : Regular τ Y) (hτ : 0 < τ)
    (hZ : ∀ j, Global (Z j)) (h0 : Tendsto (fun j => Z j 0) atTop (𝓝 (Y 0))) :
    ∀ t ∈ Icc 0 τ, Tendsto (fun j => Z j t) atTop (𝓝 (Y t)) :=
  fun _ ht => (h.uniform_convergence hτ hZ h0).tendsto_at ht

theorem interior_convergence {T : ℝ} (hT : 0 < T)
    (h : ∀ τ ∈ Ico 0 T, Regular τ Y)
    (hZ : ∀ j, Global (Z j)) (h0 : Tendsto (fun j => Z j 0) atTop (𝓝 (Y 0))) :
    ∀ t ∈ Ico 0 T, Tendsto (fun j => Z j t) atTop (𝓝 (Y t)) :=
  Approx.interior_of_uniform hT fun τ hτ =>
    (h τ ⟨hτ.1.le, hτ.2⟩).uniform_convergence hτ.1 hZ h0

end Kirchhoff.Second
