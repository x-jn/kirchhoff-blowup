module

public import Kirchhoff.Domains.Spectrum.Basis
public import Kirchhoff.RealModes.Orbit

@[expose] public section

/-!
# Reconstruction in a selected family of Dirichlet modes

A single representative for each mode serves at all derivative orders.
The weighted displacement and velocity are unscaled in the same coordinates
as the Dirichlet form.
-/

noncomputable section

namespace Kirchhoff.Domains.DirichletBasis

open Set MeasureTheory RealModes
open scoped ContDiff

variable {d : ℕ} {Ω : Set (Space d)}

/-- A smooth choice of representatives, with polynomial bounds in the
physical frequency for each order of spatial differentiation. -/
structure Regular (B : DirichletBasis Ω) (f : B.ι → Space d → ℝ) : Prop where
  ae : ∀ i, (B.basis i : Space d → ℝ) =ᵐ[μ Ω] f i
  smooth : ∀ i, ContDiffOn ℝ ∞ (f i) (closure Ω)
  bound : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ i, ∀ x ∈ closure Ω,
    ‖iteratedFDerivWithin ℝ k (f i) (closure Ω) x‖ ≤ C * (1 + |B.ν i|)^n
  boundary : ∀ i, ∀ x ∈ frontier Ω, f i x = 0
  equation : ∀ i, ∀ x ∈ Ω, negLap (f i) x = B.ν i ^ 2 * f i x

variable (B : DirichletBasis Ω) (e : ℕ ↪ B.ι) (f : B.ι → Space d → ℝ)

/-- The pointwise series in the selected orthonormal family. -/
def series (a : ℕ → ℝ) (x : Space d) : ℝ := ∑' n, a n * f (e n) x

/-- Displacement, obtained by dividing the weighted coefficient by its frequency. -/
def wave (o : Orbit (B.ν ∘ e)) (t : ℝ) : Space d → ℝ :=
  B.series e f (fun n => o.x t n / B.ν (e n))

/-- Velocity in the same coordinates. -/
def speed (o : Orbit (B.ν ∘ e)) (t : ℝ) : Space d → ℝ :=
  B.series e f (o.v t)

end Kirchhoff.Domains.DirichletBasis
