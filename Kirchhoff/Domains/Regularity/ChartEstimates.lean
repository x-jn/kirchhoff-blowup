module

public import Kirchhoff.Domains.Regularity.Patch
public import Kirchhoff.Domains.Commutator.Direction

/-!
# Local estimates for the real Dirichlet eigenbasis

The localized differences are constructed from the actual graph. The estimates
hold in a single fixed patch, simultaneously for the full eigenbasis. A bound
may depend on the derivative word and the chart.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Regularity

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d}

/-- Every weak derivative has a square-integrable representative on the
inner patch, with a norm bounded by a polynomial in the frequency. -/
theorem chartEstimates (c : Chart Ω p) (hΩ : SmoothBounded Ω) (B : DirichletBasis Ω)
    (w : List (Fin d)) :
    ∃ f : B.ι → H Ω, Poly B.ν f ∧ ∀ i,
      Weak.jet w (Weak.ofL2 (patch c hΩ.isOpen) (B.basis i)) =
        Weak.ofL2 (patch c hΩ.isOpen) (f i) :=
  estimates_of_directions (S := scheme Ω hΩ.isOpen) c hΩ B rfl
    (fun k hk => ⟨c.direction hΩ.isOpen k hk, c.direction_target hΩ.isOpen k hk⟩) w

end Kirchhoff.Domains.Regularity
