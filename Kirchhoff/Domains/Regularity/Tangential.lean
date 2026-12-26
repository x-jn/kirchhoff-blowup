module

public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Tangential regularity by commutation

Consider an eigen-equation in a Hilbert form domain `V`, with inclusion
`J` into the mass space `H`. A first-order difference is allowed to be
unbounded on `V` as its step tends to zero. We assume convergence in
`H` and convergence of its form commutators. Differencing the weak
equation then gives a weak limit in `V`. The equation for the limit
involves only lower order terms of the same kind, so we may iterate.
All estimates are polynomial in one parameter shared by the family.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Regularity

open Filter
open scoped InnerProductSpace Topology

/-- Polynomial norm control uniform over a family. -/
def Poly {I E : Type} [SeminormedAddCommGroup E] (ρ : I → ℝ) (f : I → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ i, ‖f i‖ ≤ C * (1 + |ρ i|) ^ n

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The mass inclusion and an admissible class of bilinear forms. -/
structure Scheme (V H : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  J : V →L[ℝ] H
  forms : Set (V →L[ℝ] V →L[ℝ] ℝ)
  inner_mem : innerSL ℝ ∈ forms
  neg_mem : ∀ {B}, B ∈ forms → -B ∈ forms

/-- A localized difference, its mass adjoint, and the commutator rule. -/
structure Direction (S : Scheme V H) where
  step : ℝ → V → V
  back : ℝ → V → V
  target : V →L[ℝ] H
  lim : ∀ u, Tendsto (fun h => S.J (step h u)) (𝓝[≠] 0) (𝓝 (target u))
  adj : ∀ u v, ∀ᶠ h in 𝓝[≠] (0 : ℝ),
    ⟪S.J (step h u), S.J v⟫_ℝ = ⟪S.J u, S.J (back h v)⟫_ℝ
  comm : ∀ B ∈ S.forms, ∃ C ∈ S.forms, ∀ u v,
    Tendsto (fun h => B (step h u) v - B u (back h v)) (𝓝[≠] 0) (𝓝 (C u v))

end Kirchhoff.Domains.Regularity
