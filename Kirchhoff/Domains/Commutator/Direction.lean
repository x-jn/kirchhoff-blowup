module

public import Kirchhoff.Domains.Commutator.Gradient
public import Kirchhoff.Domains.Difference.Limit

/-!
# Tangential directions for the Dirichlet scheme

The localized difference, its mass adjoint, and the limits of all form
commutators are obtained from the same shear and cutoff.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Chart

open Filter MeasureTheory Commutator
open scoped Topology InnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d}
    (c : Chart Ω p) (ho : IsOpen Ω) (k : Fin d) (hk : k ≠ c.i)

private theorem cutoff_derivative_limit (j : Fin d) (u : V Ω) :
    Tendsto (fun h => mulOp (partialD j c.cutoff) (c.delta k h (value ho u)))
      (𝓝[≠] 0) (𝓝 (localized c ho k (partialD j c.cutoff) u)) :=
  c.delta_lim ho k u (smooth_pd c.smooth_cutoff j).continuous (compact_pd c.compact_cutoff j)

include hk in
/-- Every form in the scheme has another first-order form as the limit
of its localized tangential commutators. -/
theorem form_limit {B : V Ω →L[ℝ] V Ω →L[ℝ] ℝ} (hB : B ∈ (Regularity.scheme Ω ho).forms) :
    ∃ C ∈ (Regularity.scheme Ω ho).forms, ∀ u v,
      Tendsto (fun h => B (c.step ho k h u) v - B u (c.back ho k h v))
        (𝓝[≠] 0) (𝓝 (C u v)) := by
  change Form (value ho) (gradient ho) B at hB
  refine hB.limit (S := forward c k) (S' := backward c k) ?_ ?_ (adjoint c k)
  · intro P hP
    exact hP.limit (forward_value c ho hk)
      (fun j => forward_gradient c ho hk j (c.cutoff_derivative_limit ho k j))
      (scalar_forward c k)
  · intro P hP
    exact hP.limit (backward_value c ho hk)
      (fun j => backward_gradient c ho hk j (c.cutoff_derivative_limit ho k j))
      (scalar_backward c k)

/-- The coordinate direction tangent to the graph, localized inside the chart. -/
def direction : Regularity.Direction (Regularity.scheme Ω ho) where
  step := c.step ho k
  back := c.back ho k
  target := c.target ho k
  lim := c.step_lim ho hk
  adj := c.step_adj ho hk
  comm := fun _ hB => c.form_limit ho k hk hB

theorem direction_target (u : V Ω) :
    ∀ᵐ x ∂μ Ω, (c.direction ho k hk).target u x =
      c.cutoff x * (V.grad u k x + partialD k c.g x * V.grad u c.i x) :=
  c.target_ae ho k u

end Kirchhoff.Domains.Chart
