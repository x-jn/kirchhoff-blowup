module

public import Kirchhoff.Domains.Embedding.Closed
public import Kirchhoff.Domains.Regularity.ChartEstimates

/-!
# Smooth representatives of the real Dirichlet eigenbasis

The only domain hypotheses are the open-set, boundedness and chart
conditions. All estimates are simultaneous for a given eigenbasis.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.DirichletBasis

open Set

variable {d : ℕ} {Ω : Set (Space d)} (B : DirichletBasis Ω)

/-- The closed-domain jets of one and the same real orthonormal basis. -/
theorem smooth_jets (hd : 0 < d) (hΩ : SmoothBounded Ω) :
    Embedding.JetsOn B.ν B.basis univ := by
  apply Embedding.JetsOn.global hΩ
  intro p hp
  obtain ⟨c⟩ := hΩ.chart_closure hd p hp
  exact Embedding.jets_of_weak_estimates c hΩ (Regularity.chartEstimates c hΩ B)

/-- Simultaneous smooth Dirichlet representatives satisfying the classical
eigen-equations and polynomial bounds for each derivative order. -/
theorem exists_regular (hd : 0 < d) (hΩ : SmoothBounded Ω) :
    ∃ f : B.ι → Space d → ℝ, B.Regular f :=
  B.regular_of_jets hΩ (B.smooth_jets hd hΩ)

end Kirchhoff.Domains.DirichletBasis
