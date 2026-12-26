module

public import Kirchhoff.Domains.Equation
public import Kirchhoff.Domains.Spectrum.Concrete
public import Kirchhoff.Domains.Spectrum.Invariant
public import Kirchhoff.RealModes.Orbit
public import Mathlib.Analysis.Normed.Module.WeakDual

@[expose] public section

/-!
# Blow-up on a smooth bounded open set

The state lies in the closure of the test-function gradient graph times
real Lebesgue L². The two smooth representatives satisfy the pointwise
equation. Integer domains refer to the iterated Dirichlet graph itself.
The real-order estimates hold in every Dirichlet eigenbasis, whose
existence is part of the conclusion.
-/

noncomputable section

namespace Kirchhoff.Domains

open Set Filter MeasureTheory RealModes
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)}

theorem SmoothData.powers {z : V Ω × H Ω} (hz : SmoothData z)
    (hd : 0 < d) (hΩ : SmoothBounded Ω) (B : DirichletBasis Ω) (s : ℝ) :
    B.InDomain s (V.val z.1) ∧ B.InDomain s z.2 :=
  ⟨(B.dInfinity_iff_all hd hΩ.isOpen hΩ.bounded).mp hz.1 s,
    (B.dInfinity_iff_all hd hΩ.isOpen hΩ.bounded).mp hz.2 s⟩

theorem higher_congr (hd : 0 < d) (hΩ : SmoothBounded Ω)
    (B C : DirichletBasis Ω) (σ : ℝ) {z : V Ω × H Ω} (hz : SmoothData z) :
    higher B σ z = higher C σ z := by
  rw [higher, higher, B.applyPower_congr C (hz.powers hd hΩ B (1/2 + σ)).1,
    B.applyPower_congr C (hz.powers hd hΩ B σ).2]

end Kirchhoff.Domains
