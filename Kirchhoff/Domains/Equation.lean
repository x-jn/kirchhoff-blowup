module

public import Kirchhoff.Domains.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

/-! # The unforced equation on a Euclidean domain -/

noncomputable section

namespace Kirchhoff.Domains

open Set MeasureTheory
open scoped Gradient ContDiff

variable {d : ℕ}

/-- Restriction to any compact time interval before the terminal time gives
joint smoothness up to the spatial boundary and both time endpoints. -/
theorem SmoothSolution.closedCylinder {Ω : Set (Space d)} {T τ : ℝ}
    {u v : ℝ → Space d → ℝ} {u₀ u₁ : Space d → ℝ}
    (h : SmoothSolution Ω u v T u₀ u₁) (hτ : τ < T) :
    ContDiffOn ℝ ∞ (Function.uncurry u) (Icc 0 τ ×ˢ closure Ω) ∧
    ContDiffOn ℝ ∞ (Function.uncurry v) (Icc 0 τ ×ˢ closure Ω) := by
  have sub : Icc 0 τ ×ˢ closure Ω ⊆ Ico 0 T ×ˢ closure Ω :=
    fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans_lt hτ⟩, hx.2⟩
  exact ⟨h.smoothU.mono sub, h.smoothV.mono sub⟩

end Kirchhoff.Domains
