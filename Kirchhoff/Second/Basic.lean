module

public import Kirchhoff.PDE.Power
public import Kirchhoff.PDE.Series
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace

@[expose] public section

/-! # Energy coordinates for the string
The first sequence contains the coefficients of the displacement multiplied
by the positive frequency. The second contains the velocity coefficients.
All quantitative estimates use the sum of the squared component norms.
-/

noncomputable section
namespace Kirchhoff.Second
open Set Filter
open scoped Topology RealInnerProductSpace

/-- Twice the relative energy, normalized to control the squared distance. -/
def rel (z y : X) : ℝ :=
  ‖z.2 - y.2‖^2 + (1 + ‖y.1‖^2) * ‖z.1 - y.1‖^2 +
    (‖z.1‖^2 - ‖y.1‖^2)^2 / 2

/-- Bounds needed of a classical reference trajectory on a compact interval. -/
structure Regular (T : ℝ) (Y : ℝ → X) : Prop extends Weak T Y where
  rapid : ∃ M : ℕ → ℝ, Summable M ∧ ∀ t ∈ Icc 0 T, ∀ n,
    freq n * (|(Y t).1 n| + |(Y t).2 n|) ≤ M n
  conserved : ∀ t ∈ Icc 0 T, energy (Y t) = energy (Y 0)

end Kirchhoff.Second
