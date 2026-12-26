module

public import Kirchhoff.Statement
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# The real Dirichlet form on an open set

The form domain is the completion of the graph of the gradient on smooth
compactly supported tests. Both factors carry the restricted Lebesgue measure.
The chart condition uses local defining graphs in a coordinate direction.
-/

noncomputable section

namespace Kirchhoff.Domains

open MeasureTheory Set
open scoped ContDiff

variable {d : ℕ}

/-- Local representation of the domain above or below a smooth graph. -/
structure Chart (Ω : Set (Space d)) (p : Space d) where
  i : Fin d
  sign : ℝ
  unit : |sign| = 1
  g : Space d → ℝ
  smooth : ContDiff ℝ ∞ g
  flat : ∀ x (t : ℝ), g (x + t • dir i) = g x
  r : ℝ
  pos : 0 < r
  graph : ∀ x ∈ Metric.ball p r, x ∈ Ω ↔ 0 < sign * (x i - g x)

/-- Geometric hypotheses on a smooth bounded open set. -/
structure SmoothBounded (Ω : Set (Space d)) : Prop where
  nonempty : Ω.Nonempty
  isOpen : IsOpen Ω
  bounded : Bornology.IsBounded Ω
  charts : ∀ p ∈ frontier Ω, Nonempty (Chart Ω p)

variable {Ω : Set (Space d)}

namespace Test

theorem val_ae (φ : Test Ω) : (φ.val : Space d → ℝ) =ᵐ[μ Ω] φ.f := φ.memLp.coeFn_toLp

theorem grad_ae (φ : Test Ω) (i : Fin d) :
    (φ.grad i : Space d → ℝ) =ᵐ[μ Ω] partialD i φ.f := (φ.der i).val_ae

end Test

namespace V

def mass (u v : V Ω) := inner ℝ (val u) (val v)
theorem inner_eq (u v : V Ω) : inner ℝ u v = mass u v + energy u v := rfl

end V

def Test.toV (φ : Test Ω) : V Ω := ⟨φ.pair, (testGraph Ω).le_topologicalClosure ⟨φ, rfl⟩⟩

@[simp] theorem Test.val_toV (φ : Test Ω) : V.val φ.toV = φ.val := rfl

@[simp] theorem Test.grad_toV (φ : Test Ω) : V.grad φ.toV = φ.grad := rfl

theorem Test.denseRange_toV (Ω : Set (Space d)) : DenseRange (Test.toV (Ω := Ω)) := by
  intro x
  rw [closure_subtype]
  change (x : Pair Ω) ∈ closure (Subtype.val '' range (Test.toV (Ω := Ω)))
  rw [← Set.range_comp]
  exact x.property

end Kirchhoff.Domains
