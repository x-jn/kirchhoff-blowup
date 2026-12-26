module

public import Kirchhoff.RealModes.Orbit
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.LocallyConvex.WeakSpace

@[expose] public section

/-!
# The Kirchhoff equation on a real Hilbert space

A solution takes values in the operator domain. The second pair of paths
records the images of the displacement and velocity under the actual
operator, including when its domain is a proper dense subspace.
-/

namespace Kirchhoff.RealModes.Hilbert

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E →ₗ.[ℝ] E} {T : ℝ} {u v a b : ℝ → E}

/-- Any positive interval carrying a smooth solution is a candidate lifespan
for its initial data. No spectral support condition is needed. -/
theorem Solution.isLifespan (h : Solution A T u v a b) (hT : 0 < T) :
    T ∈ lifespans A (u 0) (v 0) :=
  ⟨hT, u, v, a, b, h, rfl, rfl⟩

end Kirchhoff.RealModes.Hilbert
