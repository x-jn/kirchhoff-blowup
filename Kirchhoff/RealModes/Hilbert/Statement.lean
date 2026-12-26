module

public import Kirchhoff.RealModes.Hilbert.Powers

@[expose] public section

/-!
# Abstract Kirchhoff blow-up

Here `U s t` is the displacement at time `t` acted on by the real power
`A^s`, and `V s t` is the same power of the velocity. The weak topology
below uses the graph of the square root in the ambient Hilbert space.
Even the pair omitting the zeroth-order displacement has no strong limit.
-/

noncomputable section

namespace Kirchhoff.RealModes.Hilbert

open Set Filter
open scoped Topology ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On the constructed path the coefficient can be read in the
operator graph or as the squared norm of the square root. -/
theorem Profile.strain {A : E →ₗ.[ℝ] E} (hA : IsSelfAdjoint A)
    {T : ℝ} {U V : ℝ → ℝ → E} {P Q : ℝ → E} (h : Profile A T U V P Q)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ‖U (1/2) t‖ ^ 2 = ⟪U 1 t, U 0 t⟫_ℝ :=
  ((h.powers t ht).1.spectral (1/2)).half hA (by simpa using (h.powers t ht).1.step 0)

end Kirchhoff.RealModes.Hilbert
