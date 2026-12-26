module

public import Kirchhoff.RealModes.Blowup
public import Kirchhoff.RealModes.Hilbert.Result

@[expose] public section

/-! # Blow-up on an orthonormal family with bounded frequency gaps -/

namespace Kirchhoff

open RealModes

/-- Abstract spectral theorem. Only an orthonormal family is needed. There
is no restriction on the spectral type of its orthogonal complement. -/
theorem spectral_blowup {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : E →ₗ.[ℝ] E) (hA : IsSelfAdjoint A) (hpos : Hilbert.Positive A)
    (b : ι → E) (ν : ι → ℝ) (hon : Orthonormal ℝ b)
    (heig : ∀ i, 0 < ν i ∧ (b i, ν i ^ 2 • b i) ∈ A.graph)
    (cover : ∃ C > 0, ∃ r₀ > 0, ∀ r : ℝ, r₀ ≤ r → ∃ i, |ν i - r| ≤ C) :
    Hilbert.Blowup A := by
  obtain ⟨C, hC, r₀, hr, hc⟩ := cover
  obtain ⟨e, _, ho⟩ := modal_blowup ν hC hr hc
  exact Hilbert.of_selection A hA hpos b ν hon (fun i => (heig i).2) ⟨e, ho⟩

end Kirchhoff
