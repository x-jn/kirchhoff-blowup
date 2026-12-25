module

public import Kirchhoff.CertifiedConnections
public import Kirchhoff.Analysis.GenerationBlowup

@[expose] public section

/-!
# Finite-time blow-up for the unforced classical Kirchhoff string

The same solution supplies both the quantitative and qualitative results.
The construction uses the four connections at one positive detuning.
-/

namespace Kirchhoff

/-- The weak trace, its doubled energy deficit, the rate, ordinary Sobolev
divergence and uniqueness all concern one classical wave. -/
theorem strengthened_blowup : StrengthenedBlowup (1/2000) (1001/2000) := by
  obtain ⟨_, _, h⟩ := Slow.Chain.Pattern.certified_connections
  obtain ⟨ε, _, _, _, D, _, _, M, N, _, _, _, hf, _⟩ := h.exists
  exact D.generation_blowup M N hf

/-- One pair of smooth Dirichlet data has a finite classical lifespan,
with conserved energy, no strong terminal trace and divergence of every
strictly higher energy norm along the full left limit. -/
theorem classical_blowup : ClassicalBlowup :=
  strengthened_blowup.classical

end Kirchhoff
