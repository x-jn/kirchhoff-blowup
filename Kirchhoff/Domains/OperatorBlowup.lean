module

public import Kirchhoff.Spectral
public import Kirchhoff.Domains.Spectrum.Concrete

@[expose] public section

/-! # The Dirichlet operator before imposing boundary regularity -/

namespace Kirchhoff

open Domains

/-- On a bounded open set the graph-valued conclusion already follows
without smooth boundary. Closed-domain smoothness is proved separately
in the classical theorem. -/
theorem dirichlet_spectral_blowup {d : ℕ} {Ω : Set (Space d)}
    (hd : 0 < d) (hne : Ω.Nonempty) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    RealModes.Hilbert.Blowup (dirichletLaplacian Ω) := by
  let B := dirichletBasis hd ho hb
  obtain ⟨C, hC, hc⟩ := B.frequency_cover hd ho hne
  exact spectral_blowup _ (dirichlet_selfAdjoint hd ho hb) (dirichlet_nonnegative ho)
    B.basis B.ν B.basis.orthonormal (fun i => ⟨B.pos i, B.laplacian_mode ho i⟩)
    ⟨C, hC, 1, one_pos, hc⟩

end Kirchhoff
