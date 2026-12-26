module

public import Kirchhoff.Domains.Statement
public import Kirchhoff.Domains.Cone.Regular
public import Kirchhoff.Domains.Spectrum.Concrete
public import Kirchhoff.Domains.Embedding.Regular
public import Kirchhoff.Domains.Reconstruction.Solution
public import Kirchhoff.Domains.Lift.Trace
public import Kirchhoff.Domains.WeakLimit.Trace
public import Kirchhoff.Domains.Uniqueness.Maximal
public import Kirchhoff.RealModes.Blowup

@[expose] public section

/-!
# The unforced Kirchhoff equation on every smooth bounded open set

The spectrum, its coverage and the required estimates on its smooth
representatives are constructed from the geometry. The strong comparison
argument applies to all smooth solutions, including those outside the
chosen spectral subspace.
-/

noncomputable section

namespace Kirchhoff

open Set Filter Domains RealModes
open scoped Topology

variable {d : ℕ} {Ω : Set (Space d)}

namespace Domains

/-- Realize any cascade on the selected positive Dirichlet modes. -/
theorem of_orbit (hd : 0 < d) (hΩ : SmoothBounded Ω) (B : DirichletBasis Ω)
    (e : ℕ ↪ B.ι) (o : Orbit (B.ν ∘ e)) : Blowup Ω := by
  obtain ⟨f, h⟩ := B.exists_regular hd hΩ
  obtain ⟨p, q, sp, sq, bd, hp, hq⟩ := h.smooth_trace hΩ o
  let Z (t : ℝ) := B.state e (o.x t) (o.v t)
  have h0 : (0 : ℝ) ∈ Ico 0 o.T := ⟨le_rfl, o.pos⟩
  have hu := h.solution hΩ e o
  have rep (t : ℝ) (ht : t ∈ Ico 0 o.T) :
      Represents (Z t) (B.wave e f o t) (B.speed e f o t) :=
    ⟨h.wave_ae e o ht, h.speed_ae e o ht⟩
  have sm (t : ℝ) (ht : t ∈ Ico 0 o.T) : SmoothData (Z t) :=
    B.orbit_dInfinity e o hΩ.isOpen ht
  have no := B.state_no_strong e o hd hΩ.isOpen hΩ.bounded
  have same (C : DirichletBasis Ω) (σ : ℝ) :
      (higher B σ ∘ Z) =ᶠ[𝓝[<] o.T] (higher C σ ∘ Z) := by
    filter_upwards [Ico_mem_nhdsLT o.pos] with t ht
    exact higher_congr hd hΩ B C σ (sm t ht)
  refine ⟨⟨B⟩, o.T, B.wave e f o, B.speed e f o, Z, p, q, B.state e o.p o.q,
    o.pos, sm 0 h0, hu, fun t ht => ⟨rep t ht, sm t ht⟩, hu.maximal hΩ o.pos Z rep no,
    fun _ _ _ hw _ ht hs => hu.unique hw hΩ ht hs, ?_,
    ⟨⟨hp, hq⟩, B.trace_dInfinity e o hΩ.isOpen, sp, sq, bd⟩,
    B.state_weak e o hd hΩ.isOpen hΩ.bounded, ?_, no,
    fun _ hr => B.state_no_strong_subsequence e o hd hΩ.isOpen hΩ.bounded hr,
    fun C t ht => (sm t ht).powers hd hΩ C, ?_, ?_⟩
  · intro t ht
    rw [h.doubledEnergy_eq hΩ e o ht, h.doubledEnergy_eq hΩ e o h0, o.energy t ht]
  · rw [← stateEnergy_eq_doubledEnergy hΩ.isOpen (B.state e o.p o.q)
      (sp.mono subset_closure) hp hq,
      ← stateEnergy_eq_doubledEnergy hΩ.isOpen (Z 0)
        ((h.smooth_slice hΩ e o h0).mono subset_closure) (rep 0 h0).1 (rep 0 h0).2]
    exact B.state_gap e o hΩ.isOpen
  · intro C σ hσ
    have hr : RateBounds o.T σ (higher B σ ∘ Z) := B.state_rate e o σ hσ
    obtain ⟨l, hl, u, hu', he⟩ := hr
    refine ⟨l, hl, u, hu', ?_⟩
    filter_upwards [he, same C σ] with t ht heq
    rwa [← heq]
  · intro C σ hσ
    exact (B.state_blowup e o σ hσ).congr' (same C σ)

/-- The graph-chart formulation of the geometric theorem. -/
theorem SmoothBounded.blowup (hΩ : SmoothBounded Ω) (hd : 0 < d) : Blowup Ω := by
  obtain ⟨B, _, _, _, C, hC, hc⟩ :=
    dirichlet_frequency_cover hd hΩ.isOpen hΩ.bounded hΩ.nonempty
  obtain ⟨e, _, ⟨o⟩⟩ := modal_blowup B.ν hC one_pos fun r hr => by
    obtain ⟨i, _, hi⟩ := hc r hr
    exact ⟨i, hi⟩
  exact of_orbit hd hΩ B e o

end Domains

/-- Theorem D. Every nonempty smooth bounded open subset of real Euclidean
space in positive dimension admits unforced classical finite-time blow-up.
No spectral or analytic hypotheses are imposed on the set. -/
theorem domain_blowup (hd : 0 < d) (hne : Ω.Nonempty) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hreg : RegularBoundary Ω) : Domains.Blowup Ω :=
  (SmoothBounded.of_regular hne ho hb hreg).blowup hd

end Kirchhoff
