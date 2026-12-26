module

public import Kirchhoff.Domains.Cone.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section

/-!
# Uniqueness of differentiation on the closed domain

At the boundary, the inward cone gives an open ball of directions
in the tangent cone. Thus the span of the tangent cone is the full space.
-/

noncomputable section

namespace Kirchhoff.Domains

open MeasureTheory Filter Set Metric
open scoped Topology

variable {d : ℕ} {Ω : Set (Space d)}

namespace Embedding.Cone

theorem tangentConeAt_interior {U A : Set (Space d)} (c : Cone U A) {p : Space d}
    (hp : p ∈ A) : (interior (tangentConeAt ℝ U p)).Nonempty := by
  obtain ⟨w, hw⟩ : (tsupport c.φ.f).Nonempty := by
    by_contra he
    have hz : c.φ.f = 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport (fun hx => he ⟨x, hx⟩)
    have h1 := c.mass
    simp [hz] at h1
  suffices h : ball w c.δ ⊆ tangentConeAt ℝ U p from
    ⟨w, mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds w c.pos) h)⟩
  intro v hv
  refine mem_tangentConeAt_of_add_smul_mem (tendsto_id'.mpr (nhdsGT_le_nhdsNE (0 : ℝ))) ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
  have hz : Embedding.Tube A c.δ t (p + t • (v - w)) := by
    refine ⟨p, hp, ?_⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, mul_comm c.δ]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (mem_ball.mp hv).le) ht.1.le
  have hi := c.fits ht hz w hw
  rwa [add_assoc, ← smul_add, sub_add_cancel] at hi

end Embedding.Cone

/-- A unique differential is determined even at every boundary point. -/
theorem SmoothBounded.uniqueDiffOn_closure (hΩ : SmoothBounded Ω) :
    UniqueDiffOn ℝ (closure Ω) := by
  intro p hp
  by_cases h : p ∈ Ω
  · exact (hΩ.isOpen.uniqueDiffWithinAt h).mono subset_closure
  have hf : p ∈ frontier Ω := hΩ.isOpen.frontier_eq.symm ▸ (show p ∈ closure Ω \ Ω from ⟨hp, h⟩)
  obtain ⟨c⟩ := hΩ.charts p hf
  obtain ⟨r, hr, _, ⟨w⟩⟩ := Embedding.cone_exists c
  have hi := w.tangentConeAt_interior (p := p) ⟨hp, mem_ball_self hr⟩
  have hs : Submodule.span ℝ (tangentConeAt ℝ (closure Ω) p) = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    refine hi.mono (interior_mono ?_)
    exact (tangentConeAt_mono (inter_subset_left.trans subset_closure)).trans Submodule.subset_span
  rw [uniqueDiffWithinAt_iff, hs]
  simp [hp]

end Kirchhoff.Domains
