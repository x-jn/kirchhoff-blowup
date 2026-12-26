module

public import Kirchhoff.Domains.Spectrum.CompactBasis
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The compact resolvent of a closed form

Write `j` for the map from the form space with the shifted norm to the
ambient Hilbert space. Solving the shifted variational equation amounts
to applying `j*`. The compact operator `j j*` therefore yields a basis in
the ambient space and representatives in the form space. Strict positivity
of the form is needed only to exclude zero frequency.
-/

noncomputable section

namespace Kirchhoff.Domains

open ContinuousLinearMap
open scoped InnerProductSpace

variable {F E : Type} [NormedAddCommGroup F] [NormedAddCommGroup E]
    [InnerProductSpace ℝ F] [InnerProductSpace ℝ E] [CompleteSpace F] [CompleteSpace E]

private theorem adjoint_ne_zero (j : F →L[ℝ] E)
    (hd : ∀ x : E, (∀ z, ⟪x, j z⟫_ℝ = 0) → x = 0) {x : E} (hx : x ≠ 0) :
    adjoint j x ≠ 0 := by
  intro h
  apply hx
  apply hd x
  intro z
  rw [← adjoint_inner_left, h, inner_zero_left]

private theorem lift_eigenvector (j : F →L[ℝ] E)
    (hd : ∀ x : E, (∀ z, ⟪x, j z⟫_ℝ = 0) → x = 0)
    (hpos : ∀ u : F, j u ≠ 0 → ‖j u‖ ^ 2 < ‖u‖ ^ 2)
    {x : E} (hx : ‖x‖ = 1) {r : ℝ} (hr : j (adjoint j x) = r • x) :
    ∃ (ν : ℝ) (u : F), 0 < ν ∧ j u = x ∧ ∀ z : F,
      ⟪u,z⟫_ℝ = (1 + ν ^ 2) * ⟪x, j z⟫_ℝ := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hx ▸ one_ne_zero)
  have hr0 : r ≠ 0 := by
    intro h
    apply adjoint_ne_zero j hd hx0
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by
      rw [adjoint_inner_left, hr, h, zero_smul, inner_zero_right])
  let u := r⁻¹ • adjoint j x
  have hu : j u = x := by
    dsimp [u]
    rw [map_smul, hr, inv_smul_smul₀ hr0]
  have hv (z : F) : ⟪u, z⟫_ℝ = r⁻¹ * ⟪x, j z⟫_ℝ := by
    unfold u
    rw [real_inner_smul_left, adjoint_inner_left]
  have hs : 0 < r⁻¹ - 1 := by
    have h := hpos u (hu ▸ hx0)
    rw [hu, ← real_inner_self_eq_norm_sq u, hv, hu, real_inner_self_eq_norm_sq,
      hx, one_pow, mul_one] at h
    exact sub_pos.mpr h
  refine ⟨√(r⁻¹ - 1), u, Real.sqrt_pos.mpr hs, hu, fun z => ?_⟩
  rw [Real.sq_sqrt hs.le, add_sub_cancel, hv]

/-- The resolvent construction for a compact embedding with dense range.
The form inner product includes the ambient inner product. -/
theorem exists_form_basis (j : F →L[ℝ] E) (hc : IsCompactOperator j)
    (hd : ∀ x : E, (∀ z, ⟪x, j z⟫_ℝ = 0) → x = 0)
    (hpos : ∀ u : F, j u ≠ 0 → ‖j u‖ ^ 2 < ‖u‖ ^ 2) :
    ∃ (ι : Type) (e : HilbertBasis ι ℝ E) (ν : ι → ℝ) (u : ι → F),
      (∀ i, 0 < ν i) ∧ (∀ i, j (u i) = e i) ∧
      ∀ i z, ⟪u i, z⟫_ℝ = (1 + ν i ^ 2) * ⟪e i, j z⟫_ℝ := by
  let K := j.comp (adjoint j)
  have hK : IsCompactOperator K := hc.comp_clm (adjoint j)
  have hs : K.IsSymmetric := by
    intro x y
    change ⟪j (adjoint j x), y⟫_ℝ = ⟪x, j (adjoint j y)⟫_ℝ
    rw [← adjoint_inner_right, adjoint_inner_left]
  obtain ⟨ι, e, r, he⟩ := exists_compact_eigenbasis K hK hs
  choose ν u hp hu hv using fun i =>
    lift_eigenvector j hd hpos (x := e i) (r := r i) (e.orthonormal.1 i) (he i)
  exact ⟨ι, e, ν, u, hp, hu, hv⟩

end Kirchhoff.Domains
