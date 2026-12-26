module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap

@[expose] public section

/-!
# From compact symmetric operators to real eigenbases

The compact spectral theorem gives a family of eigenspaces with trivial
common orthogonal complement. Taking a Hilbert basis separately in each
closed eigenspace also handles multiplicities and a possible kernel.
-/

noncomputable section

namespace Kirchhoff.Domains

open Module Module.End
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Combine a family of Hilbert bases in orthogonal closed subspaces. -/
theorem hilbertBasis_of_subspaces {α : Type*} (S : α → Submodule ℝ E)
    (horth : OrthogonalFamily ℝ (fun i => S i) fun i => (S i).subtypeₗᵢ)
    (htop : (⨆ i, S i)ᗮ = ⊥)
    {I : α → Type*} (b : ∀ i, HilbertBasis (I i) ℝ (S i)) :
    ∃ e : HilbertBasis (Σ i, I i) ℝ E, ∀ i, e i ∈ S i.1 := by
  let v (i : Σ j, I j) : E := (b i.1 i.2 : E)
  have hv : Orthonormal ℝ v :=
    horth.orthonormal_sigma_orthonormal (v_family := fun i => ⇑(b i))
      (fun i => (b i).orthonormal)
  have hspan : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [← htop, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro i y hy
    have h (j : I i) : ⟪x, (b i j : E)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hx _ (Submodule.subset_span ⟨⟨i, j⟩, rfl⟩)
    have hs := (((b i).hasSum_repr ⟨y, hy⟩).mapL (S i).subtypeL).mapL (innerSL ℝ x)
    rw [real_inner_comm]
    refine hs.unique ?_
    simpa only [innerSL_apply_apply, map_smul, Submodule.subtypeL_apply,
      h, smul_zero] using
      (hasSum_zero (α := ℝ) (β := I i))
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hv hspan, fun i => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (b i.1 i.2).property

/-- No simple-spectrum or finite-rank condition is required. -/
theorem exists_compact_eigenbasis {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (hc : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (ι : Type) (e : HilbertBasis ι ℝ E) (ρ : ι → ℝ), ∀ i, T (e i) = ρ i • e i := by
  let S (t : ℝ) := eigenspace (T : Module.End ℝ E) t
  have : ∀ t : ℝ, CompleteSpace (S t) := fun t => by
    unfold S
    infer_instance
  choose I b _ using fun t => exists_hilbertBasis ℝ (S t)
  obtain ⟨e, he⟩ := hilbertBasis_of_subspaces S hs.orthogonalFamily_eigenspaces
    (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs)
    (I := fun t => ↥(I t)) b
  exact ⟨_, e, Sigma.fst, fun i => mem_eigenspace_iff.mp (he i)⟩

end Kirchhoff.Domains
