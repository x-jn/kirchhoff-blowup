module

public import Kirchhoff.Domains.Spectrum.Existence
public import Kirchhoff.Domains.Spectrum.Invariant
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section

/-!
# The Dirichlet operator in real Lebesgue space

This construction uses the variational graph before choosing any basis.
The graph equals the graph of its Hilbert space adjoint. The compact
operator used to obtain the modes is its resolvent at minus one.
-/

noncomputable section

namespace Kirchhoff.Domains

open scoped InnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)}

/-- The closed-form prescription as a linear relation. -/
def dirichletGraph (Ω : Set (Space d)) : Submodule ℝ (H Ω × H Ω) where
  carrier := {p | IsDirichletImage p.1 p.2}
  zero_mem' := by
    refine ⟨0, (V.proj Ω).map_zero, fun v => ?_⟩
    change V.energy 0 v = ⟪(0 : H Ω), V.val v⟫_ℝ
    rw [V.energy, V.grad, map_zero, inner_zero_left, inner_zero_left]
  add_mem' := by
    rintro ⟨u, f⟩ ⟨v, g⟩ ⟨z, rfl, hz⟩ ⟨w, rfl, hw⟩
    refine ⟨z + w, (V.proj Ω).map_add z w, fun t => ?_⟩
    change V.energy (z + w) t = ⟪f + g, V.val t⟫_ℝ
    rw [inner_add_left, ← hz, ← hw]
    simp only [V.energy, V.grad, map_add, inner_add_left]
  smul_mem' := by
    rintro a ⟨u, f⟩ ⟨z, rfl, hz⟩
    refine ⟨a • z, (V.proj Ω).map_smul a z, fun t => ?_⟩
    change V.energy (a • z) t = ⟪a • f, V.val t⟫_ℝ
    rw [real_inner_smul_left, ← hz]
    simp only [V.energy, V.grad, map_smul, real_inner_smul_left]

/-- The positive Dirichlet Laplacian, as a partially defined linear map. -/
def dirichletLaplacian (Ω : Set (Space d)) : H Ω →ₗ.[ℝ] H Ω :=
  (dirichletGraph Ω).toLinearPMap

theorem dirichlet_graph (ho : IsOpen Ω) :
    (dirichletLaplacian Ω).graph = dirichletGraph Ω := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨u, f⟩ (h : IsDirichletImage u f) (hu : u = 0)
  subst u
  apply eq_zero_of_inner_test ho
  intro φ
  rw [h.symmetric φ.dirichletImage, inner_zero_left]

theorem mem_dirichlet_graph (ho : IsOpen Ω) {u f : H Ω} :
    (u, f) ∈ (dirichletLaplacian Ω).graph ↔ IsDirichletImage u f := by
  rw [dirichlet_graph ho]
  rfl

theorem mem_dirichlet_domain (ho : IsOpen Ω) {u : H Ω} :
    u ∈ (dirichletLaplacian Ω).domain ↔ ∃ f, IsDirichletImage u f := by
  simp only [LinearPMap.mem_domain_iff, mem_dirichlet_graph ho]

theorem dirichlet_domain_dense (ho : IsOpen Ω) :
    Dense ((dirichletLaplacian Ω).domain : Set (H Ω)) :=
  (dirichlet_dense ho).mono fun _ h => (mem_dirichlet_domain ho).mpr h

theorem dirichlet_selfAdjoint (hd : 0 < d) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    IsSelfAdjoint (dirichletLaplacian Ω) := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (dirichlet_domain_dense ho)]
  ext ⟨u, f⟩
  simp only [Submodule.mem_adjoint_iff, mem_dirichlet_graph ho, sub_eq_zero]
  exact ((dirichletBasis hd ho hb).selfAdjoint_graph ho).symm

theorem dirichlet_closed (hd : 0 < d) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    (dirichletLaplacian Ω).IsClosed :=
  (dirichlet_selfAdjoint hd ho hb).isClosed

theorem dirichlet_positive (hd : 0 < d) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (u : (dirichletLaplacian Ω).domain) (hu : (u : H Ω) ≠ 0) :
    0 < ⟪dirichletLaplacian Ω u, (u : H Ω)⟫_ℝ := by
  obtain ⟨z, hz, hw⟩ := (mem_dirichlet_graph ho).mp
    (LinearPMap.mem_graph (dirichletLaplacian Ω) u)
  have hg : V.grad z ≠ 0 :=
    fun h => hu (hz.symm.trans (V.val_eq_zero_of_grad_eq_zero hd ho hb z h))
  have he := hw z
  rw [hz, V.energy, real_inner_self_eq_norm_sq] at he
  rw [← he]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg)

theorem exists_shifted_form_solution {F E : Type} [NormedAddCommGroup F] [NormedAddCommGroup E]
    [InnerProductSpace ℝ F] [InnerProductSpace ℝ E] [CompleteSpace F] [CompleteSpace E]
    (j : F →L[ℝ] E) :
    ∃ S : E →L[ℝ] F, ∀ f v, ⟪S f, v⟫_ℝ = ⟪f, j v⟫_ℝ :=
  ⟨ContinuousLinearMap.adjoint j, fun f v => ContinuousLinearMap.adjoint_inner_left j v f⟩

theorem exists_shifted_solution (Ω : Set (Space d)) :
    ∃ S : H Ω →L[ℝ] V Ω, ∀ f v, ⟪S f, v⟫_ℝ = ⟪f, V.val v⟫_ℝ :=
  exists_shifted_form_solution (E := H Ω) (F := V Ω) (V.proj Ω)

/-- The solution of the shifted variational equation in the form domain. -/
def shiftedSolution (Ω : Set (Space d)) : H Ω →L[ℝ] V Ω :=
  Classical.choose (exists_shifted_solution Ω)

/-- The shifted inverse at the point minus one. -/
def dirichletResolvent (Ω : Set (Space d)) : H Ω →L[ℝ] H Ω :=
  (V.proj Ω).comp (shiftedSolution Ω)

theorem dirichlet_resolvent_compact (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    IsCompactOperator (dirichletResolvent Ω) :=
  (V.compact_proj ho hb).comp_clm (shiftedSolution Ω)

theorem inner_shiftedSolution (f : H Ω) (v : V Ω) :
    ⟪shiftedSolution Ω f, v⟫_ℝ = ⟪f, V.val v⟫_ℝ :=
  Classical.choose_spec (exists_shifted_solution Ω) f v

private theorem shifted_unique {f : H Ω} {w z : V Ω}
    (hw : ∀ v, V.energy w v = ⟪f - V.val w, V.val v⟫_ℝ)
    (hz : ∀ v, ⟪z, v⟫_ℝ = ⟪f, V.val v⟫_ℝ) : w = z := by
  apply ext_inner_right ℝ
  intro v
  rw [V.inner_eq, hw, inner_sub_left, V.mass, add_sub_cancel, hz]

private theorem shifted_image {f : H Ω} {z : V Ω}
    (hz : ∀ v, ⟪z, v⟫_ℝ = ⟪f, V.val v⟫_ℝ) :
    IsDirichletImage (V.val z) (f - V.val z) := by
  refine ⟨z, rfl, fun v => ?_⟩
  rw [inner_sub_left, ← hz, V.inner_eq, V.mass, add_sub_cancel_left]

theorem dirichlet_resolvent_iff (ho : IsOpen Ω) (u f : H Ω) :
    (u, f - u) ∈ (dirichletLaplacian Ω).graph ↔ u = dirichletResolvent Ω f := by
  rw [mem_dirichlet_graph ho]
  change IsDirichletImage u (f - u) ↔ u = V.val (shiftedSolution Ω f)
  constructor
  · rintro ⟨w, rfl, hw⟩
    exact congrArg V.val (shifted_unique hw (inner_shiftedSolution f))
  · rintro rfl
    exact shifted_image (inner_shiftedSolution f)

namespace DirichletBasis

variable (B : DirichletBasis Ω)

theorem laplacian_iff (ho : IsOpen Ω) (u f : H Ω) :
    (u, f) ∈ (dirichletLaplacian Ω).graph ↔ B.InDomain 1 u ∧ B.applyPower 1 u = f :=
  (mem_dirichlet_graph ho).trans (B.graph_iff ho)

theorem laplacian_mode (ho : IsOpen Ω) (i : B.ι) :
    (B.basis i, B.ν i ^ 2 • B.basis i) ∈ (dirichletLaplacian Ω).graph :=
  (mem_dirichlet_graph ho).mpr (B.image_basis i)

end DirichletBasis
end Kirchhoff.Domains
