module

public import Kirchhoff.Domains.Spectrum.Form

@[expose] public section

/-!
# The positive Dirichlet Laplacian and its integer powers

The graph is defined by the closed form on the zero-boundary Sobolev
space. Its diagonalization shows that the graph is self-adjoint, agrees
with the classical negative Laplacian on tests, and has precisely the
claimed domains for iterated application.
-/

noncomputable section

namespace Kirchhoff.Domains

open scoped InnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)}

variable {u f g : H Ω}

theorem Test.dirichletImage (φ : Test Ω) : IsDirichletImage φ.val φ.laplacian.val := by
  refine ⟨φ.toV, rfl, fun v => ?_⟩
  rw [real_inner_comm, ← V.energy_test, V.energy, V.energy, real_inner_comm]

theorem dirichlet_dense (ho : IsOpen Ω) : Dense {u : H Ω | ∃ f, IsDirichletImage u f} := by
  apply Dense.mono _ (show Dense (Set.range (Test.val (Ω := Ω))) from Test.denseRange_val ho)
  rintro _ ⟨φ, rfl⟩
  exact ⟨_, φ.dirichletImage⟩

theorem IsDirichletImage.symmetric {v : H Ω}
    (hu : IsDirichletImage u f) (hv : IsDirichletImage v g) :
    ⟪f, v⟫_ℝ = ⟪u, g⟫_ℝ := by
  obtain ⟨z, rfl, hz⟩ := hu
  obtain ⟨w, rfl, hw⟩ := hv
  rw [← hz, real_inner_comm g, ← hw, V.energy, V.energy, real_inner_comm]

namespace DirichletBasis

variable (B : DirichletBasis Ω)

theorem image_basis (i : B.ι) :
    IsDirichletImage (B.basis i) (B.ν i ^ 2 • B.basis i) := by
  refine ⟨B.mode i, B.rep i, fun v => ?_⟩
  rw [B.weak, real_inner_smul_left]

theorem image_iff_power_one (ho : IsOpen Ω) : IsDirichletImage u f ↔ B.IsPowerImage 1 u f := by
  constructor
  · intro h
    apply B.power_one_iff.mpr
    intro i
    have hi := (B.image_basis i).symmetric h
    rw [real_inner_smul_left] at hi
    exact hi.symm
  · intro h
    have hu := B.inDomain_mono (B.isPowerImage_iff.mp h).1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    obtain ⟨z, rfl⟩ := (B.half_iff_exists_val ho).mp hu
    refine ⟨z, rfl, fun v => ?_⟩
    apply (B.form_parseval ho z v).unique
    refine (B.basis.hasSum_inner_mul_inner f (V.val v)).congr_fun fun i => ?_
    rw [← real_inner_comm f, B.power_one_iff.mp h i]

theorem graph_iff (ho : IsOpen Ω) :
    IsDirichletImage u f ↔ B.InDomain 1 u ∧ B.applyPower 1 u = f :=
  (B.image_iff_power_one ho).trans B.isPowerImage_iff

/-- Spectral powers agree with successive operator applications,
including every intermediate domain condition. -/
theorem iterate_iff (ho : IsOpen Ω) (k : ℕ) :
    DirichletIterate k u f ↔ B.IsPowerImage k u f := by
  induction k generalizing f with
  | zero => rw [DirichletIterate, Nat.cast_zero, B.power_zero_iff]
  | succ k ih =>
    rw [DirichletIterate, Nat.cast_succ]
    constructor
    · rintro ⟨g, hg, hf⟩
      exact (B.power_add_iff (ih.mp hg)).mpr ((B.image_iff_power_one ho).mp hf)
    · intro hf
      have hu := B.inDomain_mono (B.isPowerImage_iff.mp hf).1 (Nat.cast_nonneg k)
        (le_add_of_nonneg_right zero_le_one)
      have hg : B.IsPowerImage k u (B.applyPower k u) := B.power_coeff hu
      exact ⟨_, ih.mpr hg, (B.image_iff_power_one ho).mpr ((B.power_add_iff hg).mp hf)⟩

theorem dInfinity_iff (ho : IsOpen Ω) : DInfinity u ↔ ∀ k : ℕ, B.InDomain k u := by
  unfold DInfinity
  simp_rw [B.iterate_iff ho, ← B.inDomain_iff_exists]

theorem dInfinity_iff_real (ho : IsOpen Ω) : DInfinity u ↔ ∀ s : ℝ, 0 ≤ s → B.InDomain s u :=
  (B.dInfinity_iff ho).trans B.inDomain_all_nat_iff

include B in
/-- The graph agrees with its adjoint relation, tested against the
whole operator domain. -/
theorem selfAdjoint_graph (ho : IsOpen Ω) :
    IsDirichletImage u f ↔
      ∀ x y, IsDirichletImage x y → ⟪y, u⟫_ℝ = ⟪x, f⟫_ℝ := by
  constructor
  · exact fun h _ _ hxy => hxy.symmetric h
  · intro h
    refine (B.image_iff_power_one ho).mpr (B.power_one_iff.mpr (fun i => ?_))
    have hi := h _ _ (B.image_basis i)
    rw [real_inner_smul_left] at hi
    exact hi.symm

include B in
theorem image_unique (ho : IsOpen Ω) (h : IsDirichletImage u f) (h' : IsDirichletImage u g) :
    f = g :=
  ((B.graph_iff ho).mp h).2.symm.trans ((B.graph_iff ho).mp h').2

end DirichletBasis

end Kirchhoff.Domains
