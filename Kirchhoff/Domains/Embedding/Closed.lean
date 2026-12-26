module

public import Kirchhoff.Domains.Cone.Basic
public import Kirchhoff.Domains.Embedding.Correction
public import Kirchhoff.Domains.Identification.Average
public import Kirchhoff.Domains.Identification.Boundary
public import Kirchhoff.Domains.Jets.Representation
public import Kirchhoff.Domains.Reconstruction.Basic
public import Kirchhoff.Domains.Regularity.Patch
public import Kirchhoff.Domains.Weak.Glue

/-!
# From local weak derivative estimates to a smooth basis on the closure

Each chart uses one averaging cone at every derivative order. Uniqueness
of continuous representatives on overlaps and compactness give a single
family on the whole closure with quantitative bounds in the physical
frequency. The closed Dirichlet form fixes the trace and the equation.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains

open MeasureTheory Set Metric TopologicalSpace
open scoped ContDiff InnerProductSpace

namespace Embedding

variable {d : ℕ} {Ω W : Set (Space d)} {p : Space d} {U : Opens (Space d)}
  {I : Type} {ρ : I → ℝ} {u : I → H Ω}

/-- The zeroth limit represents the original Lebesgue class. -/
theorem LocalJet.on_patch (P : LocalJet Ω U ρ)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hs : Ω ∩ W ⊆ U)
    (c : Cone U (closure Ω ∩ W))
    (hu : ∀ a, Weak.ofL2 U (u a) = Weak.ofL2 U (P.v [] a)) :
    JetsOn ρ u W := by
  obtain ⟨f, hf, hd, hpoly⟩ := P.local_limits c hb
  refine ⟨f, fun a => ?_, hd, hpoly⟩
  filter_upwards [ae_restrict_mem ho.measurableSet, c.φ.ae_avg ho hb (P.v [] a),
    (Weak.ofL2_eq_iff U).mp (hu a)] with x hx hlim he hxW
  rw [c.mass, one_mul] at hlim
  exact (tendsto_nhds_unique (hf [] a x ⟨subset_closure hx, hxW⟩) hlim).trans
    (he (hs ⟨hx, hxW⟩)).symm

/-- A local quantitative embedding for all derivatives in the weak sense.
A chart is needed only to supply the admissible cone of centers. -/
theorem jets_of_weak_estimates (c : Chart Ω p) (hΩ : SmoothBounded Ω)
    (h : ∀ w : List (Fin d), Regularity.L2Controlled Ω ρ
      (fun a => Weak.jet w (Weak.ofL2 (Regularity.patch c hΩ.isOpen) (u a)))) :
    ∃ r > 0, JetsOn ρ u (ball p r) := by
  unfold Regularity.L2Controlled at h
  choose v hv he using h
  let U := Regularity.patch c hΩ.isOpen
  have hder (w : List (Fin d)) (a : I) (i : Fin d) :
      Weak.der i (Weak.ofL2 U (v w a)) = Weak.ofL2 U (v (i :: w) a) := by
    exact (congrArg (Weak.der i) (he w a).symm).trans (he (i :: w) a)
  let P : LocalJet Ω U ρ := ⟨v, hv, hder⟩
  obtain ⟨r, hr, hr', ⟨cone⟩⟩ := cone_exists c
  have hs : Ω ∩ ball p r ⊆ U := fun _ hx => ⟨hx.1, ball_subset_ball hr' hx.2⟩
  exact ⟨r, hr, P.on_patch hΩ.isOpen hΩ.bounded hs cone (fun a => he [] a)⟩

end Embedding

namespace DirichletBasis

variable {d : ℕ} {Ω : Set (Space d)} (B : DirichletBasis Ω)

/-- The weak eigen-equation fixes the pointwise Laplacian and the
boundary condition of the representatives obtained by gluing. -/
theorem regular_of_jets (hΩ : SmoothBounded Ω)
    (hj : Embedding.JetsOn B.ν B.basis univ) :
    ∃ f : B.ι → Space d → ℝ, B.Regular f := by
  obtain ⟨f, he, hf, hb⟩ := hj.represent hΩ.uniqueDiffOn_closure
  have hue (a : B.ι) : (V.val (B.mode a) : Space d → ℝ) =ᵐ[μ Ω] f a := by
    rw [B.rep]
    exact he a
  refine ⟨f, he, hf, hb,
    fun a => Embedding.boundary_zero_of_smooth hΩ (B.mode a) (hf a) (hue a), ?_⟩
  intro a x hx
  have hwe (v : V Ω) : V.energy (B.mode a) v =
      ⟪B.ν a ^ 2 • B.basis a, V.val v⟫_ℝ := by
    rw [B.weak, real_inner_smul_left]
  have hs : ContDiffOn ℝ ∞ (f a) Ω := (hf a).mono subset_closure
  have hrep : ((B.ν a ^ 2 • B.basis a : H Ω) : Space d → ℝ) =ᵐ[μ Ω]
      fun y => B.ν a ^ 2 * f a y := by
    filter_upwards [Lp.coeFn_smul (B.ν a ^ 2) (B.basis a), he a] with y hy hfy
    rw [hy, Pi.smul_apply, smul_eq_mul, hfy]
  exact V.negLap_eq_on hΩ.isOpen (B.mode a) hs (hue a) hwe
    (continuousOn_const.mul hs.continuousOn) hrep hx

end DirichletBasis

end Kirchhoff.Domains
