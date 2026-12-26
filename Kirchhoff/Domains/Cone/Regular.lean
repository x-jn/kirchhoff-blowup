module

public import Kirchhoff.Domains.Cone.Chart
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module

/-!
# Local defining functions and coordinate graph charts

An arbitrary smooth defining function with nonzero differential supplies
the geometric chart used in the Dirichlet argument. The implicit function
only has to solve the defining equation locally. A cutoff in the base
coordinates gives the globally defined graph used by the shear maps.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains

open Set Filter Metric
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d}

namespace Chart

/-- A smooth germ on a neighborhood can be used as a globally smooth function
after shrinking the neighborhood. -/
private theorem extend_germ {f : Space d → ℝ}
    (h : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x) :
    ∃ g : Space d → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 p] f := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h
  let b : ContDiffBump p := ⟨r/4, r/2, by linarith, by linarith⟩
  refine ⟨fun x => b x * f x, contDiff_iff_contDiffAt.mpr (fun x => ?_), ?_⟩
  · by_cases hx : x ∈ tsupport b
    · rw [b.tsupport_eq] at hx
      exact b.contDiff.contDiffAt.mul (hsub (closedBall_subset_ball (half_lt_self hr) hx))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      exact (congrArg (fun t => t * f y) hy).trans (zero_mul _)
  · filter_upwards [b.eventuallyEq_one] with y hy
    exact (congrArg (fun t => t * f y) hy).trans (one_mul _)

private theorem invertible_scalar (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : L.IsInvertible := by
  let M := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := M)
  · apply ContinuousLinearMap.ext_ring
    simp [M, h]
  · apply ContinuousLinearMap.ext_ring
    simp [M, h]

/-- The scalar implicit function is smooth throughout a neighborhood. The
local uniqueness in the implicit function theorem identifies it at each
nearby center before taking a single smooth extension. -/
private theorem implicit_germ {F : Space d × ℝ → ℝ} (hf : ContDiff ℝ ∞ F)
    (hne : fderiv ℝ F (p, 0) (0, 1) ≠ 0) :
    ∃ g : Space d → ℝ, ContDiff ℝ ∞ g ∧ g p = 0 ∧
      ∀ᶠ x in 𝓝 p, F (x, g x) = F (p, 0) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hs := hf.contDiffAt (x := (p, 0))
  have hi := invertible_scalar (fderiv ℝ F (p, 0) ∘L .inr ℝ _ _) hne
  let ψ : Space d → ℝ := hs.implicitFunction hn hi
  have hψ : ψ p = 0 := hs.implicitFunction_apply_self hn hi
  have hsm : ContDiffAt ℝ ∞ ψ p := hs.contDiffAt_implicitFunction hn hi
  have he : ∀ᶠ x in 𝓝 p, F (x, ψ x) = F (p, 0) := hs.eventually_apply_implicitFunction hn hi
  have hne' : ∀ᶠ x in 𝓝 p, fderiv ℝ F (x, ψ x) (0, 1) ≠ 0 := by
    have hc : ContinuousAt (fun x => fderiv ℝ F (x, ψ x) (0, 1)) p :=
      ((hf.continuous_fderiv hn).continuousAt.comp
        (continuousAt_id.prodMk hsm.continuousAt)).clm_apply continuousAt_const
    exact hc.eventually_ne (by simpa [hψ] using hne)
  have hlocal : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ ψ x := by
    filter_upwards [hne', he.eventually_nhds, (hsm.of_le (show 0 ≤ ∞ by simp)).eventually
      (by simp)] with x hx hex hcx
    have hix := invertible_scalar (fderiv ℝ F (x, ψ x) ∘L .inr ℝ _ _) hx
    have hfx := hf.contDiffAt (x := (x, ψ x))
    refine (hfx.contDiffAt_implicitFunction hn hix).congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun y => (y, ψ y)) x :=
      continuousAt_id.prodMk hcx.continuousAt
    filter_upwards [hcont.eventually (hfx.eventually_apply_eq_iff_implicitFunction hn hix),
      hex] with y hy hy'
    exact (hy.mp (hy'.trans hex.self_of_nhds.symm)).symm
  obtain ⟨g, hg, hgψ⟩ := extend_germ hlocal
  refine ⟨g, hg, hgψ.eq_of_nhds.trans hψ, ?_⟩
  filter_upwards [hgψ, he] with x hx hx'
  rwa [hx]

private theorem direction_exists (L : Space d →L[ℝ] ℝ) (h : L ≠ 0) :
    ∃ i, L (dir i) ≠ 0 := by
  by_contra! he
  apply h
  apply ContinuousLinearMap.ext
  intro x
  change L x = 0
  rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x, map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [map_smul, EuclideanSpace.basisFun_apply]
    exact (congrArg (fun t => _ • t) (he i)).trans (smul_zero _)

private theorem vertical_root {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : f p = 0) (i : Fin d) (hi : fderiv ℝ f p (dir i) ≠ 0) :
    ∃ g : Space d → ℝ, ContDiff ℝ ∞ g ∧ g p = 0 ∧
      ∀ᶠ x in 𝓝 p, f (x + g x • dir i) = 0 := by
  let T : Space d × ℝ → Space d := fun z => z.1 + z.2 • dir i
  have hT : ContDiff ℝ ∞ T := contDiff_fst.add (contDiff_snd.smul_const _)
  have hT' := (hasFDerivAt_fst (𝕜 := ℝ) (p := (p, (0 : ℝ)))).add
    (hasFDerivAt_snd.smul_const (dir i))
  have hF := ((hf.differentiable (by simp) (T (p, 0))).hasFDerivAt).comp _ hT'
  have hne : fderiv ℝ (f ∘ T) (p, 0) (0, 1) ≠ 0 := by
    rw [show fderiv ℝ (f ∘ T) (p, 0) = _ from hF.fderiv]
    simpa [T] using hi
  obtain ⟨g, hg, hgp, he⟩ := implicit_germ (hf.comp hT) hne
  exact ⟨g, hg, hgp, by simpa [Function.comp_def, T, hp] using he⟩

/-- Projection parallel to a chosen coordinate axis onto the affine plane
through the chart center. -/
private def baseProjection (p : Space d) (i : Fin d) (x : Space d) :=
  x + (p i - x i) • dir i

private theorem projection_flat (i : Fin d) (x : Space d) (t : ℝ) :
    baseProjection p i (x + t • dir i) = baseProjection p i x := by
  have hi : dir i i = 1 := by simp [dir]
  simp only [baseProjection, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hi]
  module

private theorem graph_germ {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : f p = 0) (i : Fin d) (hi : fderiv ℝ f p (dir i) ≠ 0) :
    ∃ g : Space d → ℝ, ContDiff ℝ ∞ g ∧ g p = p i ∧
      (∀ x (t : ℝ), g (x + t • dir i) = g x) ∧
      ∀ᶠ x in 𝓝 p, f (x - (x i - g x) • dir i) = 0 := by
  obtain ⟨u, hu, hup, he⟩ := vertical_root hf hp i hi
  let P := baseProjection p i
  have hP : ContDiff ℝ ∞ P := contDiff_id.add
    ((contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).smul_const _)
  have hPp : P p = p := by simp [P, baseProjection]
  have hpt : Tendsto P (𝓝 p) (𝓝 p) := by
    simpa only [hPp] using hP.continuous.continuousAt.tendsto (x := p)
  let g := fun x => p i + u (P x)
  refine ⟨g, contDiff_const.add (hu.comp hP), by simp [g, hPp, hup], ?_, ?_⟩
  · intro x t
    exact congrArg (fun z => p i + u z) (projection_flat _ _ _)
  · filter_upwards [hpt.eventually he] with x hx
    refine Eq.trans (congrArg f ?_) hx
    simp only [g, P, baseProjection]
    module

private theorem sign_test {a t u : ℝ} (ha : a ≠ 0)
    (h : |u - t * a| ≤ |a| / 2 * |t|) : 0 < u ↔ 0 < a / |a| * t := by
  rw [div_mul_eq_mul_div, mul_comm a t, div_pos_iff_of_pos_right (abs_pos.mpr ha)]
  rw [show |a| / 2 * |t| = |t * a| / 2 by rw [abs_mul]; ring] at h
  rcases le_total 0 (t * a) with hta | hta
  · rw [abs_of_nonneg hta] at h
    constructor <;> intro <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  · rw [abs_of_nonpos hta] at h
    constructor <;> intro <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

private theorem graph_sign {f g : Space d → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin d) (hi : fderiv ℝ f p (dir i) ≠ 0)
    (hg : ContDiff ℝ ∞ g) (hgp : g p = p i)
    (he : ∀ᶠ x in 𝓝 p, f (x - (x i - g x) • dir i) = 0) :
    ∃ q : ℝ, |q| = 1 ∧ ∀ᶠ x in 𝓝 p, 0 < f x ↔ 0 < q * (x i - g x) := by
  let a := fderiv ℝ f p (dir i)
  refine ⟨a / |a|, by rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr hi)], ?_⟩
  let y : Space d → Space d := fun x => x - (x i - g x) • dir i
  have hy : Continuous y := continuous_id.sub
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub hg.continuous).smul continuous_const)
  have ht : Tendsto (fun x => (x, y x)) (𝓝 p) (𝓝 (p, p)) := by
    have h := (continuous_id.prodMk hy).continuousAt (x := p)
    simpa [ContinuousAt, y, hgp] using h
  have hlin := (hf.contDiffAt (x := p)).hasStrictFDerivAt_fderiv (by simp)
  have hn : ‖dir i‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).norm_eq_one i
  filter_upwards [he, ht.eventually (hlin.isLittleO.def (half_pos (abs_pos.mpr hi)))] with x hx h
  apply sign_test hi
  simpa only [y, hx, sub_zero, sub_sub_cancel, map_smul, smul_eq_mul, norm_smul, hn, mul_one,
    Real.norm_eq_abs] using h

/-- A regular local defining equation supplies a graph along one of the
ambient coordinate axes, with either orientation. -/
theorem of_definingFunction {U : Set (Space d)} {f : Space d → ℝ}
    (hu : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hz : f p = 0)
    (hd : fderiv ℝ f p ≠ 0) (h : ∀ x ∈ U, x ∈ Ω ↔ 0 < f x) :
    Nonempty (Chart Ω p) := by
  obtain ⟨F, hF, he⟩ := extend_germ (f := f) (p := p)
    ((hu.eventually_mem hp).mono fun x hx => (hf x hx).contDiffAt (hu.mem_nhds hx))
  have hF0 := he.eq_of_nhds.trans hz
  have hFd : fderiv ℝ F p ≠ 0 := by rwa [he.fderiv_eq]
  obtain ⟨i, hi⟩ := direction_exists _ hFd
  obtain ⟨g, hg, hgp, hflat, hroot⟩ := graph_germ hF hF0 i hi
  obtain ⟨q, hq, hsign⟩ := graph_sign hF i hi hg hgp hroot
  have hgraph : ∀ᶠ x in 𝓝 p, x ∈ Ω ↔ 0 < q * (x i - g x) := by
    filter_upwards [hu.eventually_mem hp, he, hsign] with x hx he' hsign'
    rw [h x hx, ← he', hsign']
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hgraph
  exact ⟨⟨i, q, hq, g, hg, hflat, r, hr, fun _ hx => hsub hx⟩⟩

/-- In the opposite direction the chart height itself is a submersion. -/
theorem height_differential_ne (c : Chart Ω p) (x : Space d) : fderiv ℝ c.height x ≠ 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + (t * c.sign) • dir c.i)
      (c.sign • dir c.i) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const c.sign).smul_const
      (dir c.i)).const_add x)
  have hcomp := ((c.height_smooth.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt
    (0 : ℝ) hline
  have he : HasDerivAt (c.height ∘ (fun t : ℝ => x + (t * c.sign) • dir c.i)) 1 0 := by
    simp only [Function.comp_def, c.height_add_vertical]
    exact (hasDerivAt_id' (0 : ℝ)).const_add _
  have h1 := hcomp.unique he
  intro hzero
  simp [hzero] at h1

end Chart

theorem RegularBoundary.chart (h : RegularBoundary Ω) (hp : p ∈ frontier Ω) :
    Nonempty (Chart Ω p) := by
  obtain ⟨_, _, hu, hpU, hf, hz, hd, hs⟩ := h p hp
  exact Chart.of_definingFunction hu hpU hf hz hd hs

/-- One can start from local defining functions without choosing global
graph extensions or preferred coordinate directions. -/
theorem SmoothBounded.of_regular (hne : Ω.Nonempty) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (h : RegularBoundary Ω) : SmoothBounded Ω :=
  ⟨hne, ho, hb, fun _ hp => h.chart hp⟩

theorem SmoothBounded.regular (h : SmoothBounded Ω) : RegularBoundary Ω := by
  intro p hp
  obtain ⟨c⟩ := h.charts p hp
  exact ⟨ball p c.r, c.height, isOpen_ball, mem_ball_self c.pos, c.height_smooth.contDiffOn,
    c.height_zero h.isOpen hp, c.height_differential_ne _, c.graph⟩

theorem smoothBounded_iff_regular : SmoothBounded Ω ↔
    Ω.Nonempty ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ RegularBoundary Ω :=
  ⟨fun h => ⟨h.nonempty, h.isOpen, h.bounded, h.regular⟩,
    fun ⟨hne, ho, hb, hr⟩ => SmoothBounded.of_regular hne ho hb hr⟩

end Kirchhoff.Domains
