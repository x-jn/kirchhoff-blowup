module

public import Kirchhoff.Domains.Reconstruction.Bounds

@[expose] public section

/-!
# The classical Laplacian of the series on the open domain
-/

noncomputable section

namespace Kirchhoff.Domains.DirichletBasis

open Set Filter RealModes
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {B : DirichletBasis Ω}
  {f : B.ι → Space d → ℝ} {e : ℕ ↪ B.ι}

section Spatial

variable {g : ℕ → Space d → ℝ} {T t : ℝ} {a : ℝ → ℕ → ℝ}

/-- The local derivative bounds used twice in evaluating the Laplacian. -/
private structure SpatialBounds (Ω : Set (Space d)) (g : ℕ → Space d → ℝ) : Prop where
  smooth : ∀ n, ∀ x ∈ Ω, ContDiffAt ℝ ∞ (g n) x
  poly : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ l : ℕ, ∀ n, ∀ x ∈ Ω,
    ‖iteratedFDeriv ℝ k (g n) x‖ ≤ C * freq n ^ l

private theorem Regular.spatial_bounds (h : B.Regular f) (hΩ : SmoothBounded Ω)
    (o : Orbit (B.ν ∘ e)) : SpatialBounds Ω (fun n => f (e n)) := by
  have hd (n : ℕ) (x : Space d) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ (f (e n)) x :=
    (h.smooth _).contDiffAt (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure)
  refine ⟨hd, fun k => ?_⟩
  obtain ⟨C, hC, l, hB⟩ := h.poly o k
  refine ⟨C, hC, l, fun n x hx => ?_⟩
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn_closure
    ((hd n x hx).of_le (by simp : (k : ℕ∞ω) ≤ ∞)) (subset_closure hx)]
  exact hB n x (subset_closure hx)

private theorem SpatialBounds.partialD_bound (h : SpatialBounds Ω g) (i : Fin d) :
    SpatialBounds Ω (fun n => partialD i (g n)) := by
  have hd (n : ℕ) (x : Space d) (hx : x ∈ Ω) :
      ContDiffAt ℝ ∞ (fderiv ℝ (g n)) x := (h.smooth n x hx).fderiv_right (by simp)
  refine ⟨fun n x hx => (hd n x hx).clm_apply contDiffAt_const, fun k => ?_⟩
  obtain ⟨C, hC, l, hB⟩ := h.poly (k + 1)
  refine ⟨‖dir i‖ * C, by positivity, l, fun n x hx => ?_⟩
  rw [mul_assoc]
  refine (norm_iteratedFDeriv_clm_apply_const (c := dir i) (hd n x hx)
    (by simp : (k : ℕ∞ω) ≤ ∞)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (hB n x hx) (norm_nonneg _)

private theorem SpatialBounds.summable (h : SpatialBounds Ω g)
    (ha : RapidOn T a) (ht : t ∈ Ico 0 T) {x : Space d} (hx : x ∈ Ω) :
    Summable (fun n => a t n * g n x) := by
  obtain ⟨C, hC, l, hb⟩ := h.poly 0
  have hw (n : ℕ) : |g n x| ≤ C * freq n ^ l := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb n x hx
  have hh := ha.mul_weight (j := l) (w := fun n => g n x) hC hw
  exact (hh.summable ht).congr (fun n => mul_comm ..)

/-- Work locally in a ball, so that ordinary Fréchet differentiation
applies even if the domain is disconnected. -/
private theorem SpatialBounds.diff (h : SpatialBounds Ω g) (ho : IsOpen Ω)
    (ha : RapidOn T a) (ht : t ∈ Ico 0 T) (i : Fin d) {x : Space d} (hx : x ∈ Ω) :
    partialD i (fun y => ∑' n, a t n * g n y) x = ∑' n, a t n * partialD i (g n) x := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x hx
  have hball : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  let D (n : ℕ) (y : Space d) := a t n • fderiv ℝ (g n) y
  have hd (n : ℕ) (y : Space d) (hy : y ∈ Metric.ball x r) :
      HasFDerivAt (fun z => a t n * g n z) (D n y) y :=
    ((h.smooth n y (hsub hy)).differentiableAt (by simp)).hasFDerivAt.const_mul _
  obtain ⟨C, hC, l, hb⟩ := h.poly 1
  obtain ⟨M, hM, hm⟩ := ha t ht l
  have hn (n : ℕ) (y : Space d) (hy : y ∈ Metric.ball x r) : ‖D n y‖ ≤ C * M n := by
    have hy' := hb n y (hsub hy)
    rw [norm_iteratedFDeriv_one] at hy'
    unfold D
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hy' (abs_nonneg _)).trans ?_
    rw [mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm t ⟨ht.1, le_rfl⟩ n) hC
  have hF := hasFDerivAt_tsum_of_isPreconnected
    (F := ℝ) (f := fun (n : ℕ) (y : Space d) => a t n * g n y) (f' := D) (hM.mul_left C)
    Metric.isOpen_ball (convex_ball x r).isPreconnected hd hn hball
    (h.summable ha ht hx) hball
  have hs : Summable (fun n => D n x) :=
    .of_norm_bounded (hM.mul_left C) (fun n => hn n x hball)
  unfold partialD
  rw [hF.fderiv]
  exact (ContinuousLinearMap.apply ℝ ℝ (dir i)).map_tsum hs

private theorem SpatialBounds.diff2 (h : SpatialBounds Ω g) (ho : IsOpen Ω)
    (ha : RapidOn T a) (ht : t ∈ Ico 0 T) (i : Fin d) {x : Space d} (hx : x ∈ Ω) :
    partialD i (partialD i (fun y => ∑' n, a t n * g n y)) x =
      ∑' n, a t n * partialD i (partialD i (g n)) x := by
  have he : partialD i (fun y => ∑' n, a t n * g n y) =ᶠ[𝓝 x]
      fun y => ∑' n, a t n * partialD i (g n) y := by
    filter_upwards [ho.mem_nhds hx] with y hy using h.diff ho ha ht i hy
  refine Eq.trans ?_ ((h.partialD_bound i).diff ho ha ht i hx)
  exact congrArg (fun L : Space d →L[ℝ] ℝ => L (dir i)) he.fderiv_eq

private theorem SpatialBounds.negLap_tsum (h : SpatialBounds Ω g) (ho : IsOpen Ω)
    (ha : RapidOn T a) (ht : t ∈ Ico 0 T) {x : Space d} (hx : x ∈ Ω) :
    negLap (fun y => ∑' n, a t n * g n y) x = ∑' n, a t n * negLap (g n) x := by
  have hs (i : Fin d) (_ : i ∈ Finset.univ) :
      Summable (fun n => a t n * partialD i (partialD i (g n)) x) :=
    ((h.partialD_bound i).partialD_bound i).summable ha ht hx
  simp only [negLap, h.diff2 ho ha ht _ hx, mul_neg, Finset.mul_sum, tsum_neg]
  exact congrArg Neg.neg (Summable.tsum_finsetSum hs).symm

theorem Regular.negLap_series (h : B.Regular f) (hΩ : SmoothBounded Ω)
    (o : Orbit (B.ν ∘ e)) (ha : RapidOn T a) (ht : t ∈ Ico 0 T)
    {x : Space d} (hx : x ∈ Ω) :
    negLap (B.series e f (a t)) x = ∑' n, a t n * (B.ν (e n) ^ 2 * f (e n) x) := by
  refine ((h.spatial_bounds hΩ o).negLap_tsum hΩ.isOpen ha ht hx).trans ?_
  exact tsum_congr fun n => congrArg (a t n * ·) (h.equation (e n) x hx)

theorem Regular.negLap_wave (h : B.Regular f) (hΩ : SmoothBounded Ω)
    (e : ℕ ↪ B.ι) (o : Orbit (B.ν ∘ e)) (ht : t ∈ Ico 0 o.T)
    {x : Space d} (hx : x ∈ Ω) :
    negLap (B.wave e f o t) x = ∑' n, B.ν (e n) * o.x t n * f (e n) x := by
  refine (h.negLap_series hΩ o (o.rapid_div_freq o.motion.rapidX) ht hx).trans ?_
  refine tsum_congr fun n => ?_
  simp only [Function.comp_apply]
  field_simp [(B.pos (e n)).ne']

end Spatial

end Kirchhoff.Domains.DirichletBasis
