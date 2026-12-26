module

public import Kirchhoff.Domains.Difference.Graph
public import Kirchhoff.Domains.Shear.PullTest
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UrysohnsLemma

/-!
# Strong convergence of the localized shear quotients

For a fixed compactly supported multiplier all relevant translates of its
support lie in one compact set. Truncate the slope of the graph outside
that set. On tests the truncated expression gives the exact derivative
after multiplication. Isometry of the pullbacks gives uniform convergence
of these derivatives as tests converge in the form norm.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Chart

open MeasureTheory Filter Set Difference
open scoped ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d}

def fullPartial (ho : IsOpen Ω) (j : Fin d) : V Ω →L[ℝ] Full d :=
  (zeroExt ho).toContinuousLinearMap ∘L
    (PiLp.proj 2 (fun _ : Fin d => H Ω) j ∘L V.gradient Ω)

variable (c : Chart Ω p) (ho : IsOpen Ω) (k : Fin d)
  {b : Space d → ℝ}

private theorem slope_continuous : Continuous (partialD k c.g) :=
  ((c.smooth.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := dir k))).continuous

private theorem localized_slope (hk : HasCompactSupport b) :
    ∃ B : Space d → ℝ, Continuous B ∧ HasCompactSupport B ∧
    ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ tsupport b,
      B (c.shift k t x) = partialD k c.g (c.shift k t x) := by
  let K := (fun z : ℝ × Space d => c.shift k z.1 z.2) ''
    (Icc (-1 : ℝ) 1 ×ˢ tsupport b)
  have hc : IsCompact K :=
    (isCompact_Icc.prod hk).image (c.smooth_shift_joint k).continuous
  obtain ⟨a, ha, _, hak, _⟩ :=
    exists_continuous_one_zero_of_isCompact hc isClosed_empty (disjoint_empty _)
  refine ⟨fun x => a x * partialD k c.g x,
    a.continuous.mul (c.slope_continuous k), hak.mul_right, ?_⟩
  intro t ht x hx
  have h : a (c.shift k t x) = 1 :=
    ha (show c.shift k t x ∈ K from ⟨(t,x), ⟨Ioo_subset_Icc_self ht, hx⟩, rfl⟩)
  simp only [h, one_mul]

private theorem deriv_local_test (hc : Continuous b) (hk : HasCompactSupport b)
    {B : Space d → ℝ} (hBc : Continuous B) (hBk : HasCompactSupport B)
    (φ : Test Ω) (t : ℝ)
    (hB : ∀ x ∈ tsupport b, B (c.shift k t x) = partialD k c.g (c.shift k t x)) :
    HasDerivAt (fun s => mulOp b (c.pull k s (zeroExt ho φ.val)))
      (mulOp b (c.pull k t (zeroExt ho (φ.grad k) + mulOp B (zeroExt ho (φ.grad c.i))))) t := by
  let F (x : Space d) := partialD k φ.f x + partialD k c.g x * partialD c.i φ.f x
  have hcF : Continuous F := (φ.der k).smooth.continuous.add
    ((c.slope_continuous k).mul (φ.der c.i).smooth.continuous)
  have hkF : HasCompactSupport F :=
    (φ.der k).compact.add (φ.der c.i).compact.mul_left
  have hm : MemLp F 2 volume := hcF.memLp_of_hasCompactSupport hkF
  let G := hm.toLp F
  have hG : G =ᵐ[volume] F := hm.coeFn_toLp
  let P := zeroExt ho (φ.grad k) + mulOp B (zeroExt ho (φ.grad c.i))
  have hP : P =ᵐ[volume] fun x => partialD k φ.f x + B x * partialD c.i φ.f x := by
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [φ.zeroExt_grad ho k, φ.zeroExt_grad ho c.i,
      mulOp_ae hBc hBk (zeroExt ho (φ.grad c.i))] with x h₁ h₂ h₃
    rw [Pi.add_apply, h₁, h₃, h₂]
  have he : mulOp b (c.pull k t P) = mulOp b (c.pull k t G) := by
    apply Lp.ext
    filter_upwards [mulOp_ae hc hk (c.pull k t P), mulOp_ae hc hk (c.pull k t G),
      c.pull_ae_of k t hP, c.pull_ae_of k t hG] with x hp hg hp' hg'
    rw [hp, hg]
    by_cases hx : x ∈ tsupport b
    · rw [hp', hg', hB x hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  rw [show mulOp b (c.pull k t (zeroExt ho (φ.grad k) + mulOp B (zeroExt ho (φ.grad c.i)))) =
    mulOp b (c.pull k t G) from he]
  exact (mulOp b).hasFDerivAt.comp_hasDerivAt t (c.deriv_pull_test ho k φ t hG)

private theorem uniform_pull {G : ℕ → Full d} {F : Full d}
    (hg : Tendsto G atTop (𝓝 F)) (b : Space d → ℝ) :
    TendstoUniformlyOn (fun n t => mulOp b (c.pull k t (G n)))
      (fun t => mulOp b (c.pull k t F)) atTop (Ioo (-1 : ℝ) 1) := by
  have hm : Tendsto (fun n => ‖mulOp b‖ * dist (G n) F) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_dist_tendsto_zero.mp hg).const_mul ‖mulOp b‖
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hm.eventually_lt_const hε] with n hn t _
  rw [dist_comm, dist_eq_norm, ← map_sub]
  refine ((mulOp b).le_opNorm _).trans_lt ?_
  rw [← dist_eq_norm, (c.pull k t).isometry.dist_eq]
  exact hn

private theorem deriv_local (hc : Continuous b) (hk : HasCompactSupport b)
    {B : Space d → ℝ} (hBc : Continuous B) (hBk : HasCompactSupport B)
    (hB : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ tsupport b, B (c.shift k t x) =
        partialD k c.g (c.shift k t x)) (u : V Ω) :
    HasDerivAt (fun s => mulOp b (c.pull k s (zeroExt ho (V.val u))))
      (mulOp b (c.pull k 0 (zeroExt ho (V.grad u k) + mulOp B (zeroExt ho (V.grad u c.i))))) 0 := by
  let X (z : V Ω) := zeroExt ho (V.val z)
  let Y (z : V Ω) := zeroExt ho (V.grad z k) + mulOp B (zeroExt ho (V.grad z c.i))
  have hx : Continuous X := (zeroExt ho).continuous.comp (V.proj Ω).continuous
  have hy : Continuous Y := by unfold Y V.grad; fun_prop
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_seq_limit.mp (Test.denseRange_toV Ω u)
  refine hasDerivAt_of_tendstoUniformlyOn
    (f := fun n t => mulOp b (c.pull k t (X (z n))))
    isOpen_Ioo (c.uniform_pull k ((hy.tendsto u).comp hz') b) ?_ ?_ (by constructor <;> norm_num)
  · filter_upwards with n t ht
    obtain ⟨φ, hφ⟩ := hz n
    simp only [Function.comp_apply, ← hφ]
    exact c.deriv_local_test ho k hc hk hBc hBk φ t (hB t ht)
  · intro t _
    exact ((mulOp b).continuous.tendsto _).comp
      (((c.pull k t).continuous.tendsto _).comp ((hx.tendsto u).comp hz'))

/-- A continuous compactly supported multiplier suffices for local convergence.
No bound on the chart gradient at infinity enters the result. -/
theorem delta_lim (u : V Ω) (hc : Continuous b) (hk : HasCompactSupport b) :
    Tendsto (fun h => mulOp b (c.delta k h (zeroExt ho (V.val u)))) (𝓝[≠] 0)
      (𝓝 (mulOp b (zeroExt ho (V.grad u k)) +
        mulOp (b * partialD k c.g) (zeroExt ho (V.grad u c.i)))) := by
  obtain ⟨B, hBc, hBk, hB⟩ := c.localized_slope k hk
  have hb : b * B = b * partialD k c.g := by
    funext x
    by_cases hx : x ∈ tsupport b
    · have h : B x = partialD k c.g x := by
        simpa only [c.shift_zero] using hB 0 (by constructor <;> norm_num) x hx
      rw [Pi.mul_apply, Pi.mul_apply, h]
    · simp only [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have he := (c.deriv_local ho k hc hk hBc hBk hB u).tendsto_slope_zero
  simp only [c.pull_zero, zero_add] at he
  rw [map_add, ← mulOp_mul hc hk hBc hBk, hb] at he
  refine he.congr' ?_
  filter_upwards with h
  simp only [delta, map_smul, map_sub]

/-- Cutoff times the tangential weak gradient, restricted to the domain. -/
def target : V Ω →L[ℝ] H Ω :=
  restrictFull Ω ∘L (mulOp c.cutoff ∘L fullPartial ho k +
    mulOp (c.cutoff * partialD k c.g) ∘L fullPartial ho c.i)

theorem target_ae (u : V Ω) :
    ∀ᵐ x ∂μ Ω, c.target ho k u x =
      c.cutoff x * (V.grad u k x + partialD k c.g x * V.grad u c.i x) := by
  let A := mulOp c.cutoff (zeroExt ho (V.grad u k))
  let B := mulOp (c.cutoff * partialD k c.g) (zeroExt ho (V.grad u c.i))
  have hA : A =ᵐ[μ Ω] fun x => c.cutoff x * zeroExt ho (V.grad u k) x :=
    (mulOp_ae c.smooth_cutoff.continuous c.compact_cutoff _).restrict
  have hB : B =ᵐ[μ Ω] fun x =>
      (c.cutoff * partialD k c.g) x * zeroExt ho (V.grad u c.i) x :=
    (mulOp_ae (c.smooth_cutoff.continuous.mul (c.slope_continuous k))
      c.compact_cutoff.mul_right _).restrict
  filter_upwards [restrictFull_ae Ω (A + B), (Lp.coeFn_add A B).restrict (s := Ω), hA, hB,
    zeroExt_restrict ho (V.grad u k), zeroExt_restrict ho (V.grad u c.i)]
    with x hr hs ha hb hk hi
  change restrictFull Ω (A + B) x = _
  rw [hr, hs, Pi.add_apply, ha, hb, hk, hi, Pi.mul_apply, mul_add, mul_assoc]

variable {k}

theorem step_lim (hk : k ≠ c.i) (u : V Ω) :
    Tendsto (fun h => V.val (c.step ho k h u)) (𝓝[≠] 0) (𝓝 (c.target ho k u)) := by
  have he := c.delta_lim ho k u c.smooth_cutoff.continuous c.compact_cutoff
  refine (((restrictFull Ω).continuous.tendsto _).comp he).congr' ?_
  filter_upwards [c.step_val ho hk] with h hh
  rw [Function.comp_apply, ← hh, restrictFull_zeroExt]

end Kirchhoff.Domains.Chart
