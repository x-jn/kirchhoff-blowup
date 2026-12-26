module

public import Kirchhoff.Domains.Compact.Poincare
public import Kirchhoff.Domains.Compact.Averaging
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

/-!
# Compactness of the form embedding

We discretize the smooth tests in the unit graph ball by sampling a fixed
local average at finitely many points. If two tests have the same finite
record, the estimate for their difference bounds the L² distance. Density
in the graph norm then gives compactness of the Dirichlet embedding.
-/

noncomputable section

namespace Kirchhoff.Domains

open MeasureTheory Set Metric Function

variable {d : ℕ} {Ω : Set (Space d)}

namespace Rellich

private theorem test_bounds (u : Test Ω) (hu : ‖u.toV‖ < 1) :
    ‖u.val‖ ≤ 1 ∧ ‖u.grad‖ ≤ 1 := by
  have h := V.inner_eq u.toV u.toV
  simp only [V.mass, V.energy, Test.val_toV, Test.grad_toV, real_inner_self_eq_norm_sq] at h
  constructor <;> nlinarith [norm_nonneg u.toV, sq_nonneg ‖u.grad‖, sq_nonneg ‖u.val‖]

private theorem difference (u v : Test Ω) :
    ∃ w : Test Ω, w.f = u.f - v.f ∧ w.val = u.val - v.val ∧ w.grad = u.grad - v.grad := by
  let w := u.plus (v.scale (-1))
  have hp : w.pair = u.pair - v.pair := by
    unfold w
    rw [Test.pair_plus, Test.pair_scale, neg_one_smul, sub_eq_add_neg]
  exact ⟨w, by simp [w, Test.plus, Test.scale, sub_eq_add_neg],
    congrArg (fun z : Pair Ω => z.ofLp.1) hp, congrArg (fun z : Pair Ω => z.ofLp.2) hp⟩

private theorem test_L1 (hb : Bornology.IsBounded Ω) (u : Test Ω)
    (hu : ‖u.val‖ ≤ 2) : (∫ x, ‖u.f x‖) ≤ 4 + volume.real Ω := by
  have e : (∫ x in Ω, ‖u.f x‖) = ∫ x, ‖u.f x‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [outside u x hx, norm_zero])
  have hi : IntegrableOn (fun x => u.f x ^ 2) Ω volume := u.memLp.integrable_sq
  have hj : IntegrableOn (fun _ => (1 : ℝ)) Ω volume := integrableOn_const hb.measure_lt_top.ne
  rw [← e]
  calc
    _ ≤ ∫ x in Ω, (u.f x ^ 2 + 1) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (hi.add hj)
        (ae_of_all _ fun x => ?_)
      change ‖u.f x‖ ≤ u.f x ^ 2 + 1
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (u.f x), sq_nonneg (|u.f x| - 1)]
    _ ≤ 4 + volume.real Ω := by
      rw [integral_add hi hj, integral_sq_toLp u.memLp, setIntegral_const, smul_eq_mul, mul_one]
      change ‖u.val‖ ^ 2 + _ ≤ _
      nlinarith [norm_nonneg u.val]

private theorem close_of_samples (hb : Bornology.IsBounded Ω)
    (u v : Test Ω) (hu : ‖u.toV‖ < 1) (hv : ‖v.toV‖ < 1)
    (φ : ContDiffBump (0 : Space d)) {ε b : ℝ} (hε : 0 < ε)
    (hr : 4 * d * φ.rOut < ε ^ 2 / 2) (hb₀ : 0 < b)
    (hsmall : (4 + volume.real Ω) * b < ε ^ 2 / 2)
    (h : ∀ x ∈ Ω, ‖sample (φ.normed volume) (u.f - v.f) x‖ ≤ b) :
    dist u.val v.val < ε := by
  obtain ⟨w, hw, hwv, hwg⟩ := difference u v
  obtain ⟨hu₁, hu₂⟩ := test_bounds u hu
  obtain ⟨hv₁, hv₂⟩ := test_bounds v hv
  have hval : ‖w.val‖ ≤ 2 := hwv ▸ by linarith [norm_sub_le u.val v.val]
  have hgrad : ‖w.grad‖ ≤ 2 := hwg ▸ by linarith [norm_sub_le u.grad v.grad]
  have hcorr (y : Space d) (hy : ‖y‖ < φ.rOut) :
      ‖corr w.f y - ∫ x, w.f x ^ 2‖ ≤ ε ^ 2 / 2 := by
    rw [test_sq]
    refine (test_corr w y).trans (le_trans ?_ hr.le)
    have hprod := mul_le_mul hgrad hval (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    have H := mul_le_mul_of_nonneg_left
      (mul_le_mul hy.le hprod (by positivity) φ.rOut_pos.le) (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    linarith
  have hm (x : Space d) (hx : w.f x ≠ 0) : ‖sample (φ.normed volume) w.f x‖ ≤ b := by
    rw [hw]
    exact h x (by by_contra hn; exact hx (outside w x hn))
  have hs := sq_le_of_sample φ w.smooth.continuous w.compact hcorr hm
  rw [test_sq] at hs
  rw [dist_eq_norm, ← hwv]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  linarith [mul_le_mul_of_nonneg_left (test_L1 hb w hval) hb₀.le]

/-- Relative compactness on the smooth core, with respect to the actual
restricted Lebesgue norm on the domain. -/
theorem tests_totallyBounded (hb : Bornology.IsBounded Ω) :
    TotallyBounded (V.proj Ω '' (ball 0 1 ∩ range (Test.toV (Ω := Ω)))) := by
  let S := V.proj Ω '' (ball 0 1 ∩ range (Test.toV (Ω := Ω)))
  have hex (x : S) : ∃ u : Test Ω, ‖u.toV‖ < 1 ∧ u.val = x.val := by
    obtain ⟨_, ⟨hb', ⟨u, rfl⟩⟩, he⟩ := x.property
    exact ⟨u, by simpa using hb', he⟩
  choose u hu using hex
  refine Metric.totallyBounded_of_finite_discretization ?_
  intro ε hε
  have hhalf : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨r, hr, hr'⟩ := exists_pos_mul_lt hhalf (4 * d)
  obtain ⟨b, hb₀, hb'⟩ := exists_pos_mul_lt hhalf (4 + volume.real Ω)
  let φ : ContDiffBump (0 : Space d) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hL (x : S) : (∫ y, ‖(u x).f y‖) ≤ 4 + volume.real Ω :=
    test_L1 hb _ ((test_bounds _ (hu x).1).1.trans (by norm_num))
  obtain ⟨β, inst, F, hF⟩ := finite_samples hb (φ.continuous_normed (μ := volume))
    φ.hasCompactSupport_normed (fun x => (u x).f) (fun x => (u x).smooth.continuous)
    (fun x => (u x).compact) hL b hb₀
  refine ⟨β, inst, F, fun i j hij => ?_⟩
  rw [← (hu i).2, ← (hu j).2]
  exact close_of_samples hb _ _ (hu i).1 (hu j).1 φ hε hr' hb₀ hb' (hF i j hij)

end Rellich

/-- The real Dirichlet form domain embeds compactly into L². -/
theorem V.compact_proj (_hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    IsCompactOperator (V.proj Ω) := by
  refine (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image _).mpr
    ⟨ball 0 1, ball_mem_nhds _ zero_lt_one, ?_⟩
  refine ((Rellich.tests_totallyBounded hb).closure.subset ?_).closure.isCompact_of_isClosed
    isClosed_closure
  refine (image_mono ?_).trans (image_closure_subset_closure_image (V.proj Ω).continuous)
  exact fun u hu => isOpen_ball.inter_closure ⟨hu, Test.denseRange_toV Ω u⟩

end Kirchhoff.Domains
