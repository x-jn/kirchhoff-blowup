module

public import Kirchhoff.Domains.Compact.Correlation
public import Kirchhoff.Domains.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# From autocorrelations to finitely many scalar observations

A small average of translates of a test function determines its pairing
with the original function up to a uniform error. The averages at different
centres have a common modulus of continuity on an L¹-bounded family.
Finite nets of centres and of scalar values therefore suffice.
-/

noncomputable section

namespace Kirchhoff.Domains.Rellich

open MeasureTheory Filter Set Metric Function

section Averages

variable {X : Type} [NormedAddCommGroup X] [MeasureSpace X]
  [BorelSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
  {k f g : X → ℝ}

/-- Pairing with the kernel translated to centre `x`. -/
def sample (k f : X → ℝ) (x : X) : ℝ := ∫ y, k (y - x) * f y

private theorem sample_integrable (hk : Continuous k)
    (hf : Continuous f) (hs : HasCompactSupport f) (x : X) :
    Integrable (fun y => k (y - x) * f y) volume :=
  ((hk.comp (continuous_id.sub continuous_const)).mul hf).integrable_of_hasCompactSupport
    (hs.mul_left (f := fun y => k (y - x)))

theorem sample_sub (hk : Continuous k)
    (hf : Continuous f) (hs : HasCompactSupport f) (hg : Continuous g)
    (ht : HasCompactSupport g) (x : X) :
    sample k (f - g) x = sample k f x - sample k g x := by
  unfold sample
  simp_rw [Pi.sub_apply, mul_sub]
  exact integral_sub (sample_integrable hk hf hs _) (sample_integrable hk hg ht _)

omit [BorelSpace X] [IsFiniteMeasureOnCompacts (volume : Measure X)] in
private theorem sample_bound (hf : Integrable f volume)
    {B C : ℝ} (hB : (∫ y, ‖f y‖) ≤ B) (hC : 0 ≤ C) (hk : ∀ y, ‖k y‖ ≤ C)
    (x : X) : ‖sample k f x‖ ≤ C * B := by
  apply le_trans (norm_integral_le_of_norm_le (hf.norm.const_mul C) ?_)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hB hC
  · exact ae_of_all _ fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hk _) (norm_nonneg _)

private theorem sample_modulus (hk : Continuous k)
    (hf : Continuous f) (hs : HasCompactSupport f)
    {B η : ℝ} (hB : (∫ y, ‖f y‖) ≤ B) (hη : 0 < η)
    (x z : X) (hx : ∀ y, dist (k (y - x)) (k (y - z)) < η) :
    dist (sample k f x) (sample k f z) ≤ η * B := by
  rw [dist_eq_norm, sample, sample, ← integral_sub
    (sample_integrable hk hf hs _) (sample_integrable hk hf hs _)]
  have hi := hf.integrable_of_hasCompactSupport (μ := volume) hs
  apply le_trans (norm_integral_le_of_norm_le (hi.norm.const_mul η) ?_)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hB hη.le
  · exact ae_of_all _ fun y => by
      rw [← sub_mul, norm_mul, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (hx y).le (norm_nonneg _)

/-- A single finite label records the samples with uniform prescribed precision
throughout the bounded region. -/
theorem finite_samples [ProperSpace X] {Ω : Set X} (hb : Bornology.IsBounded Ω)
    (hk : Continuous k) (hks : HasCompactSupport k)
    {J : Type} (u : J → X → ℝ) (hu : ∀ j, Continuous (u j))
    (hs : ∀ j, HasCompactSupport (u j))
    {B : ℝ} (hB : ∀ j, (∫ y, ‖u j y‖) ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (β : Type) (_ : Fintype β) (F : J → β), ∀ i j, F i = F j →
      ∀ x ∈ Ω, ‖sample k (u i - u j) x‖ ≤ ε := by
  classical
  obtain ⟨C, hC⟩ := hks.exists_bound_of_continuous hk
  have hC₀ := (norm_nonneg _).trans (hC 0)
  obtain ⟨η, hη, hsmall⟩ := exists_pos_mul_lt (show 0 < ε / 4 by positivity) B
  obtain ⟨δ, hδ, hδk⟩ := Metric.uniformContinuous_iff.mp
    (hks.uniformContinuous_of_continuous hk) η hη
  have hb' : TotallyBounded Ω := hb.isCompact_closure.totallyBounded.subset subset_closure
  obtain ⟨T, hT, hcov⟩ := Metric.totallyBounded_iff.mp hb' δ hδ
  obtain ⟨S, hS, hnet⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : ℝ) (C * B)).totallyBounded (ε / 4) (by positivity)
  let _ := hT.fintype
  let _ := hS.fintype
  have aprox (j : J) (t : T) : ∃ z : S, dist (sample k (u j) t) z < ε / 4 := by
    have hz : sample k (u j) t ∈ closedBall 0 (C * B) := by
      rw [mem_closedBall, dist_zero_right]
      exact sample_bound ((hu j).integrable_of_hasCompactSupport (hs j)) (hB j) hC₀ hC _
    obtain ⟨z, hzS, hz'⟩ := mem_iUnion₂.mp (hnet hz)
    exact ⟨⟨z, hzS⟩, hz'⟩
  choose F hF using aprox
  refine ⟨T → S, inferInstance, F, ?_⟩
  intro i j hij x hx
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp (hcov hx)
  have approx (n : J) : dist (sample k (u n) x) (F n ⟨t, ht⟩ : ℝ) < ε / 2 := by
    have H := sample_modulus hk (hu n) (hs n) (hB n) hη x t
      (fun y => hδk (by rw [dist_sub_left]; exact hxt))
    have h := hF n ⟨t, ht⟩
    exact (dist_triangle _ (sample k (u n) t) _).trans_lt (by
      change dist (sample k (u n) t) (F n ⟨t, ht⟩ : ℝ) < ε / 4 at h
      linarith)
  rw [sample_sub hk (hu i) (hs i) (hu j) (hs j), ← dist_eq_norm]
  have H := approx i
  rw [hij] at H
  exact (dist_triangle_right _ _ (F j ⟨t, ht⟩ : ℝ)).trans (by linarith [approx j])

end Averages

section Kernel

variable {d : ℕ}

variable {f k : Space d → ℝ}

private theorem weighted_integrable (hk : Integrable k volume)
    (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (uncurry (fun h x => k h * f x * f (x + h))) (volume.prod volume) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hf
  exact (hk.mul_prod (hf.integrable_of_hasCompactSupport hs)).mul_bdd
    (hf.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable
    (ae_of_all _ fun _ => hC _)

private theorem weighted_corr (hk : Integrable k volume)
    (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun h => k h * corr f h) volume ∧
    (∫ h, k h * corr f h) = ∫ x, sample k f x * f x := by
  have hi := weighted_integrable hk hf hs
  have he (h : Space d) :
      k h * corr f h = ∫ x, k h * f x * f (x + h) := by
    rw [corr, ← integral_const_mul]
    exact integral_congr_ae <| ae_of_all _ fun _ => by ring
  simp_rw [he]
  refine ⟨hi.integral_prod_left, (integral_integral_swap hi).trans ?_⟩
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (∫ h, k h * f x * f (x + h)) = sample k f x * f x
  rw [sample, ← integral_add_left_eq_self (fun y => k (y - x) * f y) x, ← integral_mul_const]
  exact integral_congr_ae <| ae_of_all _ fun h => by simp only [add_sub_cancel_left]; ring

/-- Quantitative control by one average of the autocorrelation. -/
theorem sq_le_of_sample (φ : ContDiffBump (0 : Space d))
    (hf : Continuous f) (hs : HasCompactSupport f)
    {a b : ℝ} (hc : ∀ h, ‖h‖ < φ.rOut → ‖corr f h - ∫ x, f x ^ 2‖ ≤ a)
    (hm : ∀ x, f x ≠ 0 → ‖sample (φ.normed volume) f x‖ ≤ b) :
    (∫ x, f x ^ 2) ≤ a + b * (∫ x, ‖f x‖) := by
  let k := φ.normed volume
  let A := ∫ x, f x ^ 2
  let M := ∫ h, k h * corr f h
  have hk : Integrable k volume := φ.integrable_normed
  have hk1 : ∫ h, k h = 1 := φ.integral_normed
  obtain ⟨hi, he⟩ := weighted_corr hk hf hs
  have h₁ : ‖M - A‖ ≤ a := by
    have H : (∫ h, k h * A) = A := by rw [integral_mul_const, hk1, one_mul]
    change ‖(∫ h, k h * corr f h) - A‖ ≤ a
    rw [← H, ← integral_sub hi (hk.mul_const A)]
    apply le_trans (norm_integral_le_of_norm_le (hk.mul_const a) ?_)
    · rw [integral_mul_const, hk1, one_mul]
    · refine ae_of_all _ fun h => ?_
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed h)]
      by_cases hz : k h = 0
      · simp only [show φ.normed volume h = 0 from hz, hz, zero_mul, le_refl]
      have hm' : h ∈ Function.support (φ.normed volume) := hz
      rw [φ.support_normed_eq, mem_ball, dist_zero_right] at hm'
      exact mul_le_mul_of_nonneg_left (hc h hm') (φ.nonneg_normed _)
  have h₂ : ‖M‖ ≤ b * (∫ x, ‖f x‖) := by
    unfold M
    rw [he, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((hf.integrable_of_hasCompactSupport hs).norm.const_mul _) (ae_of_all _ fun x => ?_)
    by_cases hz : f x = 0
    · simp [hz]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hm x hz) (norm_nonneg _)
  rw [Real.norm_eq_abs] at h₁ h₂
  change A ≤ _
  linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2]

end Kernel

end Kirchhoff.Domains.Rellich
