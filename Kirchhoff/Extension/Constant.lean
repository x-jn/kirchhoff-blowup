module

public import Kirchhoff.Extension.Flatten
public import Kirchhoff.PDE.Projection
public import Kirchhoff.PDE.Power
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Conservation for a constant constitutive law

Every normalized sine solves a linear equation if the wave speed stays
constant along a trajectory. The frequency-weighted energies are then
conserved, ruling out the divergent left limit for any positive exponent.
-/

noncomputable section

namespace Kirchhoff

open Set Filter MeasureTheory
open scoped Topology ContDiff

variable {m : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {u₀ u₁ : ℝ → ℝ} {T t c : ℝ}

namespace SmoothLawSolution

/-- Projection of the acceleration by two integrations by parts. -/
theorem coeff_acceleration (h : SmoothLawSolution m u T u₀ u₁) (n : ℕ)
    (ht : t ∈ Ico 0 T) :
    coeff (acceleration u t) n = -(m (strain (u t)) * (freq n ^ 2 * coeff (u t) n)) := by
  have hs : ContDiffOn ℝ ∞ (u t) (Icc 0 Real.pi) :=
    h.smooth.comp (f := fun x => (t, x)) (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨ht, hx⟩)
  obtain ⟨h₀, hπ⟩ := h.boundary t ht
  rw [← coeff_laplacian (hs.of_le (by simp)) h₀ hπ n]
  unfold coeff
  rw [← integral_const_mul, ← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  simp only [eq_neg_of_add_eq_zero_left (h.equation t ht x hx), neg_mul, mul_assoc]

/-- The first-order modal equations for an arbitrary law, before imposing
constancy along the given trajectory. -/
theorem modal (h : SmoothLawSolution m u T u₀ u₁) (n : ℕ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => coeff (u s) n) (coeff (velocity u t) n) (Ici 0) t ∧
    HasDerivWithinAt (fun s => coeff (velocity u s) n)
      (-(m (strain (u t)) * (freq n ^ 2 * coeff (u t) n))) (Ici 0) t := by
  have hv := Strip.smooth_velocity h.smooth
  have ha := Strip.smooth_velocity hv
  rw [← h.coeff_acceleration n ht]
  exact ⟨hasDerivWithinAt_coeff h.smooth.continuousOn hv.continuousOn
      (fun r hr x hx => (h.time r hr x (Ioo_subset_Icc_self hx)).1) n ht,
    hasDerivWithinAt_coeff hv.continuousOn ha.continuousOn
      (fun r hr x hx => (h.time r hr x (Ioo_subset_Icc_self hx)).2) n ht⟩

/-- A constant coefficient conserves the energy of each mode separately. -/
theorem modal_energy_eq (h : SmoothLawSolution m u T u₀ u₁)
    (hc : ∀ s ∈ Ico 0 T, m (strain (u s)) = c) (n : ℕ) (ht : t ∈ Ico 0 T) :
    c * (freq n * coeff (u t) n) ^ 2 + coeff (velocity u t) n ^ 2 =
      c * (freq n * coeff (u 0) n) ^ 2 + coeff (velocity u 0) n ^ 2 := by
  let E : ℝ → ℝ := fun s =>
    c * (freq n * coeff (u s) n) ^ 2 + coeff (velocity u s) n ^ 2
  have hd (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivWithinAt E 0 (Ici 0) s := by
    obtain ⟨hx, hv⟩ := h.modal n hs
    rw [hc s hs] at hv
    refine ((((hx.const_mul (freq n)).pow 2).const_mul c).add (hv.pow 2)).congr_deriv ?_
    push_cast
    ring
  have hcont : ContinuousOn E (Icc 0 t) := fun s hs =>
    (hd s (Icc_subset_Ico_right ht.2 hs)).continuousWithinAt.mono Icc_subset_Ici_self
  refine constant_of_has_deriv_right_zero hcont ?_ t ⟨ht.1, le_rfl⟩
  exact fun s hs => (hd s ⟨hs.1, hs.2.trans ht.2⟩).mono (Ici_subset_Ici.2 hs.1)

/-- A fixed spectral weight changes the constant of motion by exactly
the squared frequency multiplier. -/
theorem mode_weight_eq (h : SmoothLawSolution m u T u₀ u₁)
    (hc : ∀ s ∈ Ico 0 T, m (strain (u s)) = c)
    (σ : ℝ) (n : ℕ) (ht : t ∈ Ico 0 T) :
    c * mode (1 / 2 + σ) (u t) n ^ 2 + mode σ (velocity u t) n ^ 2 =
      c * mode (1 / 2 + σ) (u 0) n ^ 2 + mode σ (velocity u 0) n ^ 2 := by
  have he := congrArg (fun a => (freq n ^ (2 * σ)) ^ 2 * a) (h.modal_energy_eq hc n ht)
  rw [mode_half_add, mode_half_add]
  simp only [mode, mul_pow, mul_add, mul_left_comm c] at he ⊢
  exact he

private theorem slice_memLp {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Strip.rect T)) (ht : t ∈ Ico 0 T) :
    MemLp (w t) 2 (volume.restrict (Ioo 0 Real.pi)) := by
  have hc : ContinuousOn (w t) (Icc 0 Real.pi) :=
    hw.continuousOn.comp (f := fun x => (t, x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht, hx⟩)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  apply MemLp.of_bound ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

/-- Propagation of every initial spectral moment and its exact energy identity.
No summability assumption at a positive time is needed. -/
theorem weighted_energy_eq (h : SmoothLawSolution m u T u₀ u₁) (hc : 0 < c)
    (he : ∀ s ∈ Ico 0 T, m (strain (u s)) = c) {σ : ℝ}
    (hu : InDomain (1 / 2 + σ) (u 0)) (hv : InDomain σ (velocity u 0))
    (ht : t ∈ Ico 0 T) :
    InDomain (1 / 2 + σ) (u t) ∧ InDomain σ (velocity u t) ∧
    c * normSq (1 / 2 + σ) (u t) + normSq σ (velocity u t) =
      c * normSq (1 / 2 + σ) (u 0) + normSq σ (velocity u 0) := by
  have hs : Summable (fun n => c * mode (1 / 2 + σ) (u t) n ^ 2 +
      mode σ (velocity u t) n ^ 2) :=
    ((hu.2.mul_left c).add hv.2).congr fun n => (h.mode_weight_eq he σ n ht).symm
  have ha : Summable (fun n => c * mode (1 / 2 + σ) (u t) n ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg hc.le (sq_nonneg _))
      (fun _ => le_add_of_nonneg_right (sq_nonneg _)) hs
  have hb : Summable (fun n => mode σ (velocity u t) n ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _))) hs
  refine ⟨⟨slice_memLp h.smooth ht, ?_⟩, ⟨slice_memLp (Strip.smooth_velocity h.smooth) ht, hb⟩, ?_⟩
  · exact (ha.mul_left c⁻¹).congr fun n => inv_mul_cancel_left₀ hc.ne' _
  · unfold normSq
    rw [← tsum_mul_left, ← ha.tsum_add hb, ← tsum_mul_left, ← (hu.2.mul_left c).tsum_add hv.2]
    exact tsum_congr fun n => h.mode_weight_eq he σ n ht

/-- A strictly positive constant speed rules out divergence at each fixed
regularity for which the initial energy is finite. -/
theorem not_tendsto_weighted_atTop (h : SmoothLawSolution m u T u₀ u₁)
    (hT : 0 < T) (hc : 0 < c) (he : ∀ s ∈ Ico 0 T, m (strain (u s)) = c)
    {σ : ℝ} (hu : InDomain (1 / 2 + σ) (u 0)) (hv : InDomain σ (velocity u 0)) :
    ¬ Tendsto (fun t => normSq (1 / 2 + σ) (u t) + normSq σ (velocity u t))
      (𝓝[<] T) atTop := by
  intro hlim
  let A := c * normSq (1 / 2 + σ) (u 0) + normSq σ (velocity u 0)
  have hpos : 0 < min c 1 := lt_min hc one_pos
  obtain ⟨s, hs, hbig⟩ := ((eventually_mem_set.mpr (Ico_mem_nhdsLT hT)).and
    (hlim.eventually (eventually_gt_atTop (A / min c 1)))).exists
  have hlo := (div_lt_iff₀' hpos).mp hbig
  have heq := (h.weighted_energy_eq hc he hu hv hs).2.2
  apply (not_le_of_gt hlo)
  rw [mul_add, ← show _ = A from heq]
  refine add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (tsum_nonneg fun n => sq_nonneg _)) ?_
  exact mul_le_of_le_one_left (tsum_nonneg fun n => sq_nonneg _) (min_le_right _ _)

end SmoothLawSolution

/-- The constant positive law is a counterexample to a universal assertion
of blow-up for all smooth strictly positive bounded coefficients. -/
theorem not_lawBlowup_constant (hc : 0 < c) (E : ℝ) :
    ¬ LawBlowup (fun _ => c) E := by
  rintro ⟨T, _, _, u, hT, _, h, hdom, _, _, hdiv⟩
  have h₀ := hdom 0 ⟨le_rfl, hT⟩
  exact h.not_tendsto_weighted_atTop hT hc (fun _ _ => rfl)
    (h₀ (1 / 2 + 1) (by norm_num)).1 (h₀ 1 zero_le_one).2 (hdiv 1 one_pos)

theorem boundedLaw_without_blowup :
    ∃ m, IsBoundedLaw m ∧ ∀ E, ¬ LawBlowup m E :=
  ⟨fun _ => 1, ⟨1, 1, 1, one_pos, one_pos, contDiffOn_const,
    fun _ _ => ⟨le_rfl, le_rfl⟩⟩, not_lawBlowup_constant one_pos⟩

end Kirchhoff
