module

public import Kirchhoff.Domains.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Differentiating a curve of Lebesgue classes

On each compact subcylinder, the mean value theorem gives a uniform error
bound for scalar difference quotients. An almost everywhere bound for each
fixed pair of times suffices to pass to the norm of the quotient in L².
-/

noncomputable section

namespace Kirchhoff.Domains.Spacetime

open Set Filter MeasureTheory
open scoped Topology

variable {d : ℕ} {Ω : Set (Space d)} {T : ℝ}

theorem uniform_to_H (hb : Bornology.IsBounded Ω)
    {ι : Type*} {l : Filter ι} {U : ι → H Ω} {Z : H Ω}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ᵐ x ∂μ Ω, ‖(U i - Z : H Ω) x‖ ≤ ε) :
    Tendsto U l (𝓝 Z) := by
  have : IsFiniteMeasure (μ Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let C := (measureUnivNNReal (μ Ω) : ℝ) ^ (ENNReal.toReal 2)⁻¹
  have hc : 0 ≤ C := by unfold C; positivity
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε / (C + 1) := by positivity
  filter_upwards [h _ hp] with i hi
  rw [dist_eq_norm]
  refine (Lp.norm_le_of_ae_bound hp.le hi).trans_lt ?_
  change C * (ε / (C + 1)) < ε
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < C + 1)]
  linarith

theorem neigh {t b : ℝ} (ht : t < b) : Ico 0 b ∈ 𝓝[Ici 0] t :=
  inter_mem_nhdsWithin _ (Iio_mem_nhds ht)

theorem uniform_time (hb : Bornology.IsBounded Ω) {F : ℝ → Space d → ℝ}
    (hc : ContinuousOn (Function.uncurry F) (Ico 0 T ×ˢ closure Ω))
    {t : ℝ} (ht : t ∈ Ico 0 T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[Ici 0] t, s ∈ Ico 0 T ∧
      ∀ r ∈ uIcc t s, ∀ x ∈ Ω, ‖F r x - F t x‖ ≤ ε := by
  obtain ⟨b, htb, hbT⟩ := exists_between ht.2
  have hsub : Icc 0 b ⊆ Ico 0 T := fun _ hx => ⟨hx.1, hx.2.trans_lt hbT⟩
  have hu := (isCompact_Icc.prod hb.isCompact_closure).uniformContinuousOn_of_continuous
    (hc.mono (Set.prod_mono hsub Subset.rfl))
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [neigh htb, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)]
    with s hs hs'
  have hst : s ∈ Icc 0 b := Ico_subset_Icc_self hs
  have htt : t ∈ Icc 0 b := ⟨ht.1, htb.le⟩
  refine ⟨hsub hst, fun r hr x hx => ?_⟩
  have hr' : r ∈ Icc 0 b := (ordConnected_Icc.uIcc_subset htt hst) hr
  rw [← dist_eq_norm]
  apply le_of_lt
  refine hd (r,x) ⟨hr', subset_closure hx⟩ (t,x) ⟨htt, subset_closure hx⟩ ?_
  rw [dist_prod_same_right]
  rw [dist_comm]
  exact (Real.dist_left_le_of_mem_uIcc hr).trans_lt (by rwa [dist_comm])

theorem continuous_H (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {F : ℝ → Space d → ℝ} {U : ℝ → H Ω}
    (hc : ContinuousOn (Function.uncurry F) (Ico 0 T ×ˢ closure Ω))
    (hu : ∀ t ∈ Ico 0 T, (U t : Space d → ℝ) =ᵐ[μ Ω] F t) :
    ContinuousOn U (Ico 0 T) := by
  intro t ht
  refine ContinuousWithinAt.mono (t := Ici 0) ?_ Ico_subset_Ici_self
  refine uniform_to_H hb fun ε hε => ?_
  filter_upwards [uniform_time hb hc ht hε] with s hs
  filter_upwards [ae_restrict_mem hΩ.measurableSet, Lp.coeFn_sub (U s) (U t), hu s hs.1,
    hu t ht] with x hx hsub hs' ht'
  rw [hsub, Pi.sub_apply, hs', ht']
  exact hs.2 s right_mem_uIcc x hx

private theorem mean_value {f g : ℝ → ℝ} {a b : ℝ} (ha : a ∈ Ico 0 T)
    (hb : b ∈ Ico 0 T) (hab : a < b)
    (hd : ∀ r ∈ Ico 0 T, HasDerivWithinAt f (g r) (Ici 0) r) :
    ∃ r ∈ Icc a b, g r = slope f a b := by
  have sub : Icc a b ⊆ Ico 0 T := fun _ hr =>
    ⟨ha.1.trans hr.1, hr.2.trans_lt hb.2⟩
  have hfc : ContinuousOn f (Icc a b) := fun r hr =>
    (hd r (sub hr)).continuousWithinAt.mono (fun _ hx => ha.1.trans hx.1)
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope f g hab hfc
    (fun r hr => (hd r (sub (Ioo_subset_Icc_self hr))).hasDerivAt
      (Ici_mem_nhds (ha.1.trans_lt hr.1)))
  refine ⟨r, Ioo_subset_Icc_self hr, he.trans ?_⟩
  rw [slope_def_module, smul_eq_mul, div_eq_inv_mul]

theorem deriv_H (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {F D : ℝ → Space d → ℝ} {U A : ℝ → H Ω}
    (hc : ContinuousOn (Function.uncurry D) (Ico 0 T ×ˢ closure Ω))
    (hu : ∀ t ∈ Ico 0 T, (U t : Space d → ℝ) =ᵐ[μ Ω] F t)
    (ha : ∀ t ∈ Ico 0 T, (A t : Space d → ℝ) =ᵐ[μ Ω] D t)
    (hd : ∀ t ∈ Ico 0 T, ∀ x ∈ Ω, HasDerivWithinAt (fun r => F r x) (D t x) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt U (A t) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine uniform_to_H hb fun ε hε => ?_
  have hsub : 𝓝[Ici 0 \ {t}] t ≤ 𝓝[Ici 0] t := nhdsWithin_mono _ sdiff_subset
  filter_upwards [(uniform_time hb hc ht hε).filter_mono hsub, self_mem_nhdsWithin] with s hs hs'
  rw [slope_def_module]
  filter_upwards [ae_restrict_mem hΩ.measurableSet, Lp.coeFn_sub ((s - t)⁻¹ • (U s - U t)) (A t),
    Lp.coeFn_smul (s - t)⁻¹ (U s - U t), Lp.coeFn_sub (U s) (U t),
    hu s hs.1, hu t ht, ha t ht] with x hx hsub hsmul hdiff hsx htx hax
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hdiff, Pi.sub_apply, hsx, htx, hax]
  change ‖slope (fun r => F r x) t s - D t x‖ ≤ ε
  have hd' : ∀ r ∈ Ico 0 T, HasDerivWithinAt (fun t => F t x) (D r x) (Ici 0) r :=
    fun r hr => hd r hr x hx
  rcases lt_or_gt_of_ne (show s ≠ t from hs'.2) with h | h
  · obtain ⟨r, hr, he⟩ := mean_value (g := fun r => D r x) hs.1 ht h hd'
    rw [slope_comm, ← he]
    exact hs.2 r (by rwa [uIcc_of_ge h.le]) x hx
  · obtain ⟨r, hr, he⟩ := mean_value (g := fun r => D r x) ht hs.1 h hd'
    rw [← he]
    exact hs.2 r (by rwa [uIcc_of_le h.le]) x hx

end Kirchhoff.Domains.Spacetime
