module

public import Kirchhoff.RealModes.Hilbert.Uniqueness.Comparison

@[expose] public section

/-!
# Strong uniqueness and maximal smooth lifetime

All comparison estimates take place strictly inside both lifespans.
A solution on a longer interval would extend all four strong paths
continuously across the proposed endpoint, so the original data cannot
have any such solution when the indicated higher energy diverges.
-/

noncomputable section

namespace Kirchhoff.RealModes.Hilbert.Solution

open Filter Set Stability
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : E →ₗ.[ℝ] E} {S T : ℝ} {u v a b w z p q : ℝ → E}

/-- Grönwall applies on every compact interval contained in the common lifetime. -/
private theorem zero_energy (h : Solution A T u v a b) (h' : Solution A S w z p q)
    (hA : IsSelfAdjoint A) (hpos : Positive A) (hu : u 0 = w 0) (hv : v 0 = z 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) (ht' : t ∈ Ico 0 S) :
    energy u v a w z p t = 0 := by
  have hT : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have hS : Icc 0 t ⊆ Ico 0 S := Icc_subset_Ico_right ht'.2
  have hder (r : ℝ) (hr : r ∈ Icc 0 t) :=
    deriv_energy h h' hA (hT hr) (hS hr)
  have hc : ContinuousOn (energy u v a w z p) (Icc 0 t) :=
    fun r hr => (hder r hr).continuousWithinAt.mono Icc_subset_Ici_self
  have hr : ContinuousOn (rate v a p) (Icc 0 t) := by
    have ha := h.smoothA.continuousOn.mono hT
    have hp := h'.smoothA.continuousOn.mono hS
    have hv' := h.smoothV.continuousOn.mono hT
    exact (continuousOn_const.add (((ha.add hp).norm.pow 2).add (hp.norm.pow 2))).add
      (continuousOn_const.mul (ha.inner hv')).abs
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hr
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (K := K) (f' := change u v a w z p) hc ?_ ?_ ?_ t (right_mem_Icc.mpr ht.1)
  · exact fun r hrt => (hder r (Ico_subset_Icc_self hrt)).mono (Ici_subset_Ici.mpr hrt.1)
  · simp [energy, hu, hv]
  · intro r hrt
    have hrt' := Ico_subset_Icc_self hrt
    refine (change_bound h h' hpos (hT hrt') (hS hrt')).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (le_abs_self _).trans (hK r hrt')

/-- Two solutions with the same data agree in the ambient Hilbert space
and in the graph of the operator. No restriction on their modal supports
is needed. -/
theorem unique (h : Solution A T u v a b) (h' : Solution A S w z p q)
    (hA : IsSelfAdjoint A) (hpos : Positive A) (hu : u 0 = w 0) (hv : v 0 = z 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) (ht' : t ∈ Ico 0 S) :
    u t = w t ∧ v t = z t ∧ a t = p t ∧ b t = q t := by
  have h₀ := (lower h h' hpos ht ht').trans_eq (zero_energy h h' hA hpos hu hv ht ht')
  have h₁ : 0 ≤ ⟪a t - p t, u t - w t⟫ :=
    hpos _ _ (A.graph.sub_mem (h.Au t ht) (h'.Au t ht'))
  have h₂ : ‖u t - w t‖ ^ 2 + ‖v t - z t‖ ^ 2 ≤ 0 := (le_add_of_nonneg_right h₁).trans h₀
  have h₃ : u t = w t := sub_eq_zero.mp (norm_le_zero_iff.mp
    (by nlinarith [sq_nonneg ‖v t - z t‖]))
  have h₄ : v t = z t := sub_eq_zero.mp (norm_le_zero_iff.mp
    (by nlinarith [sq_nonneg ‖u t - w t‖]))
  exact ⟨h₃, h₄, A.mem_graph_snd_inj (h.Au t ht) (h'.Au t ht') h₃,
    A.mem_graph_snd_inj (h.Av t ht) (h'.Av t ht') h₄⟩

/-- Any longer smooth solution forces a strong, two-component graph limit. -/
theorem graph_limit_of_longer (h : Solution A T u v a b)
    (hA : IsSelfAdjoint A) (hpos : Positive A) (hT : 0 < T)
    (hS : S ∈ lifespans A (u 0) (v 0)) (hlt : T < S) :
    ∃ U V P Q : E, (U, P) ∈ A.graph ∧ (V, Q) ∈ A.graph ∧
      Tendsto u (𝓝[<] T) (𝓝 U) ∧ Tendsto v (𝓝[<] T) (𝓝 V) ∧
      Tendsto a (𝓝[<] T) (𝓝 P) ∧ Tendsto b (𝓝[<] T) (𝓝 Q) := by
  obtain ⟨_, w, z, p, q, h', hu, hv⟩ := hS
  have hmem : T ∈ Ico 0 S := ⟨hT.le, hlt⟩
  have he : ∀ᶠ t in 𝓝[<] T, u t = w t ∧ v t = z t ∧ a t = p t ∧ b t = q t := by
    filter_upwards [Ico_mem_nhdsLT hT] with t ht
    exact h.unique h' hA hpos hu.symm hv.symm ht (Ico_subset_Ico_right hlt.le ht)
  have hlim {f : ℝ → E} (hc : ContinuousOn f (Ico 0 S)) :
      Tendsto f (𝓝[<] T) (𝓝 (f T)) :=
    ((hc T hmem).continuousAt (Ico_mem_nhds hT hlt)).tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨w T, z T, p T, q T, h'.Au T hmem, h'.Av T hmem,
    (hlim h'.smoothU.continuousOn).congr' (he.mono fun _ ht => ht.1.symm),
    (hlim h'.smoothV.continuousOn).congr' (he.mono fun _ ht => ht.2.1.symm),
    (hlim h'.smoothA.continuousOn).congr' (he.mono fun _ ht => ht.2.2.1.symm),
    (hlim h'.smoothB.continuousOn).congr' (he.mono fun _ ht => ht.2.2.2.symm)⟩

/-- A strong graph limit gives a strong form limit. This implication also holds
when the positive eigenvectors span only a proper closed subspace. -/
theorem maximal_of_no_energy_limit (h : Solution A T u v a b)
    (hA : IsSelfAdjoint A) (hpos : Positive A) (hT : 0 < T)
    {y : ℝ → E} (hy : ∀ t ∈ Ico 0 T, HasPower A (1/2) (u t) (y t))
    (hno : ¬∃ Y V : E, Tendsto (fun t => (y t, v t)) (𝓝[<] T) (𝓝 (Y, V))) :
    IsGreatest (lifespans A (u 0) (v 0)) T := by
  refine ⟨h.isLifespan hT, ?_⟩
  intro S hS
  by_contra! hlt
  obtain ⟨U, V, P, _, _, _, hu, hv, ha, _⟩ :=
    h.graph_limit_of_longer hA hpos hT hS hlt
  have hcy : Cauchy (map y (𝓝[<] T)) := by
    apply (IsUniformAddGroup.cauchy_map_iff_tendsto _ _).mpr
    refine ⟨inferInstance, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    let l := (𝓝[<] T) ×ˢ (𝓝[<] T)
    have hsq : Tendsto (fun r : ℝ × ℝ => ‖y r.1 - y r.2‖ ^ 2) l (𝓝 0) := by
      have hc : Tendsto (fun r : ℝ × ℝ => ⟪a r.1 - a r.2, u r.1 - u r.2⟫)
          l (𝓝 ⟪P - P, U - U⟫) :=
        ((ha.comp tendsto_fst).sub (ha.comp tendsto_snd)).inner
          ((hu.comp tendsto_fst).sub (hu.comp tendsto_snd))
      rw [sub_self, inner_zero_left] at hc
      apply hc.congr'
      have he : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
      filter_upwards [he.prod_mk he] with r hr
      have hp : HasPower A (1/2) (u r.1 - u r.2) (y r.1 - y r.2) :=
        (powerGraph A (1/2)).sub_mem (hy r.1 hr.1) (hy r.2 hr.2)
      exact (hp.half hA (A.graph.sub_mem (h.Au _ hr.1) (h.Au _ hr.2))).symm
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  obtain ⟨Y, hY⟩ := cauchy_map_iff_exists_tendsto.mp hcy
  exact hno ⟨Y, V, hY.prodMk_nhds hv⟩

/-- Full left divergence at the order σ = 1/2 suffices for maximality. -/
theorem maximal (h : Solution A T u v a b) (hA : IsSelfAdjoint A)
    (hpos : Positive A) (hT : 0 < T)
    (hdiv : Tendsto (fun t => ‖a t‖ ^ 2 + ⟪b t, v t⟫) (𝓝[<] T) atTop) :
    IsGreatest (lifespans A (u 0) (v 0)) T := by
  refine ⟨h.isLifespan hT, ?_⟩
  intro S hS
  by_contra! hlt
  obtain ⟨_, V, P, Q, _, _, _, hv, ha, hb⟩ :=
    h.graph_limit_of_longer hA hpos hT hS hlt
  have hl : Tendsto (fun t => ‖a t‖ ^ 2 + ⟪b t, v t⟫) (𝓝[<] T) (𝓝 (‖P‖ ^ 2 + ⟪Q, V⟫)) :=
    (ha.norm.pow 2).add (hb.inner hv)
  exact not_tendsto_atTop_of_tendsto_nhds hl hdiv

end Kirchhoff.RealModes.Hilbert.Solution
