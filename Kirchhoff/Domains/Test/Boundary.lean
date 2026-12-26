module

public import Kirchhoff.Domains.Test.Closure
public import Kirchhoff.Domains.Test.Convergence
public import Kirchhoff.Domains.Test.Truncation

@[expose] public section

/-!
# Classical zero boundary values imply membership in the form domain

Apply a smooth scalar truncation to the function itself, removing values
near zero. On a bounded open set the truncated functions vanish in a
neighborhood of the boundary. Their values converge in real Lebesgue space
and their gradients converge there too, with a possible indicator of the
complement of the zero set. The graph identity identifies the resulting
gradient independently, so there is no assumption on the size of the zero set.
-/

noncomputable section

namespace Kirchhoff.Domains

open MeasureTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {f : Space d → ℝ}

namespace Truncation

private def truncate (Ω : Set (Space d)) (f : Space d → ℝ) (n : ℕ) :=
  Ω.indicator (cut n ∘ f)

private theorem supported (hc : ContinuousOn f (closure Ω))
    (hz : ∀ x ∈ frontier Ω, f x = 0) (n : ℕ) : tsupport (truncate Ω f n) ⊆ Ω := by
  let A := closure Ω ∩ (fun x => |(n : ℝ) * f x|) ⁻¹' Ici 1
  have hA : IsClosed A :=
    (continuousOn_const.mul hc).abs.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hs : Function.support (truncate Ω f n) ⊆ A := by
    intro x hx
    have hxΩ : x ∈ Ω := support_indicator_subset hx
    refine ⟨subset_closure hxΩ, ?_⟩
    exact le_of_not_gt (fun h => hx ((indicator_of_mem hxΩ _).trans (near_zero n (f x) h.le)))
  refine (closure_minimal hs hA).trans ?_
  rintro x ⟨hx, he⟩
  by_contra h
  have hzero := hz x ⟨hx, fun hm => h (interior_subset hm)⟩
  have hpos : (1 : ℝ) ≤ |(n : ℝ) * f x| := he
  rw [hzero, mul_zero, abs_zero] at hpos
  exact one_pos.not_ge hpos

private theorem same (hΩ : IsOpen Ω) (f : Space d → ℝ) (n : ℕ)
    {x : Space d} (hx : x ∈ Ω) : truncate Ω f n =ᶠ[𝓝 x] cut n ∘ f := by
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact indicator_of_mem hy _

private def approximation (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : ContDiffOn ℝ ∞ f (closure Ω)) (hz : ∀ x ∈ frontier Ω, f x = 0)
    (n : ℕ) : Test Ω where
  f := truncate Ω f n
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact ((smooth n).contDiffAt.comp x
        ((hf.mono subset_closure).contDiffAt (hΩ.mem_nhds hx))).congr_of_eventuallyEq
          (same hΩ f n hx)
    · have h := mt (@supported d Ω f hf.continuousOn hz n x) hx
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)
  compact := hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
    ((supported hf.continuousOn hz n).trans subset_closure)
  inside := supported hf.continuousOn hz n

private theorem derivative (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : ContDiffOn ℝ ∞ f (closure Ω)) (hz : ∀ x ∈ frontier Ω, f x = 0)
    (n : ℕ) (i : Fin d) {x : Space d} (hx : x ∈ Ω) :
    partialD i (approximation hΩ hb hf hz n).f x = slope (n * f x) * partialD i f x := by
  have hdx := ((hf.mono subset_closure).differentiableOn
    (by simp)).differentiableAt (hΩ.mem_nhds hx)
  change fderiv ℝ (truncate Ω f n) x (dir i) = _
  rw [(same hΩ f n hx).fderiv_eq,
    ((hasDeriv n (f x)).comp_hasFDerivAt x hdx.hasFDerivAt).fderiv]
  rfl

private theorem scalar_limit (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : ContDiffOn ℝ ∞ f (closure Ω)) (hz : ∀ x ∈ frontier Ω, f x = 0) :
    Tendsto (fun n => (approximation hΩ hb hf hz n).val) atTop
      (𝓝 ((FromInterior.memLp hΩ hb hf.continuousOn).toLp f)) := by
  have hm := FromInterior.memLp hΩ hb hf.continuousOn
  refine Test.tendsto_repr (F := fun n x => cut n (f x))
    (fun n => (approximation hΩ hb hf hz n).val_ae.trans ?_) hm (hm.const_mul 2) ?_ ?_
  · filter_upwards [ae_restrict_mem (μ := volume) hΩ.measurableSet] with x hx
    exact (same hΩ f n hx).eq_of_nhds
  · intro n
    filter_upwards with x
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), two_mul]
    exact add_le_add (bound n _) le_rfl
  · filter_upwards with x
    by_cases hx : f x = 0
    · exact .of_forall fun n => by simp [hx, cut]
    · exact (eventually_id hx).mono fun n hn => hn.1

private theorem derivative_limit (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : ContDiffOn ℝ ∞ f (closure Ω)) (hz : ∀ x ∈ frontier Ω, f x = 0) (i : Fin d) :
    ∃ g : H Ω, Tendsto (fun n => (approximation hΩ hb hf hz n).grad i) atTop (𝓝 g) := by
  let A := (closure Ω ∩ f ⁻¹' {0})ᶜ
  have hA : MeasurableSet A :=
    (hf.continuousOn.preimage_isClosed_of_isClosed isClosed_closure
      isClosed_singleton).measurableSet.compl
  have hd := FromInterior.partial_memLp hΩ hb hf i
  have hg := hd.indicator hA.nullMeasurableSet
  obtain ⟨C, hC, hs⟩ := slope_bound
  refine ⟨hg.toLp _, Test.tendsto_repr
    (F := fun n x => slope (n * f x) * partialD i f x)
    (fun n => ((approximation hΩ hb hf hz n).grad_ae i).trans ?_)
    hg (hd.const_mul (C + 1)) ?_ ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) hΩ.measurableSet] with x hx
    exact derivative hΩ hb hf hz n i hx
  · intro n
    filter_upwards with x
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg hC zero_le_one), add_mul, one_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right (hs _) (abs_nonneg _)) ?_
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, abs_zero]
      exact abs_nonneg _
  · filter_upwards [ae_restrict_mem (μ := volume) hΩ.measurableSet] with x hx
    by_cases he : f x = 0
    · have hnot : x ∉ A := fun h => h ⟨subset_closure hx, he⟩
      exact .of_forall fun n => by
        rw [indicator_of_notMem hnot, he, mul_zero, slope_zero, zero_mul]
    · have hmem : x ∈ A := fun h => he h.2
      filter_upwards [eventually_id he] with n hn
      rw [indicator_of_mem hmem, hn.2, one_mul]

end Truncation

open Truncation in
/-- A smooth function on the closed bounded domain, zero on the boundary,
belongs to the actual Dirichlet form domain. -/
theorem exists_dirichlet (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : ContDiffOn ℝ ∞ f (closure Ω)) (hz : ∀ x ∈ frontier Ω, f x = 0) :
    ∃ u : V Ω, (V.val u : Space d → ℝ) =ᵐ[μ Ω] f := by
  obtain ⟨u, hu⟩ := Test.mem_graph_of_limits (approximation hΩ hb hf hz) _
    (scalar_limit hΩ hb hf hz) (derivative_limit hΩ hb hf hz)
  exact ⟨u, hu ▸ (FromInterior.memLp hΩ hb hf.continuousOn).coeFn_toLp⟩

/-- The Dirichlet operator domain contains every smooth function on the
closure with zero boundary values, with the ordinary negative Laplacian
as its image. -/
theorem exists_dirichlet_operator (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : ContDiffOn ℝ ∞ f (closure Ω)) (hz : ∀ x ∈ frontier Ω, f x = 0) :
    ∃ (u : V Ω) (w : H Ω), (V.val u : Space d → ℝ) =ᵐ[μ Ω] f ∧
      (w : Space d → ℝ) =ᵐ[μ Ω] negLap f ∧ ∀ v : V Ω, V.energy u v = ⟪w, V.val v⟫ := by
  obtain ⟨u, hu⟩ := exists_dirichlet hΩ hb hf hz
  have hd := FromInterior.negLap_memLp hΩ hb hf
  exact ⟨u, hd.toLp _, hu, hd.coeFn_toLp,
    V.energy_of_negLap hΩ u (hf.mono subset_closure) hu hd.coeFn_toLp⟩

end Kirchhoff.Domains
