module

public import Kirchhoff.Domains.Test.Energy

@[expose] public section

/-!
# Derivatives up to the boundary

On the closure of an arbitrary open set, a derivative within the closure
need not be unique. For a smooth function we take limits from the open set
instead. Locally each derivative from a finite Taylor expansion agrees with
the interior derivative, so these limits are smooth to every finite order.
This yields the square integrability needed for classical comparison waves.
-/

noncomputable section

namespace Kirchhoff.Domains

open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace FromInterior

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : E → F}

/-- Canonical derivative from the open set, used only on its closure. -/
def differential (S : Set E) (f : E → F) (x : E) : E →L[ℝ] F :=
  limUnder (𝓝[S] x) (fderiv ℝ f)

theorem differential_eq (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) :
    EqOn (differential S f) (fderiv ℝ f) S := by
  intro x hx
  have ht : Tendsto (fderiv ℝ f) (𝓝[S] x) (𝓝 (fderiv ℝ f x)) :=
    (hf.fderiv_of_isOpen ho (m := ∞) (by simp)).continuousOn x hx
  have := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hx)
  exact ht.limUnder_eq

theorem differential_smooth (ho : IsOpen S) (hf : ContDiffOn ℝ ∞ f (closure S)) :
    ContDiffOn ℝ ∞ (differential S f) (closure S) := by
  rw [contDiffOn_infty] at hf ⊢
  intro n
  have hn := hf (n + 1)
  rw [Nat.cast_add, Nat.cast_one] at hn
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  obtain ⟨U, hU, _, g, hd, hg⟩ :=
    (contDiffOn_succ_iff_hasFDerivWithinAt (by simp)).mp hn x hx
  rw [insert_eq_of_mem hx] at hU
  obtain ⟨W, hW, hxW, hWU⟩ := mem_nhdsWithin.mp hU
  refine ⟨W, hW, hxW, (hg.mono (inter_comm _ _ ▸ hWU)).congr ?_⟩
  intro y hy
  have := mem_closure_iff_nhdsWithin_neBot.mp hy.1
  have hUy : U ∈ 𝓝[S] y :=
    mem_nhdsWithin.mpr ⟨W, hW, hy.2, fun z hz => hWU ⟨hz.1, subset_closure hz.2⟩⟩
  have hgy : Tendsto g (𝓝[S] y) (𝓝 (g y)) :=
    (hg.continuousOn y (hWU ⟨hy.2, hy.1⟩)).mono_of_mem_nhdsWithin hUy
  have hdgy : Tendsto (fderiv ℝ f) (𝓝[S] y) (𝓝 (g y)) := by
    apply hgy.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hy.2)]
      with z hz hzW
    have huz : U ∈ 𝓝 z := mem_of_superset ((hW.inter ho).mem_nhds ⟨hzW, hz⟩)
      (fun w hw => hWU ⟨hw.1, subset_closure hw.2⟩)
    exact ((hd z (mem_of_mem_nhds huz)).hasFDerivAt huz).fderiv.symm
  exact hdgy.limUnder_eq

end

variable {d : ℕ} {Ω : Set (Space d)} {f : Space d → ℝ}

def component (Ω : Set (Space d)) (i : Fin d) (f : Space d → ℝ) (x : Space d) : ℝ :=
  differential Ω f x (dir i)

theorem component_eq (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (i : Fin d) :
    EqOn (component Ω i f) (partialD i f) Ω := fun x hx => by
  rw [component, differential_eq hΩ hf hx, partialD]

theorem component_smooth (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f (closure Ω)) (i : Fin d) :
    ContDiffOn ℝ ∞ (component Ω i f) (closure Ω) :=
  (differential_smooth hΩ hf).clm_apply contDiffOn_const

/-- Continuous functions on a compact closure are square integrable in the interior. -/
theorem memLp (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : ContinuousOn f (closure Ω)) : MemLp f 2 (μ Ω) := by
  have : IsFiniteMeasure (μ Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable hΩ.measurableSet) C ?_
  filter_upwards [ae_restrict_mem (μ := volume) hΩ.measurableSet] with x hx
  exact hC x (subset_closure hx)

theorem partial_memLp (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : ContDiffOn ℝ ∞ f (closure Ω)) (i : Fin d) : MemLp (partialD i f) 2 (μ Ω) :=
  (memLp hΩ hb (component_smooth hΩ hf i).continuousOn).ae_eq
    ((component_eq hΩ (hf.mono subset_closure) i).aeEq_restrict hΩ.measurableSet)

/-- The representative up to the boundary of the positive Laplacian. -/
def laplacian (Ω : Set (Space d)) (f : Space d → ℝ) (x : Space d) : ℝ :=
  -∑ i, component Ω i (component Ω i f) x

theorem laplacian_smooth (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f (closure Ω)) :
    ContDiffOn ℝ ∞ (laplacian Ω f) (closure Ω) :=
  (ContDiffOn.sum (s := Finset.univ) (f := fun i => component Ω i (component Ω i f))
    (fun i _ => component_smooth hΩ (component_smooth hΩ hf i) i)).neg

theorem laplacian_eq (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f (closure Ω)) :
    EqOn (laplacian Ω f) (negLap f) Ω := by
  intro x hx
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [component_eq hΩ ((component_smooth hΩ hf i).mono subset_closure) i hx]
  have h : component Ω i f =ᶠ[𝓝 x] partialD i f := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact component_eq hΩ (hf.mono subset_closure) i hy
  rw [partialD, h.fderiv_eq, partialD]

theorem negLap_memLp (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hf : ContDiffOn ℝ ∞ f (closure Ω)) : MemLp (negLap f) 2 (μ Ω) :=
  (memLp hΩ hb (laplacian_smooth hΩ hf).continuousOn).ae_eq
    ((laplacian_eq hΩ hf).aeEq_restrict hΩ.measurableSet)

end FromInterior

end Kirchhoff.Domains
