module

public import Kirchhoff.Second.PhysicalWeak
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

@[expose] public section

/-! # Uniform approximation from the relative energy bound

The initial energy bound used in stability can be chosen once for the
tail of a convergent sequence. Neither the dimension of the finite support
nor any higher moment of that support enters the bound.
-/

noncomputable section
namespace Kirchhoff.Second.Approx

open Set Filter
open scoped Topology

theorem initial_rel {Z : ℕ → X} {y : X} (h : Tendsto Z atTop (𝓝 y)) :
    Tendsto (fun j => rel (Z j) y) atTop (𝓝 0) := by
  have hc : Continuous (fun z => rel z y) := by unfold rel; fun_prop
  simpa [rel, Function.comp_def] using (hc.tendsto y).comp h

theorem initial_energy {Z : ℕ → X} {y : X} (h : Tendsto Z atTop (𝓝 y)) :
    Tendsto (fun j => energy (Z j)) atTop (𝓝 (energy y)) := by
  have hc : Continuous energy := by unfold energy; fun_prop
  exact (hc.tendsto y).comp h

/-- The product metric on the pair of sequences is bounded by the
energy distance defined by the sum of the two squared norms. -/
theorem dist_le_gap (z y : X) : dist y z ≤ gap z y := by
  rw [dist_comm, dist_eq_norm, Prod.norm_def, gap, sq]
  exact max_le (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))

variable {τ : ℝ} {Y : ℝ → X} {Z : ℕ → ℝ → X}

/-- The relative energy at time zero controls convergence in the
energy distance, uniformly over the compact interval. -/
theorem gap_of_stability
    (hs : ∀ K : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ V : ℝ → X, Weak τ V →
      energy (V 0) ≤ K → (∀ t ∈ Icc 0 τ, energy (V t) ≤ energy (V 0)) →
      ∀ t ∈ Icc 0 τ, sq (V t - Y t) ≤ C * rel (V 0) (Y 0))
    (hZ : ∀ j, Global (Z j)) (h0 : Tendsto (fun j => Z j 0) atTop (𝓝 (Y 0))) :
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ t ∈ Icc 0 τ, gap (Z j t) (Y t) < ε := by
  obtain ⟨C, _, hC⟩ := hs (energy (Y 0) + 1)
  have hK : ∀ᶠ j in atTop, energy (Z j 0) < energy (Y 0) + 1 :=
    (initial_energy h0).eventually (gt_mem_nhds (lt_add_one _))
  have hrel : Tendsto (fun j => C * rel (Z j 0) (Y 0)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (initial_rel h0).const_mul C
  intro ε hε
  filter_upwards [hK, hrel.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with j hj hr
  intro t ht
  exact (Real.sqrt_lt' hε).mpr
    ((hC (Z j) ((hZ j).weak τ) hj.le (fun s _ => ((hZ j).conserved s).le) t ht).trans_lt hr)

theorem uniform_of_gap
    (h : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ t ∈ Icc 0 τ, gap (Z j t) (Y t) < ε) :
    TendstoUniformlyOn Z Y atTop (Icc 0 τ) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [h ε hε] with j hj
  exact fun t ht => (dist_le_gap _ _).trans_lt (hj t ht)

/-- Each preterminal observation time, including zero, lies in a
strictly positive compact subinterval where the uniform estimate holds. -/
theorem interior_of_uniform {T : ℝ} (hT : 0 < T)
    (h : ∀ σ ∈ Ioo 0 T, TendstoUniformlyOn Z Y atTop (Icc 0 σ)) :
    ∀ t ∈ Ico 0 T, Tendsto (fun j => Z j t) atTop (𝓝 (Y t)) := by
  intro t ht
  obtain ⟨σ, hσ, hσ'⟩ := exists_between (max_lt hT ht.2)
  exact (h σ ⟨(le_max_left _ _).trans_lt hσ, hσ'⟩).tendsto_at
    ⟨ht.1, (le_max_right _ _).trans hσ.le⟩

end Kirchhoff.Second.Approx
