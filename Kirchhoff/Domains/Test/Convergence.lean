module

public import Kirchhoff.Domains.Test.Energy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Passing to the closed gradient graph

We use dominated convergence in scalar Lebesgue space and then apply the
finite product topology to the value and all coordinate derivatives.
-/

noncomputable section

namespace Kirchhoff.Domains.Test

open MeasureTheory Filter
open scoped Topology

variable {d : ℕ} {Ω : Set (Space d)}

/-- A convenient norm convergence criterion for a sequence of representatives
that eventually has the desired value at almost every point. -/
theorem tendsto_repr {u : ℕ → H Ω} {F : ℕ → Space d → ℝ} {g b : Space d → ℝ}
    (hF : ∀ n, (u n : Space d → ℝ) =ᵐ[μ Ω] F n)
    (hg : MemLp g 2 (μ Ω)) (hb : MemLp b 2 (μ Ω))
    (hdom : ∀ n, ∀ᵐ x ∂μ Ω, |F n x - g x| ≤ |b x|)
    (hlim : ∀ᵐ x ∂μ Ω, ∀ᶠ n in atTop, F n x = g x) :
    Tendsto u atTop (𝓝 (hg.toLp g)) := by
  let z (n : ℕ) : H Ω := u n - hg.toLp g
  have hz (n : ℕ) : (z n : Space d → ℝ) =ᵐ[μ Ω] (fun x => F n x - g x) :=
    (Lp.coeFn_sub _ _).trans ((hF n).sub hg.coeFn_toLp)
  have ht : Tendsto (fun n => ∫ x, (z n x) ^ 2 ∂μ Ω) atTop (𝓝 (∫ _ : Space d, (0 : ℝ) ∂μ Ω)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => b x ^ 2)
      (fun n => (Lp.memLp (z n)).integrable_sq.aestronglyMeasurable)
      hb.integrable_sq ?_ ?_
    · intro n
      filter_upwards [hz n, hdom n] with x hx h
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hx]
      exact sq_le_sq.mpr h
    · filter_upwards [ae_all_iff.mpr hz, hlim] with x hx h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h] with n hn
      rw [hx, hn, sub_self, zero_pow (by decide : 2 ≠ 0)]
  have hnorm (n : ℕ) : (∫ x, (z n x) ^ 2 ∂μ Ω) = ‖z n‖ ^ 2 :=
    (norm_sq_integral (w := z n) EventuallyEq.rfl).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [hnorm, integral_zero, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)]
    using ht.sqrt

/-- Coordinatewise convergence in real Lebesgue space of smooth Dirichlet
tests and their gradients constructs an element of the graph closure. -/
theorem mem_graph_of_limits (φ : ℕ → Test Ω) (f : H Ω)
    (h : Tendsto (fun n => (φ n).val) atTop (𝓝 f))
    (hd : ∀ i : Fin d, ∃ g : H Ω,
      Tendsto (fun n => (φ n).grad i) atTop (𝓝 g)) :
    ∃ u : V Ω, V.val u = f := by
  choose g hg using hd
  let G : Grad Ω := WithLp.toLp 2 g
  have hg' : Tendsto (fun n => (φ n).grad) atTop (𝓝 G) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d => H Ω)).tendsto g).comp
      (tendsto_pi_nhds.mpr hg)
  let z : Pair Ω := WithLp.toLp 2 (f, G)
  have hz : Tendsto (fun n => (φ n).pair) atTop (𝓝 z) :=
    ((WithLp.prod_continuous_toLp 2 (H Ω) (Grad Ω)).tendsto _).comp (h.prodMk_nhds hg')
  have hcl : z ∈ (testGraph Ω).topologicalClosure :=
    (testGraph Ω).isClosed_topologicalClosure.mem_of_tendsto hz
      (.of_forall fun n => (φ n).toV.property)
  exact ⟨⟨z,hcl⟩, rfl⟩

end Kirchhoff.Domains.Test
