module

public import Kirchhoff.RealModes.TimeJet
public import Kirchhoff.PDE.Power
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
# Differentiable series in an orthonormal family

No completeness of the chosen family is assumed. The synthesis map is
isometric onto its own range. A summable bound on the derivative permits
differentiation in the norm of the ambient space, also at the initial time.
-/

noncomputable section

namespace Kirchhoff.RealModes.Hilbert

open Set Filter TimeJet
open scoped Topology ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def series (e : ℕ → E) (c : ℕ → ℝ) : E := ∑' n, c n • e n

variable {e : ℕ → E} (he : Orthonormal ℝ e)
  {c : ℕ → ℝ} {T : ℝ} {f g : ℝ → ℕ → ℝ}

include he

/-- The same isometry is used for the wave, its derivative and its weak limit. -/
def synthesis (he : Orthonormal ℝ e) : EnergySeq →ₗᵢ[ℝ] E :=
  he.orthogonalFamily.linearIsometry

theorem synthesis_apply (z : EnergySeq) : synthesis he z = series e z := rfl

theorem series_hasSum (hc : Summable (fun n => c n ^ 2)) :
    HasSum (fun n => c n • e n) (series e c) :=
  he.orthogonalFamily.hasSum_linearIsometry (⟨c, mem_energySeq_iff.mpr hc⟩ : EnergySeq)

theorem series_in_span (hc : Summable (fun n => c n ^ 2)) :
    series e c ∈ (Submodule.span ℝ (range e)).topologicalClosure := by
  refine mem_closure_of_tendsto (series_hasSum he hc) (Eventually.of_forall fun F => ?_)
  exact Submodule.sum_mem _ fun n _ =>
    (Submodule.span ℝ (range e)).smul_mem _ (Submodule.subset_span (mem_range_self n))

theorem series_norm_sq (hc : Summable (fun n => c n ^ 2)) :
    ‖series e c‖ ^ 2 = ∑' n, c n ^ 2 := by
  let z : EnergySeq := ⟨c, mem_energySeq_iff.mpr hc⟩
  change ‖synthesis he z‖ ^ 2 = _
  rw [LinearIsometry.norm_map]
  exact EnergySeq.norm_sq z

theorem series_deriv (hf : RapidOn T f) (hg : RapidOn T g) (hd : Derives T f g)
    (t : ℝ) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun r => series e (f r)) (series e (g t)) (Ici 0) t := by
  obtain ⟨τ, hlt, hτ⟩ := exists_between ht.2
  obtain ⟨M, hm, hb⟩ := hg.majorant (τ := τ) ⟨ht.1.trans hlt.le, hτ⟩
  let F (n : ℕ) (r : ℝ) := f r n • e n
  let G (n : ℕ) (r : ℝ) := g r n • e n
  have hsub : Icc (0 : ℝ) τ ⊆ Ico 0 T := fun _ hy => ⟨hy.1, hy.2.trans_lt hτ⟩
  have hmem : ∀ᶠ y in 𝓝[Ici 0 \ {t}] t, y ∈ Icc (0 : ℝ) τ ∧ y ≠ t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)]
      with y hy hyτ using ⟨⟨hy.1, le_of_lt hyτ⟩, hy.2⟩
  have hF (n : ℕ) (y : ℝ) (hy : y ∈ Ico 0 T) :
      HasDerivWithinAt (F n) (G n y) (Ici 0) y := (hd y hy n).smul_const (e n)
  have hb' (n : ℕ) (y : ℝ) (hy : y ∈ Icc 0 τ) : ‖G n y‖ ≤ M n := by
    simpa only [G, norm_smul, he.1, mul_one] using hb y hy n
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  have hsl : ∀ᶠ y in 𝓝[Ici 0 \ {t}] t, ∀ n, ‖slope (F n) t y‖ ≤ M n := by
    filter_upwards [hmem] with y hy n
    rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr
      (sub_ne_zero.mpr hy.2)), mul_comm]
    exact (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hF n r (hsub hr)).mono Icc_subset_Ici_self) (hb' n)
      ⟨ht.1,hlt.le⟩ hy.1
  refine (tendsto_tsum_of_dominated_convergence (f := fun y n => slope (F n) t y)
    (g := fun n => G n t) hm (fun n => hasDerivWithinAt_iff_tendsto_slope.mp
      (hF n t ht)) hsl).congr' ?_
  filter_upwards [hmem] with y hy
  simp only [slope_def_module]
  exact (((series_hasSum he (hf.square.summable (hsub hy.1))).sub
    (series_hasSum he (hf.square.summable ht))).const_smul (y - t)⁻¹).tsum_eq

theorem series_smooth (hf : ∀ k, Jet T k f) :
    ContDiffOn ℝ ∞ (fun t => series e (f t)) (Ico 0 T) := by
  obtain ⟨F, h₀, hr, hd⟩ := derivative_tower hf
  rw [← h₀, contDiffOn_infty]
  have hder (j : ℕ) (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun r => series e (F j r)) (series e (F (j+1) t)) (Ico 0 T) t :=
    (series_deriv he (hr j) (hr (j+1)) (hd j) t ht).mono Ico_subset_Ici_self
  intro k
  suffices ∀ j, ContDiffOn ℝ k (fun t => series e (F j t)) (Ico 0 T) from this 0
  induction k with
  | zero =>
    intro j
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht => (hder j t ht).continuousWithinAt
  | succ k ih =>
    intro j
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico 0 T)]
    refine ⟨fun t ht => (hder j t ht).differentiableWithinAt, by simp, ?_⟩
    exact (ih (j + 1)).congr fun t ht =>
      (hder j t ht).derivWithin (uniqueDiffOn_Ico 0 T t ht)

end Kirchhoff.RealModes.Hilbert
