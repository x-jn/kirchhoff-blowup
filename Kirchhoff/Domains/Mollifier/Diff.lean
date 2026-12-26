module

public import Kirchhoff.Domains.Mollifier.Bound
public import Kirchhoff.Domains.Mollifier.Calculus
public import Kirchhoff.Domains.Mollifier.Parameter

@[expose] public section

/-!
# Differentiation of one-sided averages

Both derivative formulas use the weak derivatives on the same open patch.
Only the support of the kernel at the point of differentiation needs to be
admissible. Nearby parameters enter only in the preliminary differentiation
under the integral over the fixed ambient set.
-/

noncomputable section

namespace Kirchhoff.Domains.Embedding

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)}

private theorem smooth_scale (φ : Kernel d) (x y : Space d) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 1 (Function.uncurry fun t => φ.scaled t x) (s, y) := by
  have hf : ContDiff ℝ 1 φ.f := φ.smooth.of_le (by simp)
  have hfst : ContDiffAt ℝ 1 Prod.fst (s, y) := contDiffAt_fst
  have hsnd : ContDiffAt ℝ 1 Prod.snd (s, y) := contDiffAt_snd
  exact ((hfst.pow d).inv (pow_ne_zero d hs.ne')).mul
    (hf.contDiffAt.comp (s, y) ((hfst.inv hs.ne').smul (hsnd.sub contDiffAt_const)))

private theorem smooth_center (φ : Kernel d) (s : ℝ) (x y : Space d) :
    ContDiffAt ℝ 1 (Function.uncurry (φ.scaled s)) (x, y) := by
  have hf : ContDiff ℝ 1 φ.f := φ.smooth.of_le (by simp)
  unfold Function.uncurry Kernel.scaled
  fun_prop

theorem Kernel.diff (φ : Kernel d) (hb : Bornology.IsBounded Ω)
    {U : TopologicalSpace.Opens (Space d)} {u : H Ω} {v : Fin d → H Ω}
    (hv : ∀ i, Weak.der i (Weak.ofL2 U u) = Weak.ofL2 U (v i))
    {s : ℝ} (hs : 0 < s) {x : Space d} (h : Admissible U φ s x) :
    HasDerivAt (fun t => φ.avg u t x) (∑ i, (φ.weight i).avg (v i) s x) s ∧
    HasFDerivAt (φ.avg u s) (vec (fun i => φ.avg (v i) s x)) x := by
  constructor
  · have hK : Icc (s / 2) (s + 1) ∈ 𝓝 s :=
      Icc_mem_nhds (half_lt_self hs) (lt_add_one _)
    obtain ⟨D, hd, hD⟩ := parameter_integral (F := fun t => φ.scaled t x)
      hK isCompact_Icc hb u (fun _ ht y => smooth_scale φ x y ((half_pos hs).trans_le ht.1))
    refine hd.hasDerivAt.congr_deriv ?_
    have he (y : Space d) :
        fderiv ℝ (fun t => φ.scaled t x y) s 1 =
          -(∑ i, partialD i ((φ.weight i).scaled s x) y) :=
      (φ.scaled_scale hs x y).deriv
    rw [hD]
    simp only [he, neg_mul, Finset.sum_mul, integral_neg]
    rw [integral_finsetSum _ (fun i _ => (φ.weight i).integrable_partial hs x i u),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      (φ.weight i).pair_partial (hv i) hs (fun w hw => h w (φ.weight_support i hw))
  · obtain ⟨D, hd, hD⟩ := parameter_integral (F := φ.scaled s)
      (closedBall_mem_nhds x one_pos) (isCompact_closedBall _ _) hb u
      (fun z _ y => smooth_center φ s z y)
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    have hei (i : Fin d) : D (dir i) = φ.avg (v i) s x := by
      rw [hD, ← φ.pair_partial (hv i) hs h]
      simp only [φ.scaled_center, neg_mul, integral_neg]
    rw [← sum_coord_apply D w]
    simp [vec, hei, mul_comm]

end Kirchhoff.Domains.Embedding
