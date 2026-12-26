module

public import Kirchhoff.Second.TruncateDefs

@[expose] public section

/-! # Strong convergence of the finite Fourier projections -/

noncomputable section
namespace Kirchhoff.Second

open Filter
open scoped Topology

theorem trunc_finite (j : ℕ) (z : X) : FiniteData (trunc j z) := by
  refine ⟨j, fun n hn => ?_⟩
  simp [hn.not_gt]

theorem truncSeq_tendsto (x : EnergySeq) :
    Tendsto (fun j => truncSeq j x) atTop (𝓝 x) :=
  (lp.hasSum_single ENNReal.ofNat_ne_top x).tendsto_sum_nat

theorem trunc_tendsto (z : X) :
    Tendsto (fun j => trunc j z) atTop (𝓝 z) :=
  (truncSeq_tendsto z.1).prodMk_nhds (truncSeq_tendsto z.2)

end Kirchhoff.Second
