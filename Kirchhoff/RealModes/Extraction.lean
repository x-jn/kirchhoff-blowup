module

public import Kirchhoff.RealModes.FromWitness
public import Kirchhoff.RealModes.Moment
public import Kirchhoff.Analysis.Strengthened

@[expose] public section

/-!
# From the same extraction to a real orbit or to the sine equation

The rapid decay estimate and the auxiliary rate use the counting weight.
The grid bounds transfer the rate to the actual frequencies of the evolution.
For the integer grid the original sine reconstruction applies directly.
-/

noncomputable section

namespace Kirchhoff

open Filter Set Terminal RealModes
open scoped Topology

set_option linter.concreteInstances false

/-- The limit retains the terminal estimates before any spatial realization. -/
def CascadeLimit [Grid] (β E : ℝ) : Prop :=
  ∃ (P : Approximation β E) (w : P.Extraction), P.Witness w ∧
    ∀ σ : ℝ, 0 < σ → RateBounds (√(β - w.B) * w.T) σ
      (fun t => Moment freq σ (Rescale.X (β - w.B) w.x t) (Rescale.V (β - w.B) w.v t))

variable {β E : ℝ}

/-- Transport the counting estimate to the real spectral moments. -/
theorem CascadeLimit.orbit [G : Grid] (h : CascadeLimit β E) :
    Nonempty (Orbit G.ν) := by
  obtain ⟨_, w, hw, hrate⟩ := h
  have hd := hw.drive.normalize hw.coeff_pos
  exact of_witness w hw (fun σ hσ =>
    compare_rate (Rescale.terminal_pos hw.coeff_pos hw.pos) hσ hd.rapidX hd.rapidV (hrate σ hσ))

/-- On the sine grid, recover the entire strengthened statement for one wave. -/
theorem CascadeLimit.interval (h : @CascadeLimit Grid.sine β E) :
    StrengthenedBlowup β E := by
  obtain ⟨_, w, hw, hrate⟩ := h
  apply hw.strengthened
  intro σ hσ
  obtain ⟨l, hl, u, hu, hr⟩ := hrate σ hσ
  refine ⟨l, hl, u, hu, ?_⟩
  filter_upwards [hr, Ico_mem_nhdsLT hw.wave_time_pos] with t ht hm
  unfold Terminal.Approximation.Extraction.wave
  rw [Rate.spectral_eq hw.wave_modes hm σ]
  exact ht

end Kirchhoff
