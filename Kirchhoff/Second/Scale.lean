module

public import Kirchhoff.Second.Claims
public import Kirchhoff.Second.ScaleTransfer
public import Kirchhoff.Second.Physical
public import Kirchhoff.Second.Splice

@[expose] public section

/-!
# Permanent separation on a fixed energy surface

Choose a single normalized splice and its past periodic reference. Translating
and dilating the clock moves the transition to the prescribed observation
time, with both physical trajectories on the same energy level.
-/

noncomputable section

namespace Kirchhoff.Second

/-- Two global smooth strings on the modes 5m and 18m. The same constants
control the full past and future for every positive scale and time. -/
theorem separated : Separation := by
  obtain ⟨W, P, C, c, δ, hC, hc, hδ, hW, hP, eW, eP, hpast, hfuture⟩ := certified_splice
  refine ⟨3000 * C, 5 * c / Real.sqrt (1 / 2000), δ, by positivity, by positivity, hδ, ?_⟩
  intro T _ m hm
  have gW := Scale.global_trajectory hm T hW
  have gP := Scale.global_trajectory hm T hP
  exact ⟨Scale.trajectory hm T W, Scale.trajectory hm T P, gW, gP, gW.physical, gP.physical,
    Scale.two_trajectory hm T W, Scale.two_trajectory hm T P,
    Scale.energy_trajectory hm T eW 0, Scale.energy_trajectory hm T eP 0,
    fun _ ht => Scale.past hm hpast ht, fun _ ht => Scale.future hm hfuture ht⟩

end Kirchhoff.Second
