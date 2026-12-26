module

public import Kirchhoff.Blowup
public import Kirchhoff.Second.AtTrace
public import Kirchhoff.Second.Continuity
public import Kirchhoff.Second.Graph
public import Kirchhoff.Second.Holder
public import Kirchhoff.Second.Profile
public import Kirchhoff.Second.Scale
public import Kirchhoff.Second.WeakFormHilbert
public import Kirchhoff.Second.Weighted

@[expose] public section

/-! # Approximation, weak continuation and two-mode separation -/

namespace Kirchhoff
open Second Set

/-- Theorems A and B. The reference solution, the initial data and the
smooth terminal profile all come from a single use of the strengthened
blow-up theorem. -/
theorem approximation_and_obstruction : ApproximationAndObstruction := by
  obtain ⟨T, u₀, u₁, u, hs, hT, hd, hdom, he, hno, hr, ht, _⟩ := strengthened_blowup
  obtain ⟨B, f, g, p, hB, hf, hg, hf₀, hfπ, hg₀, hgπ, hfg, hp, hc, hn, hgap, hw⟩ :=
    profile_of_trace hs hT ht
  let Y := energyPath u T hs.energy_domains
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have reg : ∀ τ ∈ Ico 0 T, Regular τ Y := fun _ hτ => regular_of_smooth hs hτ
  have hz := weights_energyPath hs.energy_domains h0 (fun k => hdom 0 h0 k)
  refine ⟨T, u₀, u₁, u, Y, B, f, g, p, hT, hs, hd, hdom, he, hno,
    fun _ hσ => hr.tendsto hσ, ?_, ?_, hB, hf, hg, hf₀, hfπ, hg₀, hgπ, hfg, hp,
    hw, hn, hgap, finite_approximation hT reg hB hc hn hgap hz,
    obstruction hT reg ((noStrongTrace_iff_lp hT hs.energy_domains).mp hno)⟩
  · intro n
    obtain ⟨ha, hb⟩ := hs.initial_modal n
    exact ⟨(energyPath_fst hs.energy_domains h0 n).trans (congrArg (freq n * ·) ha),
      (energyPath_snd hs.energy_domains h0 n).trans hb⟩
  · intro t h
    exact ⟨energy_of_smooth hs h, fun n =>
      ⟨energyPath_fst hs.energy_domains h n, energyPath_snd hs.energy_domains h n⟩⟩

/-- Theorem C and its two consequences at every fixed positive time. -/
theorem two_mode_separation : Separation ∧ Nonuniform ∧ NoHolder :=
  ⟨separated, separated.nonuniform, separated.noHolder⟩

end Kirchhoff
