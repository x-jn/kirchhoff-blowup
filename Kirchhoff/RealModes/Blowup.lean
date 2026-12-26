module

public import Kirchhoff.CertifiedConnections
public import Kirchhoff.Analysis.GenerationBlowup
public import Kirchhoff.RealModes.Selection
public import Kirchhoff.RealModes.Dilation

@[expose] public section

/-!
# The cascade on a covered ray of real frequencies

The certified connections are independent of the physical spectrum. First
run the infinite matching construction on a normalized real grid. Then
undo the single change of clock used in selecting the grid. The coordinates
are the weighted position and the physical velocity, so neither the strain
nor the doubled energy acquires a power of the clock factor.
-/

namespace Kirchhoff.RealModes

set_option linter.concreteInstances false in
theorem grid_orbit [G : Grid] : Nonempty (Orbit G.ν) := by
  obtain ⟨_, _, h⟩ := Slow.Chain.Pattern.certified_connections
  obtain ⟨ε, _, _, _, D, _, _, M, N, _, _, _, hf, _⟩ := h.exists
  exact (D.generation_limit M N hf).orbit

/-- One fixed sequence of distinct physical frequencies supports a solution
with the full rate, weak coordinate trace and strict energy deficit. -/
theorem modal_blowup {ι : Type*} (ν : ι → ℝ) {C r₀ : ℝ}
    (hC : 0 < C) (hr : 0 < r₀)
    (cover : ∀ r : ℝ, r₀ ≤ r → ∃ i, |ν i - r| ≤ C) :
    ∃ e : ℕ ↪ ι, Function.Injective (ν ∘ e) ∧ Nonempty (Orbit (ν ∘ e)) := by
  obtain ⟨G, q, e, hq, hν, hinj⟩ := Grid.select ν hC hr cover
  obtain ⟨o⟩ := @grid_orbit G
  refine ⟨e, ?_⟩
  rw [show ν ∘ e = fun n => q * G.ν n from funext hν]
  exact ⟨fun _ _ h => hinj (mul_left_cancel₀ hq.ne' h), ⟨o.dilate hq⟩⟩

end Kirchhoff.RealModes
