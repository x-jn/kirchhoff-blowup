module

public import Kirchhoff.Second.Basic
public import Kirchhoff.PDE.Consequences
public import Kirchhoff.PDE.Equivalence

@[expose] public section

/-!
# A smooth string as a reference path

The coordinates are the frequency-weighted displacement and the velocity.
Restricting the projected equations to a closed subinterval retains the
one-sided derivatives at both ends, including the initial time.
-/

noncomputable section
namespace Kirchhoff.Second
open Set

variable {T : ℝ} {u₀ u₁ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

/-- The coordinates in the energy space solve the projected equations on the
whole interval of smooth existence, independently of their extension past it. -/
theorem modal_of_smooth (h : SmoothSolution u T u₀ u₁) :
    ModalSolution 1 T (fun t n => (energyPath u T h.energy_domains t).1 n)
      (fun t n => (energyPath u T h.energy_domains t).2 n) :=
  h.toModalSolution.congrOn
    (fun _ ht => (funext (energyPath_fst h.energy_domains ht)).symm)
    (fun _ ht => (funext (energyPath_snd h.energy_domains ht)).symm)

/-- The strain is the squared norm of the displacement coordinate. -/
theorem strain_of_smooth (h : SmoothSolution u T u₀ u₁) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ‖(energyPath u T h.energy_domains t).1‖ ^ 2 = strain (u t) := by
  rw [EnergySeq.norm_sq, h.strain_eq_projectX ht]
  exact tsum_congr fun n => congrArg (· ^ 2) (energyPath_fst h.energy_domains ht n)

/-- The energy-space functional has precisely the physical doubled energy,
with no extra displacement term. -/
theorem energy_of_smooth (h : SmoothSolution u T u₀ u₁) {t : ℝ} (ht : t ∈ Ico 0 T) :
    energy (energyPath u T h.energy_domains t) = doubledEnergy u t := by
  rw [energy, strain_of_smooth h ht, EnergySeq.norm_sq, h.energy_eq_projection ht,
    modalEnergy, one_mul, h.strain_eq_projectX ht]
  have hv : ⇑(energyPath u T h.energy_domains t).2 = projectV u t :=
    funext (energyPath_snd h.energy_domains ht)
  rw [hv]
  rfl

/-- Every compact initial time interval of a smooth solution provides a
regular comparison path for the relative energy estimate. -/
theorem regular_of_smooth (h : SmoothSolution u T u₀ u₁) {τ : ℝ} (hτ : τ ∈ Ico 0 T) :
    Regular τ (energyPath u T h.energy_domains) := by
  have hm := modal_of_smooth h
  have hs : Icc 0 τ ⊆ Ico 0 T := fun _ ht => ⟨ht.1, ht.2.trans_lt hτ.2⟩
  refine ⟨⟨h.continuousOn_energyPath.mono hs, ?_⟩, ?_, ?_⟩
  · intro t ht n
    have hi : Icc 0 τ ⊆ Ici 0 := fun _ hr => hr.1
    refine ⟨(hm.dx t (hs ht) n).mono hi, ?_⟩
    rw [EnergySeq.norm_sq]
    exact (hm.dv t (hs ht) n).mono hi
  · obtain ⟨A, ha, hx⟩ := hm.rapidX τ hτ 1
    obtain ⟨B, hb, hv⟩ := hm.rapidV τ hτ 1
    refine ⟨_, ha.add hb, fun t ht n => ?_⟩
    simpa only [pow_one, mul_add] using add_le_add (hx t ht n) (hv t ht n)
  · intro t ht
    rw [energy_of_smooth h (hs ht), energy_of_smooth h (hs (left_mem_Icc.mpr hτ.1)),
      h.energy_conservation (hs ht)]

end Kirchhoff.Second
