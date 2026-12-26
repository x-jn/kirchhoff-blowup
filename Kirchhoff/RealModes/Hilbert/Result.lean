module

public import Kirchhoff.RealModes.Hilbert.Trace
public import Kirchhoff.RealModes.Hilbert.Uniqueness.Maximal

@[expose] public section

/-!
# From real modes to the Hilbert-space blow-up profile

Only the chosen eigenvectors are used in the construction. Smooth
competitors in the maximality assertion may occupy the full Hilbert space.
-/

noncomputable section

namespace Kirchhoff.RealModes.Hilbert

open Set Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem profile_of_orbit (A : E →ₗ.[ℝ] E) (hA : IsSelfAdjoint A) (hpos : Positive A)
    (b : ℕ → E) (ν : ℕ → ℝ) (hon : Orthonormal ℝ b)
    (heig : ∀ i, (b i, (ν i)^2 • b i) ∈ A.graph) (o : Orbit ν) :
    Profile A o.T (U o b) (V o b) (P o b) (Q o b) := by
  have hs := wave_solution o hon hA heig
  have hp := wave_powers o hon hA heig
  have h₀ := hp 0 (left_mem_Ico.mpr o.pos)
  have hT := trace_powers o hon hA heig
  have hno : ¬ ∃ x v : E,
      Tendsto (fun t => (U o b (1/2) t, V o b 0 t)) (𝓝[<] o.T) (𝓝 (x,v)) := by
    rintro ⟨x,v,h⟩
    exact no_strong hon o tendsto_id (x,v) h
  exact {
    pos := o.pos
    initial := ⟨h₀.1.smooth, h₀.2.smooth⟩
    solution := hs
    powers := hp
    smooth := wave_smooth o hon
    derivative := wave_derivative o hon
    maximal := hs.maximal_of_no_energy_limit hA hpos o.pos
      (fun t ht => (hp t ht).1.spectral (1/2)) hno
    energy := wave_energy o hon
    terminal := hT
    smoothTrace := ⟨hT.1.smooth, hT.2.smooth⟩
    weakTrace := weak_graph hon o
    gap := wave_gap o hon
    noLimit := hno
    noStrongSeq := fun _ hτ => no_strong hon o hτ
    rate := wave_rate o hon
    blowup := wave_blowup o hon
  }

/-- The support statement holds simultaneously for all powered paths and
both terminal vectors. In particular every orthogonal direction outside
the chosen span has zero coefficient throughout. -/
theorem supported {ν : ℕ → ℝ} (o : Orbit ν) {b : ℕ → E} (hon : Orthonormal ℝ b)
    (s : ℝ) :
    let M := (Submodule.span ℝ (range b)).topologicalClosure
    P o b s ∈ M ∧ Q o b s ∈ M ∧ ∀ t ∈ Ico 0 o.T, U o b s t ∈ M ∧ V o b s t ∈ M := by
  have h₀ : (0 : ℝ) ∈ Ico 0 1 := left_mem_Ico.mpr zero_lt_one
  exact ⟨spectral_in_span o hon (o.rapid_div_freq o.rapidP) s h₀,
    spectral_in_span o hon o.rapidQ s h₀, fun _ ht =>
    ⟨spectral_in_span o hon (o.rapid_div_freq o.motion.rapidX) s ht,
     spectral_in_span o hon o.motion.rapidV s ht⟩⟩

theorem of_orbit (A : E →ₗ.[ℝ] E) (hA : IsSelfAdjoint A) (hpos : Positive A)
    (b : ℕ → E) (ν : ℕ → ℝ) (hon : Orthonormal ℝ b)
    (heig : ∀ i, (b i, (ν i)^2 • b i) ∈ A.graph) (o : Orbit ν) : Blowup A :=
  ⟨_, _, _, _, _, profile_of_orbit A hA hpos b ν hon heig o⟩

theorem of_selection {ι : Type*} (A : E →ₗ.[ℝ] E) (hA : IsSelfAdjoint A) (hpos : Positive A)
    (b : ι → E) (ν : ι → ℝ) (hon : Orthonormal ℝ b)
    (heig : ∀ i, (b i, (ν i)^2 • b i) ∈ A.graph)
    (hs : ∃ e : ℕ ↪ ι, Nonempty (Orbit (ν ∘ e))) : Blowup A := by
  obtain ⟨e, ⟨o⟩⟩ := hs
  exact of_orbit A hA hpos (b ∘ e) (ν ∘ e) (hon.comp e e.injective) (fun n => heig (e n)) o

end Kirchhoff.RealModes.Hilbert
