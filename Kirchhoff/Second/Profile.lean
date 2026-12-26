module

public import Kirchhoff.Second.Regular
public import Kirchhoff.Analysis.Strengthened

@[expose] public section

/-!
# Terminal profiles in the energy space

The smooth representatives supplied by the blow-up theorem determine one
pair of energy coordinates. The same pair realizes the weak limit and the
energy defect in the norm used for finite-mode approximation.
-/

noncomputable section
namespace Kirchhoff.Second

open Set Filter
open scoped Topology ContDiff

/-- Transfer the physical trace and the exact loss of energy to the space
of frequency-weighted displacement and velocity sequences. -/
theorem profile_of_trace {u : ℝ → ℝ → ℝ} {T : ℝ} {u₀ u₁ : ℝ → ℝ}
    (hs : SmoothSolution u T u₀ u₁) (hT : 0 < T)
    (ht : SmoothTrace (1 / 2000) (1001 / 2000) T u hs.energy_domains) :
    ∃ (B : ℝ) (f g : ℝ → ℝ) (p : X),
      B ∈ Icc (0 : ℝ) ((1 / 2000) / 2) ∧
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
      f 0 = 0 ∧ f Real.pi = 0 ∧ g 0 = 0 ∧ g Real.pi = 0 ∧
      (∀ s : ℝ, InDomain s f ∧ InDomain s g) ∧
      (∀ n, p.1 n = freq n * coeff f n ∧ p.2 n = coeff g n) ∧
      (∀ n, Tendsto (fun t => (energyPath u T hs.energy_domains t).1 n) (𝓝[<] T) (𝓝 (p.1 n)) ∧
        Tendsto (fun t => (energyPath u T hs.energy_domains t).2 n) (𝓝[<] T) (𝓝 (p.2 n))) ∧
      ‖p.1‖ ^ 2 = B / (1 / 2000 - B) ∧
      energy (energyPath u T hs.energy_domains 0) - energy p =
        (1001 / 2000) / (1 / 2000 - B) ^ 2 ∧
      Tendsto (fun t => toWeakSpace ℝ X (energyPath u T hs.energy_domains t)) (𝓝[<] T)
        (𝓝 (toWeakSpace ℝ X p)) := by
  obtain ⟨B, G, f, g, hB, _, _, hf, hg, hf₀, hfπ, hg₀, hgπ, hd, hlim,
    hstrain, _, _, _, hgap, _⟩ := ht
  let p : X :=
    (⟨mode (1 / 2) f, mem_energySeq_iff.mpr (hd (1 / 2)).1.2⟩,
     ⟨mode 0 g, mem_energySeq_iff.mpr (hd 0).2.2⟩)
  have hcoeff (n : ℕ) : p.1 n = freq n * coeff f n ∧ p.2 n = coeff g n :=
    ⟨mode_half f n, mode_zero g n⟩
  have hnear : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT hT
  have hcoord (n : ℕ) :
      Tendsto (fun t => (energyPath u T hs.energy_domains t).1 n) (𝓝[<] T) (𝓝 (p.1 n)) ∧
      Tendsto (fun t => (energyPath u T hs.energy_domains t).2 n) (𝓝[<] T) (𝓝 (p.2 n)) := by
    rw [(hcoeff n).1, (hcoeff n).2]
    exact ⟨(hlim n).1.congr' (hnear.mono fun _ h => (energyPath_fst hs.energy_domains h n).symm),
      (hlim n).2.congr' (hnear.mono fun _ h => (energyPath_snd hs.energy_domains h n).symm)⟩
  have hp : ‖p.1‖ ^ 2 = strain f := by
    rw [EnergySeq.norm_sq, Dirichlet.strain_eq_normSq
      (hf.contDiffOn.of_le (by simp)) hf₀ hfπ]
    rfl
  have he : energy p = profileEnergy f g := by
    rw [energy, profileEnergy, hp, EnergySeq.norm_sq, ← parseval (hd 0).2.1]
    simp only [(hcoeff _).2]
  refine ⟨B, f, g, p, hB, hf, hg, hf₀, hfπ, hg₀, hgπ, hd, hcoeff, hcoord, hp.trans hstrain,
    ?_, ?_⟩
  · have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
    rw [energy_of_smooth hs h0, he]
    exact hgap 0 h0
  · refine Trace.weak_of_energy (H := doubledEnergy u 0) ?_
      (fun n => (hcoord n).1) (fun n => (hcoord n).2)
    filter_upwards [hnear] with t h
    exact (energy_of_smooth hs h).trans (hs.energy_conservation h)

end Kirchhoff.Second
