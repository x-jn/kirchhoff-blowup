module

public import Kirchhoff.Second.Lipschitz
public import Kirchhoff.Analysis.Trace

@[expose] public section

/-! # Weak convergence at moving observation times

Observation times may approach the singular time from either side.
Global energy bounds control the motion of each fixed mode, and the
left limits of the reference solution identify the weak limit.
-/

noncomputable section
namespace Kirchhoff.Second
open Set Filter
open scoped Topology NNReal

private theorem endpoint_component {U : ℕ → ℝ → EnergySeq} {u : ℝ → EnergySeq}
    {T : ℝ} {r : ℕ → ℝ} {a : ℝ} {L : ℝ≥0} {n : ℕ}
    (hT : 0 < T) (hr : Tendsto r atTop (𝓝 T))
    (hc : ∀ s ∈ Ico 0 T, Tendsto (fun j => U j s) atTop (𝓝 (u s)))
    (hp : Tendsto (fun t => u t n) (𝓝[<] T) (𝓝 a))
    (hlip : ∀ j, LipschitzWith L (fun t => U j t n)) :
    Tendsto (fun j => U j (r j) n) atTop (𝓝 a) := by
  have he := (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).continuous
  obtain ⟨b, hb, hleft, _⟩ := Trace.scalar_endpoint hT hr
    (U := fun j t => U j t n) (u := fun t => u t n) hlip
    (fun s hs => he.continuousAt.tendsto.comp (hc s hs))
  rwa [tendsto_nhds_unique hp hleft]

/-- Finite solutions approaching the regular trajectory strongly before the
singular time converge weakly to its trace at any times converging to it. -/
theorem endpoint_weak {Z : ℕ → ℝ → X} {Y : ℝ → X} {T : ℝ} {p : X} {r : ℕ → ℝ}
    (hZ : ∀ j, Global (Z j)) (hT : 0 < T)
    (hc : ∀ t ∈ Ico 0 T, Tendsto (fun j => Z j t) atTop (𝓝 (Y t)))
    (hp : ∀ n, Tendsto (fun t => (Y t).1 n) (𝓝[<] T) (𝓝 (p.1 n)) ∧
      Tendsto (fun t => (Y t).2 n) (𝓝[<] T) (𝓝 (p.2 n)))
    (hr : Tendsto r atTop (𝓝 T)) :
    Tendsto (fun j => toWeakSpace ℝ X (Z j (r j))) atTop (𝓝 (toWeakSpace ℝ X p)) := by
  have he : Tendsto (fun j => energy (Z j 0)) atTop (𝓝 (energy (Y 0))) :=
    Trace.energy_continuous.continuousAt.tendsto.comp (hc 0 ⟨le_rfl, hT⟩)
  obtain ⟨K, hK⟩ := he.bddAbove_range
  have hinit (j : ℕ) : energy (Z j 0) ≤ K := hK ⟨j, rfl⟩
  have hL (n j : ℕ) := (hZ j).lipschitz_modes (hinit j) n
  refine Trace.weak_pair (C := Real.sqrt K) (Eventually.of_forall fun j => ?_)
    (fun n => ?_) (fun n => ?_)
  · obtain ⟨h₁, h₂⟩ := energy_controls_components (((hZ j).conserved (r j)).trans_le (hinit j))
    exact ⟨Real.le_sqrt_of_sq_le h₁, Real.le_sqrt_of_sq_le h₂⟩
  · exact endpoint_component (U := fun j t => (Z j t).1) (u := fun t => (Y t).1) (n := n)
      hT hr (fun t ht => (hc t ht).fst_nhds) (hp n).1 (fun j => (hL n j).1)
  · exact endpoint_component (U := fun j t => (Z j t).2) (u := fun t => (Y t).2) (n := n)
      hT hr (fun t ht => (hc t ht).snd_nhds) (hp n).2 (fun j => (hL n j).2)

end Kirchhoff.Second
