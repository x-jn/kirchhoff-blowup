module

public import Kirchhoff.Second.Approx
public import Kirchhoff.Second.Conclusions
public import Kirchhoff.Second.Deficit
public import Kirchhoff.Second.Endpoint
public import Kirchhoff.Second.FiniteWeak
public import Kirchhoff.Second.Normalize
public import Kirchhoff.Second.PhysicalSmooth
public import Kirchhoff.Second.Rigidity
public import Kirchhoff.Second.Weights

@[expose] public section

/-! # Approximation and continuation from a single regular trajectory -/

noncomputable section
namespace Kirchhoff.Second
open Filter Set
open scoped Topology

variable {T B : ℝ} {Y : ℝ → X} {p : X}

private theorem positive_defect (hB : B ∈ Icc (0 : ℝ) ((1 / 2000) / 2)) :
    0 < (1001 / 2000) / (1 / 2000 - B) ^ 2 := by
  have : 0 < 1 / 2000 - B := by linarith only [hB.2]
  positivity

/-- The energy of a finite trajectory at the sampling time equals its own
initial energy. Only convergence of the latter energies is needed. -/
theorem samples_of_trace (hT : 0 < T) (h : ∀ τ ∈ Ico 0 T, Regular τ Y)
    (hB : B ∈ Icc (0 : ℝ) ((1 / 2000) / 2))
    (hp : ∀ n, Tendsto (fun t => (Y t).1 n) (𝓝[<] T) (𝓝 (p.1 n)) ∧
      Tendsto (fun t => (Y t).2 n) (𝓝[<] T) (𝓝 (p.2 n)))
    (hs : ‖p.1‖ ^ 2 = B / (1 / 2000 - B))
    (hd : energy (Y 0) - energy p = (1001 / 2000) / (1 / 2000 - B) ^ 2)
    (z : ℕ → X) (hz : ∀ j, FiniteData (z j)) (h0 : Tendsto z atTop (𝓝 (Y 0))) :
    Samples T B Y p z := by
  constructor
  · exact Classical.axiomOfChoice fun j => (hz j).exists_global
  intro Z hZ
  have hg : ∀ j, Global (Z j) := fun j => (hZ j).1
  have hi : Tendsto (fun j => Z j 0) atTop (𝓝 (Y 0)) :=
    h0.congr fun j => (hZ j).2.symm
  have hc := interior_convergence hT h hg hi
  have obs (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 T)) :
      SampleLimit B p (fun j => Z j (r j)) := by
    have hw := endpoint_weak hg hT hc hp hr
    have he : Tendsto (fun j => energy (Z j (r j)) - energy p) atTop
        (𝓝 ((1001 / 2000) / (1 / 2000 - B) ^ 2)) := by
      rw [← hd]
      have ce : Continuous energy := Trace.energy_continuous
      exact ((ce.continuousAt.tendsto.comp hi).sub_const (energy p)).congr
        fun j => congrArg (· - energy p) ((hg j).conserved (r j)).symm
    obtain ⟨hnum, hlim⟩ := deficit_liminf hB hs hw he
    exact ⟨hw, hnum, hlim, no_strong_subseq hw he (positive_defect hB)⟩
  refine ⟨?_, fun τ hτ => (h τ ⟨hτ.1.le, hτ.2⟩).uniform_gap hτ.1 hg hi,
    obs (fun _ => T) tendsto_const_nhds, fun r _ hr => obs r hr⟩
  intro j
  refine ⟨(hg j).physical, fun L _ => ⟨(hg j).weak L, ?_⟩⟩
  intro V hV hv t ht
  exact (hg j).unique_weak hV (hv.trans (hZ j).2.symm) t ht

/-- Both the direct and energy-normalized projections approximate in every
integer spectral order and exhibit the same terminal loss of compactness. -/
theorem finite_approximation (hT : 0 < T) (h : ∀ τ ∈ Ico 0 T, Regular τ Y)
    (hB : B ∈ Icc (0 : ℝ) ((1 / 2000) / 2))
    (hp : ∀ n, Tendsto (fun t => (Y t).1 n) (𝓝[<] T) (𝓝 (p.1 n)) ∧
      Tendsto (fun t => (Y t).2 n) (𝓝[<] T) (𝓝 (p.2 n)))
    (hs : ‖p.1‖ ^ 2 = B / (1 / 2000 - B))
    (hd : energy (Y 0) - energy p = (1001 / 2000) / (1 / 2000 - B) ^ 2)
    (hz : ∀ k, Summable (weight k (Y 0))) : FiniteApproximation T B Y p := by
  have any := samples_of_trace hT h hB hp hs hd
  have hpos : 0 < energy (Y 0) := by
    have hn : 0 ≤ energy p := by unfold energy; positivity
    linarith only [hd, hn, positive_defect hB]
  obtain ⟨a, ha, ha₁, he⟩ := normalize hpos
  exact ⟨any, ⟨trunc_allOrders hz, trunc_tendsto _,
      any _ (fun j => trunc_finite j _) (trunc_tendsto _)⟩,
    a, ha, ha₁, he, scaled_allOrders hz ha₁, scaled_trunc_tendsto _ ha₁,
    any _ (fun j => (trunc_finite j _).smul (a j)) (scaled_trunc_tendsto _ ha₁)⟩

/-- In particular the increase cannot be confined to the singular time. -/
theorem obstruction (hT : 0 < T) (h : ∀ τ ∈ Ico 0 T, Regular τ Y)
    (hno : ∀ p : X, ¬ Tendsto Y (𝓝[<] T) (𝓝 p)) : Obstruction T (Y 0) := by
  have inc (V : ℝ → X) (hV : Weak T V) (h0 : V 0 = Y 0) :
      ∃ t ∈ Ioo 0 T, energy (Y 0) < energy (V t) := by
    obtain ⟨t, ht, he⟩ := overshoot hT h hno hV h0
    have hn : 0 ≠ t := by rintro rfl; exact lt_irrefl _ he
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 hn, ht.2⟩, h0 ▸ he⟩
  refine ⟨?_, ?_, inc, fun V hV => inc V (hV T hT)⟩
  · rintro ⟨V, hV, h0, he⟩
    obtain ⟨t, ht, hi⟩ := inc V hV h0
    exact hi.not_ge (he t (Ioo_subset_Icc_self ht))
  · rintro ⟨V, hV, h0, he⟩
    obtain ⟨t, ht, hi⟩ := inc V (hV T hT) h0
    exact hi.ne (he t ht.1.le).symm

end Kirchhoff.Second
