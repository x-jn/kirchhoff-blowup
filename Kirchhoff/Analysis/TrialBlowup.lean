module

public import Kirchhoff.Analysis.Edgewise
public import Kirchhoff.RealModes.Extraction
public import Kirchhoff.Analysis.TrialApproximation

@[expose] public section

/-!
# From matched finite arcs to the terminal wave

The Gaussian threshold is independent of the waits, the integer scale and
the number of retained generations. The time limits on the four incident
edges and the estimates on their closed intervals use the same subsequence
as the wave satisfying all the quantitative conclusions.
-/

noncomputable section

namespace Kirchhoff.Cascade.Trial.ArcTable

open Set Filter Terminal
open scoped Topology

variable {β E a L U α l u : ℝ}

/-- The extraction retains the full edge clocks and all closed-edge packet
estimates, and the spectral rates on both sides of the rescaling. -/
theorem eventually_limit_rate
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (ha : 1 < a) (hL : 0 < L) (hU : 0 < U)
    (hα : 0 < α) (hl : 0 < l) (hlu : l ≤ u) (C : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∀ w : ℕ → ℕ,
      (∀ m, w m ∈ Icc (Waiting.base J m) (Waiting.base J m + C)) →
      ∀ r : ℝ, 0 < r → ∀ e : Label ↪ ℕ,
      (∀ i : Label, L * (r * a^i.1) ≤ freq (e i) ∧ freq (e i) ≤ U * (r * a^i.1)) →
      (∀ N, 0 < N → ∃ A : ArcTable N w, A.Fits e r a α J l u β E) →
      ∃ (P : Approximation β E) (dt : ℕ → ℕ → ℝ) (x : P.Extraction) (v : ℕ → Fin 4 → ℝ),
        P.slot = Frequencies.slot e ∧ P.d = Clock.duration w dt ∧ P.Witness x ∧
        (∀ j i, Tendsto (fun n => Clock.edge w dt (x.φ n) j i) atTop (𝓝 (v j i))) ∧
        (∀ j i, v j i ∈ Icc (Clock.lower J a r l j / 4) (Clock.upper J C a r u j / 4)) ∧
        (∀ j i, 0 < v j i) ∧ Duration.total v = x.d ∧
        P.ClockLimits x v w dt ∧
        P.EdgeBounds x.x x.v x.d v (fun j i => (activeAt (4*j+i.val)).map e) ∧
        Rate.TwoSided x.T (reconstruct x.x) ∧ Rate.TwoSided x.endTime x.wave := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_approximation hβ hE ha hU hα hl hlu C] with J hJ h
  intro w hw r hr e hfreq htr
  obtain ⟨P, dt, hs, hlo, hhi, hdt, hd, hp⟩ := h w hw r hr e (fun i => (hfreq i).2) htr
  obtain ⟨x, v, hx, hv, hvb, hvp, hsum, hc, he⟩ := P.limit_clock hJ ha hr hl hlu hw hdt hd
    (fun j i => (activeAt (4*j+i.val)).map e) hp
  refine ⟨P, dt, x, v, hs, hd, hx, hv, hvb, hvp, hsum, hc, he, ?_⟩
  have hu := hl.trans_le hlu
  have hlo' : 0 < 4 * l := by positivity
  have hhi' : 0 < 4 * (6 + 2 * (C : ℝ)) * u := by positivity
  have htime (j : ℕ) : x.d j ∈ Icc (Clock.lower J a r l j) (Clock.upper J C a r u j) := by
    rw [← hlo, ← hhi]
    exact x.duration j
  have hslot : ∀ j n, n ∈ P.slot j → L * (r * a^j) ≤ freq n ∧ freq n ≤ U * (r * a^j) := by
    rw [hs]
    intro j n hn
    obtain ⟨d, rfl⟩ := (Frequencies.mem_slot_iff e).mp hn
    exact hfreq (j, d)
  exact ⟨hx.unscaled_rate ha hr hJ hlo' hhi' hL hU htime hslot,
    hx.wave_rate ha hr hJ hlo' hhi' hL hU htime hslot⟩

/-- A common waiting rule and a fixed injection for the whole family of
finite truncations suffice. The injection need not be surjective. -/
theorem eventually_strengthened
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (ha : 1 < a) (hL : 0 < L) (hU : 0 < U)
    (hα : 0 < α) (hl : 0 < l) (hlu : l ≤ u) (C : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∀ w : ℕ → ℕ,
      (∀ m, w m ∈ Icc (Waiting.base J m) (Waiting.base J m + C)) →
      ∀ r : ℝ, 0 < r → ∀ e : Label ↪ ℕ,
      (∀ i : Label, L * (r * a^i.1) ≤ freq (e i) ∧ freq (e i) ≤ U * (r * a^i.1)) →
      (∀ N, 0 < N → ∃ A : ArcTable N w, A.Fits e r a α J l u β E) →
      StrengthenedBlowup β E := by
  filter_upwards [eventually_limit_rate hβ hE ha hL hU hα hl hlu C] with J h
  intro w hw r hr e hfreq htr
  obtain ⟨_, _, x, _, _, _, hx, _, _, _, _, _, _, hrate⟩ := h w hw r hr e hfreq htr
  exact hx.strengthened hrate.2

set_option linter.concreteInstances false

/-- All truncations use one grid and one embedding. The comparison with
the integer weight is needed only for the auxiliary moment estimate.
Every differential equation uses the selected real frequency. -/
theorem eventually_grid [G : Grid]
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (ha : 1 < a) (hL : 0 < L) (hU : 0 < U)
    (hα : 0 < α) (hl : 0 < l) (hlu : l ≤ u) (C : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∀ w : ℕ → ℕ,
      (∀ m, w m ∈ Icc (Waiting.base J m) (Waiting.base J m + C)) →
      ∀ (R : ℕ) (Ω : Label → ℝ) (h : Frequencies.Admissible R Ω),
      (∀ i : Label, L * a^i.1 ≤ Ω i ∧ Ω i ≤ U * a^i.1) →
      (∀ N, 0 < N → ∃ A : ArcTable N w, A.Fits h.embedding R a α J l u β E) →
      CascadeLimit β E := by
  have hU' : 0 < 3 * U / 2 := by positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_approximation hβ hE ha hU' hα hl hlu C] with J hJ hA
  intro w hw R Ω h hΩ htr
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr h.pos
  have hν (i : Label) : Grid.ν (h.embedding i) ≤ 3 * U / 2 * (R * a ^ i.1) := by
    rw [h.freq_embedding]
    exact (h.shape i (hΩ i).1 (hΩ i).2).2
  obtain ⟨P, _, hs, hlo, hhi, _⟩ := hA w hw R hr h.embedding hν htr
  obtain ⟨x, hx⟩ := P.limit
  have ht (j : ℕ) : x.d j ∈ Icc (Clock.lower J a R l j) (Clock.upper J C a R u j) := by
    rw [← hlo, ← hhi]
    exact x.duration j
  have hslot : ∀ j n, n ∈ P.slot j →
      L / 4 * (R * a^j) ≤ freq n ∧ freq n ≤ (3 * U) * (R * a^j) := by
    rw [hs]
    intro j n hn
    obtain ⟨hl', hu'⟩ := h.slot_shape (fun i => (hΩ i).1) (fun i => (hΩ i).2) j n hn
    constructor
    · linarith only [hl', G.upper n]
    · linarith only [hu', G.lower n]
  have hf : 0 < L / 4 := by positivity
  have hg : 0 < 3 * U := by positivity
  have hp := Terminal.Approximation.Witness.packet_frequencies
    (P := P) ha hr hf hg hslot
  have hu := hl.trans_le hlu
  refine ⟨P, x, hx, ?_⟩
  exact Rate.index_rate (d := x.d) (T := x.T) (J := J) (active := Terminal.packet P.slot)
    rfl hx.coeff_pos ha hr hJ (show 0 < 4 * l by positivity)
    (show 0 < 4 * (6 + 2 * (C : ℝ)) * u by positivity) (half_pos hE.1)
    (mul_pos (by norm_num) P.bound_pos) hf (mul_pos hg (zero_lt_one.trans ha))
    ht hp hx.active hx.passive P.rapid_square

/-- The ideal two-sided box is uniform in the scale. Rounding and replacing
the frequency by its zero-based index incur only the displayed constant
factors in the finite-system estimates. -/
theorem eventually_rounded
    (hβ : β ∈ Ioc 0 (1/2)) (hE : E ∈ Ioc 0 1) (ha : 1 < a) (hL : 0 < L) (hU : 0 < U)
    (hα : 0 < α) (hl : 0 < l) (hlu : l ≤ u) (C : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∀ w : ℕ → ℕ,
      (∀ m, w m ∈ Icc (Waiting.base J m) (Waiting.base J m + C)) →
      ∀ (R : ℕ) (Ω : Label → ℝ) (h : Frequencies.Admissible R Ω),
      (∀ i : Label, L * a^i.1 ≤ Ω i ∧ Ω i ≤ U * a^i.1) →
      (∀ N, 0 < N → ∃ A : ArcTable N w, A.Fits h.embedding R a α J l u β E) →
      StrengthenedBlowup β E := by
  filter_upwards [eventually_strengthened hβ hE ha (half_pos hL)
    (show 0 < 3 * U / 2 by positivity) hα hl hlu C] with J hJ
  intro w hw R Ω h hΩ htr
  refine hJ w hw R (Nat.cast_pos.mpr h.pos) h.embedding ?_ htr
  intro i
  exact h.shape i (hΩ i).1 (hΩ i).2

end Kirchhoff.Cascade.Trial.ArcTable
