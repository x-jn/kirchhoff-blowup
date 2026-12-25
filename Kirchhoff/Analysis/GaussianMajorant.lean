module

public import Kirchhoff.Cascade.Frequencies
public import Kirchhoff.Cascade.Gaussian
public import Kirchhoff.Analysis.TerminalData

@[expose] public section

/-!
# Passive majorants on the full Dirichlet spectrum

The two labels in each generation use the same Gaussian radius. The integer
scale may still depend on the initial index when choosing the smallness
threshold. The embedding does not change the total squared mass.
-/

noncomputable section

namespace Kirchhoff.Terminal.GaussianMajorant

open Cascade Cascade.Gaussian Cascade.Frequencies Filter
open scoped Topology

variable {α C E a U : ℝ}

/-- Bound on a single coordinate, extended by zero at unused frequencies. -/
def A (e : Label ↪ ℕ) (C α : ℝ) (J : ℕ) : ℕ → ℝ :=
  fill e (fun i => C * Cascade.R α J i.1)

@[simp] theorem on_label (e : Label ↪ ℕ) (C α : ℝ) (J : ℕ) (i : Label) :
    A e C α J (e i) = C * Cascade.R α J i.1 := fill_apply _ _ _

theorem off_label (e : Label ↪ ℕ) (C α : ℝ) (J : ℕ) {n : ℕ}
    (hn : n ∉ Set.range e) : A e C α J n = 0 := fill_off _ _ hn

theorem nonneg (e : Label ↪ ℕ) (hC : 0 ≤ C) (α : ℝ) (J n : ℕ) :
    0 ≤ A e C α J n := by
  by_cases hn : n ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hn
    rw [on_label]
    exact mul_nonneg hC (radius_pos _ _ _).le
  · exact (off_label _ _ _ _ hn).ge

theorem summable_labels {f : ℕ → ℝ} (hs : Summable f) (hp : ∀ n, 0 ≤ f n) :
    Summable (fun i : Label => f i.1) := by
  have h := hs.mul_of_nonneg (hasSum_fintype (fun _ : Letter => (1 : ℝ))).summable
    hp (fun _ => zero_le_one)
  simpa only [mul_one] using h

theorem tsum_labels {f : ℕ → ℝ} (hs : Summable f) (hp : ∀ n, 0 ≤ f n) :
    (∑' i : Label, f i.1) = 2 * ∑' l : ℕ, f l := by
  rw [(summable_labels hs hp).tsum_prod]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, card_letter, nsmul_eq_mul,
    Nat.cast_ofNat, tsum_mul_left]

/-- Every polynomial moment is summable for a fixed integer scale. -/
theorem rapid (e : Label ↪ ℕ) (hC : 0 ≤ C) (hα : 0 < α) (ha : 0 < a)
    (_hU : 0 ≤ U) (hupper : ∀ i : Label, freq (e i) ≤ U * a^i.1) (J k : ℕ) :
    Summable (fun n => freq n ^ k * A e C α J n) := by
  unfold A
  rw [fill_map e _ (fun n y => freq n ^ k * y) (by simp), summable_fill_iff]
  have hs := summable_weighted_R hα (pow_pos ha k) J
  have hmaj := (summable_labels hs (fun l => mul_nonneg (by positivity)
    (radius_pos _ _ _).le)).mul_left (U ^ k * C)
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hmaj
  · unfold freq
    exact mul_nonneg (by positivity) (mul_nonneg hC (radius_pos _ _ _).le)
  · have hfreq : 0 ≤ freq (e i) := by unfold freq; positivity
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hfreq (hupper i) k)
      (mul_nonneg hC (radius_pos _ _ _).le)).trans_eq
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    ring

theorem rapid_rounded {Ω : Label → ℝ} {N : ℕ} (h : Admissible N Ω) (hC : 0 ≤ C)
    (hα : 0 < α) (ha : 0 < a) (hU : 0 ≤ U) (hu : ∀ i : Label, Ω i ≤ U * a^i.1)
    (J k : ℕ) : Summable (fun n => freq n ^ k * A h.embedding C α J n) := by
  apply rapid h.embedding hC hα ha (show 0 ≤ 3 * U / 2 * N by positivity) _ J k
  intro i
  rw [h.freq_embedding]
  apply (h.comparison i).2.trans
  nlinarith [mul_le_mul_of_nonneg_left (hu i) (show (0 : ℝ) ≤ N by positivity)]

theorem tsum_sq (e : Label ↪ ℕ) (hα : 0 < α) (C : ℝ) (J : ℕ) :
    (∑' n, A e C α J n ^ 2) = 2 * C^2 * ∑' l, Cascade.R α J l ^ 2 := by
  have hs : Summable (fun l => Cascade.R α J l ^ 2) := by
    simpa using summable_tail hα J 0
  unfold A
  rw [tsum_fill_sq]
  simp_rw [mul_pow, tsum_mul_left, tsum_labels hs (fun l => sq_nonneg _)]
  ring

/-- The threshold is chosen before choosing the integer scale, and works for
every embedding at once. -/
theorem small (hα : 0 < α) (hE : 0 < E) (C : ℝ) :
    ∀ᶠ J : ℕ in atTop, ∀ e : Label ↪ ℕ, 2 * (∑' n, A e C α J n ^ 2) ≤ E / 2 := by
  have h := ((weighted_R_sq_tendsto hα (show (0:ℝ)<1 by norm_num)).const_mul
    (2 * C^2)).const_mul 2
  simp only [one_pow, one_mul, mul_zero] at h
  filter_upwards [h.eventually_le_const (show 0 < E / 2 by positivity)] with J hJ e
  rw [tsum_sq e hα]
  exact hJ

end Kirchhoff.Terminal.GaussianMajorant
