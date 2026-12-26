module

public import Kirchhoff.Domains.Regularity.Tangential
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Polynomial estimates for families of vectors -/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Regularity.Poly

variable {I E F : Type} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {ρ : I → ℝ} {f g : I → E} {w : I → F}

theorem of_le (hw : Poly ρ w) (h : ∀ i, ‖f i‖ ≤ ‖w i‖) : Poly ρ f := by
  obtain ⟨C, hC, n, hw⟩ := hw
  exact ⟨C, hC, n, fun i => (h i).trans (hw i)⟩

theorem const (ρ : I → ℝ) (a : E) : Poly ρ (fun _ => a) :=
  ⟨‖a‖, norm_nonneg _, 0, by simp⟩

theorem param (ρ : I → ℝ) : Poly ρ ρ := by
  refine ⟨1, zero_le_one, 1, ?_⟩
  intro i
  rw [Real.norm_eq_abs, pow_one, one_mul]
  exact le_add_of_nonneg_left zero_le_one

theorem add (hf : Poly ρ f) (hg : Poly ρ g) : Poly ρ (fun i => f i + g i) := by
  obtain ⟨C, hC, n, hf⟩ := hf
  obtain ⟨D, hD, m, hg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, max n m, ?_⟩
  intro i
  have h : 1 ≤ 1 + |ρ i| := le_add_of_nonneg_right (abs_nonneg _)
  rw [add_mul]
  exact (norm_add_le _ _).trans <| add_le_add
    ((hf i).trans <| mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_left _ _)) hC)
    ((hg i).trans <| mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_right _ _)) hD)

theorem neg (hf : Poly ρ f) : Poly ρ (fun i => -f i) :=
  hf.of_le fun i => (norm_neg (f i)).le

theorem sub (hf : Poly ρ f) (hg : Poly ρ g) : Poly ρ (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul [NormedSpace ℝ E] {a : I → ℝ} (ha : Poly ρ a) (hf : Poly ρ f) :
    Poly ρ (fun i => a i • f i) := by
  obtain ⟨C, hC, n, ha⟩ := ha
  obtain ⟨D, hD, m, hf⟩ := hf
  refine ⟨C * D, mul_nonneg hC hD, n + m, ?_⟩
  intro i
  rw [norm_smul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (ha i) (hf i) (norm_nonneg _) ((norm_nonneg _).trans (ha i))

theorem mul {a b : I → ℝ} (ha : Poly ρ a) (hb : Poly ρ b) :
    Poly ρ (fun i => a i * b i) := ha.smul hb

theorem sq {a : I → ℝ} (ha : Poly ρ a) : Poly ρ (fun i => a i ^ 2) := by
  simpa only [_root_.sq] using ha.mul ha

theorem map [NormedSpace ℝ E] [NormedSpace ℝ F] (hf : Poly ρ f) (L : E →L[ℝ] F) :
    Poly ρ (fun i => L (f i)) := by
  obtain ⟨C, hC, n, hf⟩ := hf
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, n, ?_⟩
  intro i
  rw [mul_assoc]
  exact (L.le_opNorm _).trans <| mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)

theorem finsetSum {ι : Type} {g : ι → I → E} (s : Finset ι) (hg : ∀ j ∈ s, Poly ρ (g j)) :
    Poly ρ (fun i => ∑ j ∈ s, g j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const ρ (0 : E)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hg j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => hg k (Finset.mem_insert_of_mem hk))

theorem sum {ι : Type} [Fintype ι] {g : ι → I → E} (hg : ∀ j, Poly ρ (g j)) :
    Poly ρ (fun i => ∑ j, g j i) :=
  finsetSum Finset.univ fun j _ => hg j

end Kirchhoff.Domains.Regularity.Poly
