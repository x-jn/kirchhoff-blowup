module

public import Kirchhoff.Domains.Commutator.Mul
public import Mathlib.Tactic.Abel

/-!
# First-order rows and their bilinear forms

The rows start with the value and each first derivative of the zero extension.
When a difference operator passes through a row, its principal part acts on
the output in the ambient Lebesgue space. The remainder converges to another
row. For a pair of rows the principal parts cancel by adjointness.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Commutator

open Filter
open scoped InnerProductSpace Topology ContDiff

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The row `P` uses at most first derivatives, with smooth coefficients.
The two generators will be the value `A` and the gradient components `G j`. -/
inductive Row (A : E →L[ℝ] Full d) (G : Fin d → E →L[ℝ] Full d) :
    (E →L[ℝ] Full d) → Prop where
  | zero : Row A G 0
  | value : Row A G A
  | grad (j : Fin d) : Row A G (G j)
  | add {P Q} : Row A G P → Row A G Q → Row A G (P + Q)
  | neg {P} : Row A G P → Row A G (-P)
  | mul {P} {b : Space d → ℝ} : Row A G P → ContDiff ℝ ∞ b → HasCompactSupport b →
      Row A G (mulOp b ∘L P)

/-- A real Lebesgue pairing of two rows. -/
def term (P Q : E →L[ℝ] Full d) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp P Q

/-- Finite signed sums of pairings are stable under commutation. -/
inductive Form (A : E →L[ℝ] Full d) (G : Fin d → E →L[ℝ] Full d) :
    (E →L[ℝ] E →L[ℝ] ℝ) → Prop where
  | zero : Form A G 0
  | pair {P Q} : Row A G P → Row A G Q → Form A G (term P Q)
  | add {B C} : Form A G B → Form A G C → Form A G (B + C)
  | neg {B} : Form A G B → Form A G (-B)

variable {A : E →L[ℝ] Full d} {G : Fin d → E →L[ℝ] Full d}

theorem Form.sum {ι : Type*} (s : Finset ι) {B : ι → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ i, Form A G (B i)) : Form A G (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact .add (hB i) ih

/-- A difference on the graph acts on the output of a first-order row like
the ambient operator `S`, up to a remainder converging strongly in L². -/
def RowLimit (A : E →L[ℝ] Full d) (G : Fin d → E →L[ℝ] Full d)
    (D : ℝ → E → E) (S : ℝ → Full d →L[ℝ] Full d) (P : E →L[ℝ] Full d) : Prop :=
  ∃ R, Row A G R ∧ ∀ u, Tendsto (fun h => P (D h u) - S h (P u)) (𝓝[≠] (0 : ℝ)) (𝓝 (R u))

/-- Only a commutator with a smooth scalar coefficient is needed on the
ambient space. Its limit is multiplication by a smooth compactly supported symbol. -/
def ScalarLimit (S : ℝ → Full d →L[ℝ] Full d) : Prop :=
  ∀ b : Space d → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
    ∃ a : Space d → ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ ∀ y,
      Tendsto (fun h => mulOp b (S h y) - S h (mulOp b y)) (𝓝[≠] (0 : ℝ)) (𝓝 (mulOp a y))

variable {D : ℝ → E → E} {S : ℝ → Full d →L[ℝ] Full d}

/-- Differencing an arbitrary row reduces to the generators and the product rule. -/
theorem Row.limit {P : E →L[ℝ] Full d} (hP : Row A G P)
    (hA : RowLimit A G D S A) (hG : ∀ j, RowLimit A G D S (G j))
    (hS : ScalarLimit S) : RowLimit A G D S P := by
  induction hP with
  | zero =>
    refine ⟨0, .zero, fun u => ?_⟩
    change Tendsto (fun h => (0 : Full d) - S h 0) _ (𝓝 0)
    simpa only [map_zero, sub_zero] using
      (tendsto_const_nhds (x := (0 : Full d)) (f := 𝓝[≠] (0 : ℝ)))
  | value => exact hA
  | grad j => exact hG j
  | @add P Q _ _ hP hQ =>
    obtain ⟨R, hR, hr⟩ := hP
    obtain ⟨T, hT, ht⟩ := hQ
    refine ⟨R + T, .add hR hT, fun u => ((hr u).add (ht u)).congr' ?_⟩
    filter_upwards with h
    change P (D h u) - S h (P u) + (Q (D h u) - S h (Q u)) =
      P (D h u) + Q (D h u) - S h (P u + Q u)
    rw [map_add]
    abel
  | @neg P _ hP =>
    obtain ⟨R, hR, hr⟩ := hP
    refine ⟨-R, .neg hR, fun u => (hr u).neg.congr' ?_⟩
    filter_upwards with h
    change -(P (D h u) - S h (P u)) = -P (D h u) - S h (-P u)
    rw [map_neg]
    abel
  | @mul P b hP hb hk ih =>
    obtain ⟨R, hR, hr⟩ := ih
    obtain ⟨a, ha, hak, hl⟩ := hS b hb hk
    refine ⟨(mulOp b ∘L R) + (mulOp a ∘L P), .add (.mul hR hb hk) (.mul hP ha hak), ?_⟩
    intro u
    have hlim := ((mulOp b).continuous.tendsto (R u)).comp (hr u)
    refine (hlim.add (hl (P u))).congr' ?_
    filter_upwards with h
    change mulOp b (P (D h u) - S h (P u)) + (mulOp b (S h (P u)) - S h (mulOp b (P u))) =
      mulOp b (P (D h u)) - S h (mulOp b (P u))
    rw [map_sub]
    abel

/-- The two limiting remainders give the new form. The high-order terms
cancel exactly before taking a limit, so no second derivative of either
argument is required. -/
theorem Form.limit {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : Form A G B)
    {D' : ℝ → E → E} {S' : ℝ → Full d →L[ℝ] Full d}
    (hD : ∀ P, Row A G P → RowLimit A G D S P)
    (hD' : ∀ Q, Row A G Q → RowLimit A G D' S' Q)
    (hadj : ∀ h y z, ⟪S h y, z⟫_ℝ = ⟪y, S' h z⟫_ℝ) :
    ∃ C, Form A G C ∧ ∀ u v, Tendsto (fun h => B (D h u) v - B u (D' h v))
      (𝓝[≠] (0 : ℝ)) (𝓝 (C u v)) := by
  induction hB with
  | zero =>
    refine ⟨0, .zero, fun u v => ?_⟩
    change Tendsto (fun _ => (0 : ℝ) - 0) _ (𝓝 0)
    rw [sub_zero]
    exact tendsto_const_nhds
  | @pair P Q hp hq =>
    obtain ⟨R, hR, hr⟩ := hD P hp
    obtain ⟨T, hT, ht⟩ := hD' Q hq
    refine ⟨term R Q + -term P T, .add (.pair hR hq) (.neg (.pair hp hT)), ?_⟩
    intro u v
    have h₁ := (hr u).inner (𝕜 := ℝ) (tendsto_const_nhds (x := Q v))
    have h₂ := (tendsto_const_nhds (x := P u)).inner (𝕜 := ℝ) (ht v)
    refine (h₁.add h₂.neg).congr' ?_
    filter_upwards with h
    change ⟪P (D h u) - S h (P u), Q v⟫_ℝ + -⟪P u, Q (D' h v) - S' h (Q v)⟫_ℝ =
      ⟪P (D h u), Q v⟫_ℝ - ⟪P u, Q (D' h v)⟫_ℝ
    rw [inner_sub_left, inner_sub_right, hadj]
    ring
  | @add B C _ _ hB hC =>
    obtain ⟨R, hR, hr⟩ := hB
    obtain ⟨T, hT, ht⟩ := hC
    refine ⟨R + T, .add hR hT, fun u v => ((hr u v).add (ht u v)).congr' ?_⟩
    filter_upwards with h
    change B (D h u) v - B u (D' h v) + (C (D h u) v - C u (D' h v)) =
      B (D h u) v + C (D h u) v - (B u (D' h v) + C u (D' h v))
    ring
  | @neg B _ hB =>
    obtain ⟨R, hR, hr⟩ := hB
    refine ⟨-R, .neg hR, fun u v => (hr u v).neg.congr' ?_⟩
    filter_upwards with h
    change -(B (D h u) v - B u (D' h v)) = -B (D h u) v - -B u (D' h v)
    ring

end Kirchhoff.Domains.Commutator
