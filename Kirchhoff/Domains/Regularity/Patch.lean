module

public import Kirchhoff.Domains.Regularity.Equation
public import Kirchhoff.Domains.Regularity.Normal
public import Kirchhoff.Domains.Weak.Green
public import Kirchhoff.Domains.Spectrum.Basis

/-!
# Polynomial bounds for all weak derivatives on a chart

Combine the form-domain commutation argument with the distributional
recovery of normal derivatives. The spatial patch is the part of the
chart where the cutoff in the localized differences is identically one.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Regularity

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {p : Space d} {U : Opens (Space d)}
    {I : Type} {ρ : I → ℝ} {c : Chart Ω p}

def patch (c : Chart Ω p) (ho : IsOpen Ω) : Opens (Space d) :=
  ⟨Ω ∩ Metric.ball p (c.r / 4), ho.inter Metric.isOpen_ball⟩

theorem patch_subset (c : Chart Ω p) (ho : IsOpen Ω) : ↑(patch c ho) ⊆ Ω :=
  Set.inter_subset_left

/-- A family of distributions has representatives with polynomial mass bounds. -/
def L2Controlled (Ω : Set (Space d)) (ρ : I → ℝ) (u : I → Weak.D U) : Prop :=
  ∃ f : I → H Ω, Poly ρ f ∧ ∀ i, u i = Weak.ofL2 U (f i)

theorem Generated.controlled {f u : I → Weak.D U}
    (hu : Generated c ρ f u) (hU : ↑U ⊆ Ω) (hb : Bornology.IsBounded Ω)
    (ht : ∀ w : List (Fin d), ∃ g : I → V Ω, Poly ρ g ∧
      ∀ i, tangJet c w (f i) = Weak.ofL2 U (V.val (g i))) :
    L2Controlled Ω ρ u := by
  induction hu with
  | word w =>
    obtain ⟨g, hg, he⟩ := ht w
    exact ⟨fun i => V.val (g i), hg.map (V.proj Ω), he⟩
  | transverse w =>
    obtain ⟨g, hg, he⟩ := ht w
    refine ⟨fun i => V.grad (g i) c.i,
      hg.map ((PiLp.proj 2 (fun _ : Fin d => H Ω) c.i).comp (V.gradient Ω)), fun i => ?_⟩
    simp only [he, Weak.ofL2_grad hU]
  | zero =>
    exact ⟨fun _ => 0, .const ρ _, fun _ => (map_zero _).symm⟩
  | add _ _ h k =>
    obtain ⟨g, hg, he⟩ := h
    obtain ⟨l, hl, hd⟩ := k
    exact ⟨_, hg.add hl, fun i => by simp only [map_add, he, hd]⟩
  | sub _ _ h k =>
    obtain ⟨g, hg, he⟩ := h
    obtain ⟨l, hl, hd⟩ := k
    exact ⟨_, hg.sub hl, fun i => by simp only [map_sub, he, hd]⟩
  | scale _ ha h =>
    obtain ⟨g, hg, he⟩ := h
    exact ⟨_, ha.smul hg, fun i => by simp only [map_smul, he]⟩
  | coeff _ ha h =>
    obtain ⟨g, hg, he⟩ := h
    exact ⟨_, hg.map (Weak.multiplier hb ha), fun i =>
      by simp only [he, Weak.mul_ofL2 U hb ha]⟩

/-- In the inner patch the localized differential operator has no cutoff. -/
theorem target_on_patch (c : Chart Ω p) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (k : Fin d) (hk : k ≠ c.i) (u : V Ω) (v : H Ω)
    (h : ∀ᵐ x ∂μ Ω, v x =
      c.cutoff x * (V.grad u k x + partialD k c.g x * V.grad u c.i x)) :
    tang c k (Weak.ofL2 (patch c ho) (V.val u)) = Weak.ofL2 (patch c ho) v := by
  have hs := Weak.partialD_smooth k c.smooth
  rw [tang_apply, Weak.ofL2_grad (patch_subset c ho), Weak.ofL2_grad (patch_subset c ho),
    tilt, ite_eq_right hk, Weak.mul_ofL2 _ hb hs, ← map_add]
  apply Weak.ofL2_congr
  filter_upwards [h, Weak.multiplier_coe_ae hb hs (V.grad u c.i),
    Lp.coeFn_add (V.grad u k) (Weak.multiplier hb hs (V.grad u c.i))] with x hx hm hv hU
  rw [hv, Pi.add_apply, hm, hx, c.cutoff_one hU.2, one_mul]

variable {S : Scheme (V Ω) (H Ω)} {L : I → ℝ} {u : I → V Ω}

/-- Each tangential word has a representative in the global Dirichlet form
domain. This global extension agrees with the derivative only on the patch. -/
theorem Lifts.tangential (hu : Lifts S ρ L u) (hL : Poly ρ L)
    (hJ : S.J = V.proj Ω) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : ∀ k, k ≠ c.i → ∃ D : Direction S, ∀ v, ∀ᵐ x ∂μ Ω,
      D.target v x = c.cutoff x * (V.grad v k x + partialD k c.g x * V.grad v c.i x))
    (w : List (Fin d)) :
    ∃ g, Lifts S ρ L g ∧ ∀ i,
      tangJet c w (Weak.ofL2 (patch c ho) (V.val (u i))) =
        Weak.ofL2 (patch c ho) (V.val (g i)) := by
  induction w with
  | nil => exact ⟨u, hu, fun _ => rfl⟩
  | cons k w ih =>
    by_cases hk : k = c.i
    · subst k
      refine ⟨fun _ => 0, .of_eigen (.const ρ _) ?_, ?_⟩
      · simp
      · simp [tangJet_cons, V.val]
    obtain ⟨D, hd⟩ := hD k hk
    obtain ⟨g, hg, he⟩ := ih
    obtain ⟨f, hf, hf'⟩ := hg.diff hL D
    refine ⟨f, hf, fun i => ?_⟩
    rw [tangJet_cons, he]
    have h : V.val (f i) = D.target (g i) := by rw [V.val, ← hJ, hf']
    rw [h]
    exact target_on_patch c ho hb k hk (g i) _ (hd (g i))

theorem modes_lift (B : DirichletBasis Ω) (hJ : S.J = V.proj Ω) :
    Lifts S B.ν (fun i => 1 + B.ν i ^ 2) B.mode := by
  apply Lifts.of_eigen
  · refine ⟨1, zero_le_one, 1, fun i => ?_⟩
    rw [one_mul, pow_one, abs_of_pos (B.pos i)]
    nlinarith [B.norm_sq_mode i, B.pos i, norm_nonneg (B.mode i)]
  · intro i v
    rw [B.inner_mode, hJ]
    change _ = _ * ⟪V.val (B.mode i), V.val v⟫_ℝ
    rw [B.rep]

theorem estimates_of_directions (c : Chart Ω p) (hΩ : SmoothBounded Ω) (B : DirichletBasis Ω)
    (hJ : S.J = V.proj Ω)
    (hD : ∀ k, k ≠ c.i → ∃ D : Direction S, ∀ v, ∀ᵐ x ∂μ Ω,
      D.target v x = c.cutoff x * (V.grad v k x + partialD k c.g x * V.grad v c.i x))
    (w : List (Fin d)) :
    L2Controlled Ω B.ν (fun i => Weak.jet w (Weak.ofL2 (patch c hΩ.isOpen) (B.basis i))) := by
  have h : Poly B.ν (fun i => B.ν i ^ 2) := (Poly.param B.ν).sq
  have he (i : B.ι) : ∀ z, V.energy (B.mode i) z = B.ν i ^ 2 * V.mass (B.mode i) z := by
    intro z
    rw [B.weak, V.mass, B.rep]
  simp_rw [← B.rep]
  apply (Generated.all_jets (c := c) h.neg
    (fun i => Weak.ofL2_eigen (patch_subset c hΩ.isOpen) (he i)) w).controlled
    (patch_subset c hΩ.isOpen) hΩ.bounded
  intro w'
  obtain ⟨g, hg, eg⟩ := (modes_lift B hJ).tangential
    ((Poly.const B.ν 1).add h) hJ hΩ.isOpen hΩ.bounded hD w'
  exact ⟨g, hg.poly, eg⟩

end Kirchhoff.Domains.Regularity
