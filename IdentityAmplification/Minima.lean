module

public import IdentityAmplification.Row
public import IdentityAmplification.StrictR

/-! Lift the scalar square completion to arbitrary finite diagonal metrics. -/

@[expose] public section

noncomputable section
namespace IdAmp
variable {I : Type} [Fintype I] {α : ℝ} {h u : I → ℝ}

def cost (h u : I → ℝ) (α : ℝ) (p z : I → ℝ) : ℝ :=
  quad (h * (A α ∘ u)) (p + 2 • z) +
  quad (h * (B α ∘ u)) (p - 2 • z) +
  quad h (p - 2 • z) +
  2 * quad (h * (R α ∘ u)) z

lemma cost_eq (ha : 0 < α) (ha' : α < 1) (hu : ∀ i, 0 < u i) (h p z : I → ℝ) :
    cost h u α p z = 4 * quad (h * (K α ∘ u)) p +
    quad (fun i => h i * (4*(1 + A α (u i) + B α (u i)) + 2*R α (u i)))
      (z - (center α ∘ u) * p) := by
  simp only [cost, quad, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply,
    two_smul]
  linear_combination h i * square_identity ha ha' (hu i) (p i) (z i)

lemma cost_ge (ha : 0 < α) (ha' : α < 1) (hu : ∀ i, 0 < u i) (hh : ∀ i, 0 < h i)
    (p z : I → ℝ) : 4 * quad (h * (K α ∘ u)) p ≤ cost h u α p z := by
  rw [cost_eq ha ha' hu]
  apply le_add_of_nonneg_right
  refine quad_nonneg (fun i => ?_) _
  have := hh i
  have := A_pos ha (hu i)
  have := B_pos ha (hu i)
  have := R_pos ha ha' (hu i)
  positivity

lemma cost_min (ha : 0 < α) (ha' : α < 1) (hu : ∀ i, 0 < u i) (h p : I → ℝ) :
    cost h u α p ((center α ∘ u) * p) = 4 * quad (h * (K α ∘ u)) p := by
  rw [cost_eq ha ha' hu, sub_self, quad_zero, add_zero]

omit [Fintype I] in
lemma center_ne (ha : 0 < α) (ha' : α < 1) (hu : ∀ i, 0 < u i)
    {p : I → ℝ} (hp : p ≠ 0) : (center α ∘ u) * p ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  exact Function.ne_iff.mpr ⟨i, mul_ne_zero (center_pos ha ha' (hu i)).ne' hi⟩

lemma quad_compl (h a p : I → ℝ) : quad (h * (1-a)) p = quad h p - quad (h*a) p := by
  simp [quad, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma scalar_sum (h a b c p : I → ℝ) :
    quad (fun i => h i * (1 + a i + b i - 4 * c i)) p =
    quad h p + quad (h*a) p + quad (h*b) p - 4 * quad (h*c) p := by
  simp only [quad, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.mul_apply]; ring

lemma avg_K (ha : 0 < α) (ha' : α ≤ 1) (hu : ∀ i, 0 < u i) (hh : ∀ i, 0 < h i)
    (p : I → ℝ) :
    4 * quad (h * (K α ∘ u)) p ≤ quad h p + quad (h * (A α ∘ u)) p +
      quad (h * (B α ∘ u)) p := by
  rw [← sub_nonneg, ← scalar_sum]
  refine quad_nonneg (fun i => mul_nonneg (hh i).le (sub_nonneg.mpr ?_)) _
  rcases ha'.eq_or_lt with h|h
  · subst α
    exact (K_one (hu i)).le
  · exact (K_strict ha h (hu i)).le

lemma avg_K_strict (ha : 0 < α) (ha' : α < 1) (hu : ∀ i, 0 < u i) (hh : ∀ i, 0 < h i)
    {p : I → ℝ} (hp : p ≠ 0) :
    4 * quad (h * (K α ∘ u)) p < quad h p + quad (h * (A α ∘ u)) p +
      quad (h * (B α ∘ u)) p := by
  rw [← sub_pos, ← scalar_sum]
  exact quad_pos (fun i => mul_pos (hh i) (sub_pos.mpr (K_strict ha ha' (hu i)))) hp

end IdAmp
