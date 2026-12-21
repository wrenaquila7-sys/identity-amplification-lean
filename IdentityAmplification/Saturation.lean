module

public import IdentityAmplification.Additive

/-! An intertwiner gives equality in the two weighted squares. -/

@[expose] public section

noncomputable section
open Matrix Real
open scoped Classical ComplexConjugate
namespace IdAmp
variable {n m : Type} [Fintype n] [Fintype m] {L : Form n m}
    {s t : ℝ} {x : n → ℝ} {y : m → ℝ} {P : Mat n} {Q : Mat m}

lemma norm_right (α : ℝ) (hx : ∀ i, 0 ≤ x i) (P : Mat n) :
    wt (rev (E α x)) (D x * P) = (mean α x (D x * P * Pᴴ)).re := by
  rw [mean_re, Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    row_norm, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [D_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx i), mul_pow]
  rcases (hx i).eq_or_lt with he|he
  · rw [← he]
    ring
  rw [rev, E, nz_eq he, rpow_sub_one he.ne']
  field_simp

lemma norm_left (α : ℝ) (hx : ∀ i, 0 ≤ x i) (P : Mat n) :
    wt (E α x) (P * D x) = (mean α x (Pᴴ * (P * D x))).re := by
  have e := norm_right α hx Pᴴ
  rw [← wt_adj, conjTranspose_mul, (herm_D _).eq, conjTranspose_conjTranspose] at e
  rw [e, ← Complex.conj_re (mean α x (Pᴴ * (P * D x))), ← mean_adj,
    conjTranspose_mul, conjTranspose_mul, (herm_D _).eq, conjTranspose_conjTranspose]

def Intertwines (L : Form n m) (P : Mat n) (Q : Mat m) : Prop :=
  ∀ U V, L (P * U) V = L U (V * Q)

lemma Intertwines.shift (h : Intertwines L P Q) (a : ℂ) :
    Intertwines L (P - a • 1) (Q - a • 1) := by
  intro U V
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, h U V]

lemma Maximum.saturated (hl : Maximum L s t x y) (h : Intertwines L P Q)
    (h' : Intertwines L Pᴴ Qᴴ)
    (hu : Active x (P * D x)) (hv : Active y (D y * Qᴴ))
    (cx : mean (s-1) x (P * D x) = 0) (cy : mean (t-1) y (D y * Qᴴ) = 0) :
    P * D x = 0 ∧ D y * Qᴴ = 0 := by
  by_contra hn
  have hne : P * D x ≠ 0 ∨ D y * Qᴴ ≠ 0 := not_and_or.mp hn
  have ht := hl.additive _ _ hu hv cx cy hne
  rw [norm_left _ hl.testX.1, norm_right _ hl.testY.1] at ht
  have e₁ : L (P * D x) (D y * Qᴴ) = mean (s-1) x (Pᴴ * (P * D x)) := by
    rw [← h', hl.response]
  have e₂ : L (P * D x) (D y * Qᴴ) = mean (t-1) y (D y * Qᴴ * Qᴴᴴ) := by
    rw [h,hl.response',conjTranspose_conjTranspose]
  rw [← e₁, ← e₂] at ht
  linarith

end IdAmp
