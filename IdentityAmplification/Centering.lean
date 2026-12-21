module

public import IdentityAmplification.Parts

/-! The same projection works in all three metrics. At inactive
indices we simply discard the entry. -/

@[expose] public section

noncomputable section
open Matrix Real
open scoped Classical ComplexConjugate
namespace IdAmp
variable {n : Type} [Fintype n] {s : ℝ} {x : n → ℝ} {U : Mat n}

def mask (x : n → ℝ) (U : Mat n) : Mat n :=
  of fun i j => if 0 < x i ∧ 0 < x j then U i j else 0

omit [Fintype n] in
lemma mask_active (x : n → ℝ) (U : Mat n) : Active x (mask x U) := by
  intro i j hij
  by_contra h
  simp [mask,h] at hij

omit [Fintype n] in
lemma Active.mask_eq (hu : Active x U) : mask x U = U := by
  ext i j
  by_cases he : U i j = 0
  · simp [mask,he]
  · simp [mask,hu i j he]

lemma mean_D (s : ℝ) (hs : 1 < s) (hx : ∀ i, 0 ≤ x i) :
    mean (s-1) x (D x) = (mass s x : ℂ) := by
  rw [mean, mass, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [D,diagonal_apply_eq, ← Complex.ofReal_mul]
  congr 1
  rw [← Real.rpow_add_one' (hx i) (by linarith : s - 1 + 1 ≠ 0), sub_add_cancel]

def project (s : ℝ) (x : n → ℝ) : Mat n →ₗ[ℂ] Mat n where
  toFun U := mask x U - mean (s-1) x (mask x U) • D x
  map_add' U V := by
    have h : mask x (U+V) = mask x U + mask x V := by
      ext i j
      simp [mask]
      split <;> simp
    rw [h, mean_add, add_smul]
    abel
  map_smul' c U := by
    have h : mask x (c • U) = c • mask x U := by
      ext i j
      simp [mask]
    rw [h, mean_smul, mul_smul, smul_sub]; rfl

lemma proj_active (hx : Test s x) (U : Mat n) : Active x (project s x U) :=
  (mask_active x U).sub ((active_D hx.1).smul _)

lemma proj_mean (hs : 1 < s) (hx : Test s x) (U : Mat n) :
    mean (s-1) x (project s x U) = 0 := by
  simp [project, mean_sub, mean_smul, mean_D s hs hx.1, hx.2]

lemma proj_eq (hu : Active x U) (h : mean (s-1) x U = 0) : project s x U = U := by
  simp [project, hu.mask_eq,h]

lemma wt_nonneg {w : n → n → ℝ} (hw : ∀ i j, 0 ≤ w i j) (U : Mat n) : 0 ≤ wt w U :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _)

lemma wt_mask {w : n → n → ℝ} (hw : ∀ i j, 0 ≤ w i j) (x : n → ℝ) (U : Mat n) :
    wt w (mask x U) ≤ wt w U := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [mask, Matrix.of_apply]
  split
  · exact le_rfl
  · simpa using mul_nonneg (hw i j) (sq_nonneg ‖U i j‖)

private lemma plus_sq (a b : ℂ) :
    ‖a+b‖^2 = ‖a‖^2 + ‖b‖^2 + 2*(conj b * a).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma pythagoras {w : n → n → ℝ} {α k : ℝ}
    (hd : ∀ i, w i i * x i = k * (x i ^ α)) (hu : mean α x U = 0) (c : ℂ) :
    wt w (U + c • D x) = wt w U + wt w (c • D x) := by
  have hm : 2*k*(conj c * mean α x U).re = 0 := by simp [hu]
  rw [← add_zero (wt w U + _), ← hm]
  simp only [wt, mean, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.add_apply, plus_sq, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.smul_apply, smul_eq_mul, D, diagonal_apply_eq, map_mul,
      Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul]
    linear_combination (2*((conj c).re * (U i i).re - (conj c).im * (U i i).im)) * hd i
  · intro j _ hj
    simp [D, hj.symm]
  · simp

lemma proj_le (hs : 1 < s) (hx : Test s x) {w : n → n → ℝ} (hw : ∀ i j, 0 < w i j)
    {k : ℝ} (hd : ∀ i, w i i * x i = k * (x i ^ (s-1))) (U : Mat n) :
    wt w (project s x U) ≤ wt w U := by
  have hp := pythagoras hd (proj_mean hs hx U) (mean (s-1) x (mask x U))
  have he : project s x U + mean (s-1) x (mask x U) • D x = mask x U := sub_add_cancel .. 
  rw [he] at hp
  refine le_trans ?_ (wt_mask (fun i j => (hw i j).le) x U)
  rw [hp]
  exact le_add_of_nonneg_right (wt_nonneg (fun i j => (hw i j).le) _)

end IdAmp
