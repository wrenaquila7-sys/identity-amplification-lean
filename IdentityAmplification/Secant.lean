module

public import IdentityAmplification.Prep

@[expose] public section

noncomputable section
open Real
namespace IdAmp

variable {x θ κ : ℝ}

theorem secant_mono (hx : 0 < x) : StrictMono (fun θ => secant θ x) := by
  intro a b hab
  rcases lt_trichotomy x 1 with h|h|h
  · simp only [secant, ite_eq_right h.ne]
    exact div_lt_div_of_neg_of_lt (sub_neg.mpr h)
      (sub_lt_sub_right (rpow_lt_rpow_of_exponent_gt hx h hab) _)
  · simpa [secant, h]
  · simp only [secant, ite_eq_right h.ne']
    exact (div_lt_div_iff_of_pos_right (sub_pos.mpr h)).mpr
      (sub_lt_sub_right (rpow_lt_rpow_of_exponent_lt h hab) _)

@[simp] theorem secant_zero (x : ℝ) : secant 0 x = 0 := by simp [secant]
@[simp] theorem secant_one (x : ℝ) : secant 1 x = 1 := by
  by_cases h : x = 1
  · simp [secant, h]
  · simp [secant, h, sub_ne_zero.mpr h]

theorem secant_pos (hθ : 0 < θ) (hx : 0 < x) : 0 < secant θ x := by
  simpa using secant_mono hx hθ

theorem secant_lt_one (hθ : θ < 1) (hx : 0 < x) : secant θ x < 1 := by
  simpa using secant_mono hx hθ

theorem secant_eq (θ x : ℝ) : (x-1) * secant θ x = x ^ θ - 1 := by
  by_cases h : x = 1
  · simp [h]
  · rw [secant, ite_eq_right h, mul_div_cancel₀ _ (sub_ne_zero.mpr h)]

theorem secant_inv (θ : ℝ) (hx : 0 < x) :
    secant θ x⁻¹ = x ^ (1 - θ) * secant θ x := by
  by_cases h : x = 1
  · simp [h]
  have h1 : x⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using h)
  have hp := rpow_pos_of_pos hx θ
  apply mul_left_cancel₀ h1
  rw [secant_eq, inv_rpow hx.le, rpow_sub hx, rpow_one]
  rw [show x⁻¹ - 1 = -(x-1)/x by field_simp; ring]
  field_simp
  linear_combination secant_eq θ x

theorem secant_recip (hθ : 0 < θ) (hx : 0 < x) :
    secant θ⁻¹ (x ^ θ) = (secant θ x)⁻¹ := by
  by_cases h : x = 1
  · simp [h, secant]
  have hd := secant_pos hθ hx
  have h1 : x ^ θ - 1 ≠ 0 := by
    rw [← secant_eq]
    exact mul_ne_zero (sub_ne_zero.mpr h) hd.ne'
  apply mul_left_cancel₀ h1
  rw [secant_eq, ← rpow_mul hx.le, mul_inv_cancel₀ hθ.ne', rpow_one, ← secant_eq θ x,
    mul_inv_cancel_right₀ hd.ne']

theorem B_pos (hθ : 0 < θ) (hx : 0 < x) : 0 < B θ x := by
  have := secant_pos hθ hx
  unfold B
  positivity

theorem A_pos (hθ : 0 < θ) (hx : 0 < x) : 0 < A θ x := mul_pos hx (B_pos hθ hx)

theorem B_inv (hθ : 0 < θ) (hx : 0 < x) : B θ x⁻¹ = A θ x := by
  have hd := secant_pos hθ hx
  have hp := rpow_pos_of_pos hx θ
  unfold A B
  rw [secant_inv θ hx, rpow_sub hx, rpow_one]
  field_simp
  linear_combination secant_eq θ x

theorem A_inv (hθ : 0 < θ) (hx : 0 < x) : A θ x⁻¹ = B θ x := by
  rw [A, B_inv hθ hx, A, inv_mul_cancel_left₀ hx.ne']

theorem B_recip (hθ : 0 < θ) (hx : 0 < x) : B θ⁻¹ (x ^ θ) = 1 - A θ x := by
  have hd := secant_pos hθ hx
  have hp := rpow_pos_of_pos hx θ
  unfold A B
  rw [secant_recip hθ hx]
  field_simp
  linear_combination secant_eq θ x

theorem A_recip (hθ : 0 < θ) (hx : 0 < x) : A θ⁻¹ (x ^ θ) = 1 - B θ x := by
  have hd := secant_pos hθ hx
  rw [A, B_recip hθ hx, A, B]
  field_simp
  linear_combination -secant_eq θ x

theorem A_lt_one (hθ : 0 < θ) (hx : 0 < x) : A θ x < 1 := by
  have h := B_pos (inv_pos.mpr hθ) (rpow_pos_of_pos hx θ)
  rwa [B_recip hθ hx, sub_pos] at h

theorem B_lt_one (hθ : 0 < θ) (hx : 0 < x) : B θ x < 1 := by
  have h := A_pos (inv_pos.mpr hθ) (rpow_pos_of_pos hx θ)
  rwa [A_recip hθ hx, sub_pos] at h

theorem AB_lt_one (hθ : 0 < θ) (h : θ < 1) (hx : 0 < x) :
    A θ x + B θ x < 1 := by
  have hd := secant_pos hθ hx
  have h1 := secant_lt_one h hx
  unfold A B
  field_simp
  linarith

end IdAmp
