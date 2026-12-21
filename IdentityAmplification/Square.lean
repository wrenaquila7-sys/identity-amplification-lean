module

public import IdentityAmplification.Secant

@[expose] public section

noncomputable section
namespace IdAmp

def K (θ x : ℝ) : ℝ := A θ x / (1 + A θ x - B θ x)
def R (θ x : ℝ) : ℝ := 8 * A θ x * B θ x / (1 - A θ x - B θ x)
def center (θ x : ℝ) : ℝ :=
  (1 - A θ x - B θ x) / (2 * (1 + A θ x - B θ x))

variable {x θ : ℝ}

theorem K_pos (hθ : 0 < θ) (hx : 0 < x) : 0 < K θ x :=
  div_pos (A_pos hθ hx) (by linarith [A_pos hθ hx, B_lt_one hθ hx])

theorem K_lt_one (hθ : 0 < θ) (hx : 0 < x) : K θ x < 1 := by
  have ha := A_pos hθ hx
  have hb := B_lt_one hθ hx
  exact (div_lt_one (by linarith)).mpr (by linarith)

theorem center_pos (hθ : 0 < θ) (h : θ < 1) (hx : 0 < x) : 0 < center θ x :=
  div_pos (by linarith [AB_lt_one hθ h hx]) (by linarith [A_pos hθ hx, B_lt_one hθ hx])

theorem R_pos (hθ : 0 < θ) (h : θ < 1) (hx : 0 < x) : 0 < R θ x :=
  div_pos (mul_pos (mul_pos (by norm_num) (A_pos hθ hx)) (B_pos hθ hx))
    (by linarith [AB_lt_one hθ h hx])

theorem g_K_inv (hθ : 0 < θ) (hx : 0 < x) : g (K θ x⁻¹) = 1 / secant θ x := by
  have hd := secant_pos hθ hx
  rw [g, K, A_inv hθ hx, B_inv hθ hx, A, B]
  field_simp
  ring

theorem g_K (hθ : 0 < θ) (hx : 0 < x) :
    g (K θ x) = 1 / (x ^ (1-θ) * secant θ x) := by
  simpa only [inv_inv, secant_inv θ hx] using g_K_inv hθ (inv_pos.mpr hx)

theorem K_recip (hθ : 0 < θ) (hx : 0 < x) :
    K θ⁻¹ (x ^ θ) = 1 - K θ x := by
  rw [K, K, A_recip hθ hx, B_recip hθ hx]
  rw [show 1 + (1 - B θ x) - (1 - A θ x) = 1 + A θ x - B θ x by ring]
  have : 0 < 1 + A θ x - B θ x := by linarith [A_pos hθ hx, B_lt_one hθ hx]
  field_simp
  ring

theorem K_one (hx : 0 < x) : 4 * K 1 x = 1 + A 1 x + B 1 x := by
  have hn : 0 < 1 + A 1 x - B 1 x := by
    linarith [A_pos one_pos hx, B_lt_one one_pos hx]
  have h : A 1 x + B 1 x = 1 := by
    simp only [A,B,secant_one]
    field_simp
    ring
  unfold K
  field_simp
  rw [show B 1 x = 1 - A 1 x by linarith]
  ring

theorem K_strict (hθ : 0 < θ) (h : θ < 1) (hx : 0 < x) :
    4 * K θ x < 1 + A θ x + B θ x := by
  have hab := AB_lt_one hθ h hx
  have ha := A_pos hθ hx
  have hb := B_pos hθ hx
  have hd : 0 < 1 + A θ x - B θ x := by linarith
  unfold K
  field_simp
  nlinarith only [mul_pos (show 0 < 1 - A θ x - B θ x by linarith)
    (show 0 < 1 - A θ x + B θ x by linarith)]

theorem square_identity (hθ : 0 < θ) (h : θ < 1) (hx : 0 < x) (p z : ℝ) :
    A θ x * (p + 2*z)^2 + B θ x * (p - 2*z)^2 + (p - 2*z)^2 + 2*R θ x*z^2 =
    4*K θ x*p^2 + (4*(1 + A θ x + B θ x) + 2*R θ x) * (z - center θ x * p)^2 := by
  have hd : 0 < 1 + A θ x - B θ x := by linarith [A_pos hθ hx, B_lt_one hθ hx]
  have he : 0 < 1 - A θ x - B θ x := by linarith [AB_lt_one hθ h hx]
  unfold K R center
  generalize A θ x = a, B θ x = b at *
  field_simp
  ring

end IdAmp
