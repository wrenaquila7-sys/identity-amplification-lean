module

public import IdentityAmplification.Centering
public import IdentityAmplification.Square

@[expose] public section

noncomputable section
open Real
namespace IdAmp

variable {n : Type} {α s : ℝ} {x : n → ℝ}

lemma g_A (ha : 0 < α) {r : ℝ} (hr : 0 < r) :
    g (A α r) = 1 / (r * secant α r) := by
  have := secant_pos ha hr
  unfold g A B
  field_simp
  ring

lemma g_B (ha : 0 < α) {r : ℝ} (hr : 0 < r) :
    g (B α r) = r ^ α / secant α r := by
  have := secant_pos ha hr
  unfold g B
  field_simp
  linear_combination secant_eq α r

lemma HC (ha : 0 < α) (x : n → ℝ) (i j : n) :
    H α x i j * g (A α (nz x j / nz x i)) = C α x i j := by
  have hi := nz_pos x i
  have hj := nz_pos x j
  have hr := div_pos hj hi
  have := secant_pos ha hr
  rw [g_A ha hr, H, hess, C, rpow_sub_one hi.ne']
  field_simp

lemma HC' (ha : 0 < α) (x : n → ℝ) (i j : n) :
    H α x i j * g (B α (nz x j / nz x i)) = rev (C α x) i j := by
  rw [rev, ← HC ha, H_sym α x j i, ← inv_div, B_inv ha (div_pos (nz_pos x i) (nz_pos x j))]

lemma HE (ha : 0 < α) (x : n → ℝ) (i j : n) :
    H α x i j / ((nz x j / nz x i) ^ (1 - α) * secant α (nz x j / nz x i)) = E α x i j := by
  have hi := nz_pos x i
  have hj := nz_pos x j
  have := secant_pos ha (div_pos hj hi)
  rw [H, hess, E, div_rpow hj.le hi.le, rpow_sub hj 1 α, rpow_sub hi 1 α, rpow_one, rpow_one,
    rpow_sub_one hi.ne', rpow_sub_one hj.ne']
  field_simp

lemma HE' (ha : 0 < α) (x : n → ℝ) (i j : n) :
    H α x i j / secant α (nz x j / nz x i) = rev (E α x) i j := by
  have := secant_pos ha (div_pos (nz_pos x j) (nz_pos x i))
  unfold H hess rev E
  field_simp

lemma diagH (ha : 0 < α) (hx : ∀ i, 0 ≤ x i) (i : n) :
    H α x i i * x i = α * x i ^ α := by
  rcases (hx i).eq_or_lt with he|he
  · rw [← he,mul_zero,Real.zero_rpow ha.ne',mul_zero]
  rw [H,hess,nz_eq he,div_self he.ne',secant,rpow_sub_one he.ne']
  simp only [ite_true]
  field_simp

lemma diagC (ha : 0 < α) (hx : ∀ i, 0 ≤ x i) (i : n) :
    C α x i i * x i = 1 * x i ^ α := by
  rcases (hx i).eq_or_lt with he|he
  · rw [← he,mul_zero,Real.zero_rpow ha.ne',mul_zero]
  rw [C,nz_eq he, div_mul_cancel₀ _ he.ne', one_mul]

variable [Fintype n]
lemma proj_H (hs : 1 < s) (hx : Test s x) (U : Mat n) :
    wt (H (s-1) x) (project s x U) ≤ wt (H (s-1) x) U :=
  proj_le hs hx (H_pos (sub_pos.mpr hs) x) (diagH (sub_pos.mpr hs) hx.1) U

lemma proj_C (hs : 1 < s) (hx : Test s x) (U : Mat n) :
    wt (C (s-1) x) (project s x U) ≤ wt (C (s-1) x) U :=
  proj_le hs hx (C_pos x) (diagC (sub_pos.mpr hs) hx.1) U

lemma proj_revC (hs : 1 < s) (hx : Test s x) (U : Mat n) :
    wt (rev (C (s-1) x)) (project s x U) ≤ wt (rev (C (s-1) x)) U :=
  proj_le hs hx (w := rev (C (s-1) x)) (fun i j => C_pos x j i) (diagC (sub_pos.mpr hs) hx.1) U

end IdAmp
