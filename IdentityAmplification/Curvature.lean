module

public import IdentityAmplification.Response
public import IdentityAmplification.Variation

/-! Comparison of second variations and its extension to all complex
centered directions. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical
namespace IdAmp

variable {n m : Type} [Fintype n] [Fintype m] {L : Form n m}
    {s t : ℝ} {x : n → ℝ} {y : m → ℝ} {U : Mat n} {V : Mat m}

lemma Maximum.hess_herm (hl : Maximum L s t x y) (hu : Active x U) (hv : Active y V)
    (hU : U.IsHermitian) (hV : V.IsHermitian) (cx : mean (s-1) x U = 0)
    (cy : mean (t-1) y V = 0) :
    2 * (L U V).re ≤ wt (H (s-1) x) U + wt (H (t-1) y) V := by
  have hu' := second_variation hl.sx hl.testX hu hU cx
  have hv' := second_variation hl.ty hl.testY hv hV cy
  have ht := hu'.mul hv'
  simp only [one_mul, mul_one] at ht
  have he : Expands (fun r : ℝ => (L (D x + r • U) (D y + r • V)).re) 1 (L U V).re := by
    refine ⟨fun _ => (L U V).re, continuousAt_const, rfl, fun r => ?_⟩
    simp only [real_mat_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hl.value, hl.response U, hl.response' V, cx,cy, zero_add, add_zero,
      mul_zero, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.one_re]
    ring
  have h := he.mono ht (fun r => hl.bound _ _ (herm_line x hU r) (herm_line y hV r))
  linarith

lemma PositiveForm.split_re (hl : PositiveForm L) (U : Mat n) (V : Mat m) :
    (L U V).re = (L (rp U) (rp V)).re - (L (ip U) (ip V)).re := by
  conv_lhs => rw [← parts U, ← parts V]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Complex.add_re, Complex.add_im, Complex.I_mul_re, Complex.I_mul_im,
    hl.im_zero (herm_rp U) (herm_ip V), hl.im_zero (herm_ip U) (herm_rp V)]
  ring

lemma Maximum.curvature (hl : Maximum L s t x y) (hu : Active x U) (hv : Active y V)
    (cx : mean (s-1) x U = 0) (cy : mean (t-1) y V = 0) :
    2 * (L U V).re ≤ wt (H (s-1) x) U + wt (H (t-1) y) V := by
  have hr := hl.hess_herm (U := rp U) (V := rp V) ((hu.add hu.adj).smul _) ((hv.add hv.adj).smul _)
    (herm_rp U) (herm_rp V) (mean_rp cx) (mean_rp cy)
  have hi : Active y (-(ip V)) := by simpa using
    (show Active y (ip V) from (hv.sub hv.adj).smul _).smul (-1)
  have hn : mean (t-1) y (-ip V) = 0 := by simpa [mean_ip cy] using
    (mean_smul (t-1) y (ip V) (-1))
  have ht := hl.hess_herm (U := ip U) ((hu.sub hu.adj).smul _) hi (herm_ip U) (herm_ip V).neg (mean_ip cx) hn
  rw [map_neg, Complex.neg_re, show wt (H (t-1) y) (-ip V) = wt (H (t-1) y) (ip V) by
    simp [wt]] at ht
  rw [hl.toPositiveForm.split_re]
  linarith only [hr,ht,wt_parts (s-1) x U, wt_parts (t-1) y V]

end IdAmp
