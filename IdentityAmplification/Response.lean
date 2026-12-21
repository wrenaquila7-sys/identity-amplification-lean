module

public import IdentityAmplification.Parts
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The stationarity equations for a globally maximizing pair. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexConjugate
namespace IdAmp
variable {n m : Type} [Fintype n] [Fintype m] {L : Form n m}
    {s t : ℝ} {x : n → ℝ} {y : m → ℝ}

omit [Fintype n] in
lemma real_mat_smul (r : ℝ) (U : Mat n) : r • U = (r : ℂ) • U := by
  ext i j
  simp [Complex.real_smul]

lemma PositiveForm.flip (hl : PositiveForm L) : PositiveForm L.flip where
  star U V := hl.star V U
  cs A B C D := (hl.cs C D A B).trans_eq (add_comm ..)

lemma Maximum.flip (hl : Maximum L s t x y) : Maximum L.flip t s y x where
  toPositiveForm := hl.toPositiveForm.flip
  sx := hl.ty
  ty := hl.sx
  orders := by rw [mul_comm]; exact hl.orders
  testX := hl.testY
  testY := hl.testX
  value := hl.value
  bound U V hU hV := (hl.bound V U hV hU).trans_eq (mul_comm ..)

lemma PositiveForm.im_zero (hl : PositiveForm L) {U : Mat n} {V : Mat m}
    (hU : U.IsHermitian) (hV : V.IsHermitian) : (L U V).im = 0 := by
  have e := hl.star U V
  rw [hU.eq,hV.eq] at e
  have h := congrArg Complex.im e
  simp only [Complex.conj_im] at h
  linarith

lemma Maximum.response_herm (hl : Maximum L s t x y) {U : Mat n} (hu : U.IsHermitian) :
    L U (D y) = mean (s-1) x U := by
  have hv := hl.toPositiveForm.im_zero hu (herm_D y)
  have hm : (mean (s-1) x U).im = 0 := by
    have e := mean_adj (s-1) x U
    rw [hu.eq] at e
    have h := congrArg Complex.im e
    simp only [Complex.conj_im] at h
    linarith
  refine Complex.ext ?_ (hv.trans hm.symm)
  let a := (L U (D y)).re
  let f := fun r : ℝ => testNorm s (D x + r • U) - (1+r*a)
  have hf : IsLocalMin f 0 := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ Filter.univ_mem
    intro r _
    have hb := hl.bound _ _ (herm_line x hu r) (herm_D y)
    rw [hl.testY.norm, mul_one, real_mat_smul r U, map_add, LinearMap.add_apply,
      hl.value, map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.add_re,
      Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hb
    change f 0 ≤ f r
    simp only [f, zero_smul, add_zero, hl.testX.norm, zero_mul, sub_self, sub_nonneg]
    exact hb
  have hd : HasDerivAt f ((mean (s-1) x U).re - a) 0 := by
    simpa only [one_mul] using! (testNorm_deriv hl.sx hl.testX hu).sub
      (((hasDerivAt_id' (0:ℝ)).mul_const a).const_add 1)
  exact (sub_eq_zero.mp (hd.deriv.symm.trans hf.deriv_eq_zero)).symm

lemma Maximum.response (hl : Maximum L s t x y) (U : Mat n) :
    L U (D y) = mean (s-1) x U := by
  conv_lhs => rw [← parts U]
  conv_rhs => rw [← parts U]
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hl.response_herm (herm_rp U), hl.response_herm (herm_ip U), mean_add, mean_smul]

lemma Maximum.response' (hl : Maximum L s t x y) (V : Mat m) :
    L (D x) V = mean (t-1) y V := hl.flip.response V

end IdAmp
