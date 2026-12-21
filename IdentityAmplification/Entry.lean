module

public import IdentityAmplification.Spectral
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.Calculus.DSlope

/-! Exact first and second divided differences along a Hermitian line.
The anchor a is the unperturbed eigenvalue of the selected row. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace IdAmp

variable {n : Type} [Fintype n] {Y Z : Mat n}

lemma cfc_split (hY : Y.IsHermitian) (f : ℝ → ℝ) (a : ℝ) :
    cfc f Y - f a • (1 : Mat n) = (Y - a • (1 : Mat n)) * cfc (dslope f a) Y := by
  have hc (g : ℝ → ℝ) := (Matrix.finite_real_spectrum (A := Y)).continuousOn g
  have e : (fun x => (x-a)*dslope f a x) = fun x => f x - f a :=
    funext fun x => sub_smul_dslope f a x
  have h := congrArg (fun g : ℝ → ℝ => cfc g Y) e
  rw [cfc_mul _ _ _ (hc _) (hc _), cfc_sub _ _ _ (hc _) (hc _), cfc_id' ℝ Y hY.isSelfAdjoint,
    cfc_const _ _ hY.isSelfAdjoint, cfc_sub _ _ _ (hc _) (hc _), cfc_const _ _ hY.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
  exact h.symm

lemma cfc_rsplit (hY : Y.IsHermitian) (f : ℝ → ℝ) (a : ℝ) :
    cfc f Y - f a • (1 : Mat n) = cfc (dslope f a) Y * (Y - a • (1 : Mat n)) := by
  rw [cfc_split hY]
  have h := cfc_commute_cfc (fun x : ℝ => x) (dslope f a) Y
  rw [cfc_id' ℝ Y hY.isSelfAdjoint] at h
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, h.eq]

omit [Fintype n] in
lemma herm_line (x : n → ℝ) (hz : Z.IsHermitian) (t : ℝ) :
    (D x + t • Z).IsHermitian :=
  (herm_D x).add (hz.smul (by simp [IsSelfAdjoint]))

lemma cfc_line_cont (x : n → ℝ) (hz : Z.IsHermitian) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t : ℝ => cfc f (D x + t • Z)) :=
  Continuous.cfc_of_mem_nhdsSet f (s := Set.univ) Filter.univ_mem
    (by fun_prop) (fun t => (herm_line x hz t).isSelfAdjoint) hf.continuousOn

lemma left_line (x : n → ℝ) (Z W : Mat n) (t : ℝ) (i j : n) :
    ((D x + t • Z - x i • (1 : Mat n)) * W) i j = (t : ℂ) * (Z * W) i j := by
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul,
    Matrix.sub_apply, Matrix.add_apply, D, diagonal_mul, Matrix.smul_apply, Matrix.smul_apply,
    Complex.real_smul, Complex.real_smul]
  ring

lemma right_line (x : n → ℝ) (Z W : Mat n) (t : ℝ) (i j : n) :
    (W * (D x + t • Z - x j • (1 : Mat n))) i j = (t : ℂ) * (W * Z) i j := by
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one,
    Matrix.sub_apply, Matrix.add_apply, D, mul_diagonal, Matrix.smul_apply, Matrix.smul_apply,
    Complex.real_smul, Complex.real_smul]
  ring

lemma entry_first (x : n → ℝ) (hz : Z.IsHermitian) (f : ℝ → ℝ) (t : ℝ) (i : n) :
    (cfc f (D x + t • Z) i i).re =
    f (x i) + t * ((Z * cfc (dslope f (x i)) (D x + t • Z)) i i).re := by
  have e := congrArg (fun M => (M i i).re) (cfc_split (herm_line x hz t) f (x i))
  simp only [left_line, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul,
    mul_one, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at e
  linarith

lemma entry_second (x : n → ℝ) (hz : Z.IsHermitian) (f : ℝ → ℝ) (t : ℝ) (i : n) :
    (cfc f (D x + t • Z) i i).re =
    f (x i) + t * (deriv f (x i) * (Z i i).re) +
    t^2 * ((Z * cfc (dslope (dslope f (x i)) (x i)) (D x + t • Z) * Z) i i).re := by
  have e := congrArg (fun M => ((Z * M) i i).re)
    (cfc_rsplit (herm_line x hz t) (dslope f (x i)) (x i))
  rw [Matrix.mul_sub, Matrix.mul_smul, mul_one, ← Matrix.mul_assoc, right_line, dslope_same,
    Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, Complex.sub_re,
    Complex.mul_re, Complex.mul_re] at e
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at e
  rw [entry_first x hz]
  linear_combination t * e

end IdAmp
