module

public import IdentityAmplification.Entry
public import IdentityAmplification.Expansion

/-! First variation of the Schatten norm at a diagonal nonnegative
unit test, allowing singular tests. -/

@[expose] public section

noncomputable section
open Matrix Real Filter
open scoped Classical
namespace IdAmp

variable {n : Type} [Fintype n] {x : n → ℝ} {Z : Mat n} {s : ℝ}

lemma mul_D {m : Type} (Z : Matrix m n ℂ) (x : n → ℝ) (i j) :
    (Z * D x) i j = Z i j * x j := Matrix.mul_diagonal _ _ _ _

lemma D_mul {m : Type} (x : n → ℝ) (Z : Matrix n m ℂ) (i j) :
    (D x * Z) i j = x i * Z i j := Matrix.diagonal_mul _ _ _ _

def trPower (s : ℝ) (X : Mat n) := (cfc (absPow s) X).trace.re

def testNorm (s : ℝ) (X : Mat n) := trPower s X ^ s⁻¹

def mass (s : ℝ) (x : n → ℝ) : ℝ := ∑ i, x i ^ s

def mean (α : ℝ) (x : n → ℝ) (Z : Mat n) : ℂ := ∑ i, (x i ^ α : ℝ) * Z i i

def Test (s : ℝ) (x : n → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ mass s x = 1

lemma trace_re_sum (Z : Mat n) : Z.trace.re = ∑ i, (Z i i).re := by
  simp [Matrix.trace, Complex.re_sum]

lemma mean_re (α : ℝ) (x : n → ℝ) (Z : Mat n) :
    (mean α x Z).re = ∑ i, x i ^ α * (Z i i).re := by
  simp [mean, Complex.re_sum, Complex.mul_re]

lemma trPower_D (s : ℝ) (hx : ∀ i, 0 ≤ x i) : trPower s (D x) = mass s x := by
  rw [trPower, cfc_D]
  simp [D, trace_diagonal, Complex.re_sum, absPow, mass, abs_of_nonneg (hx _)]

lemma Test.norm (hx : Test s x) : testNorm s (D x) = 1 := by
  rw [testNorm, trPower_D _ hx.1, hx.2, Real.one_rpow]

lemma trPower_rot {U : Mat n} (hU : Uni U) (s : ℝ) (x : n → ℝ) :
    trPower s (rot U (D x)) = ∑ i, absPow s (x i) := by
  rw [trPower, cfc_rot hU, hU.trace, D, trace_diagonal]
  simp [Complex.re_sum]

lemma entry_deriv (hs : 1 < s) (hx : ∀ i, 0 ≤ x i) (hz : Z.IsHermitian) (i : n) :
    HasDerivAt (fun t : ℝ => (cfc (absPow s) (D x + t • Z) i i).re)
      (s * (x i ^ (s-1) * (Z i i).re)) 0 := by
  have hd := absPow_deriv hs (hx i)
  have hc := cfc_line_cont x hz (dslope_cont (absPow_cont (by linarith : 0 < s)) hd.differentiableAt)
  have hv : Continuous (fun t : ℝ => ((Z * cfc (dslope (absPow s) (x i)) (D x + t • Z)) i i).re) :=
    Complex.continuous_re.comp ((continuous_const.matrix_mul hc).matrix_elem i i)
  have he := hasDeriv_of_linear hv.continuousAt (fun t => entry_first x hz (absPow s) t i)
  rw [zero_smul, add_zero, cfc_D, mul_D, Function.comp_apply, dslope_same,
    hd.deriv] at he
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    mul_assoc, mul_comm, mul_left_comm] using he

lemma trPower_deriv (hs : 1 < s) (hx : ∀ i, 0 ≤ x i) (hz : Z.IsHermitian) :
    HasDerivAt (fun t : ℝ => trPower s (D x + t • Z)) (s * (mean (s-1) x Z).re) 0 := by
  simp only [trPower, trace_re_sum, mean_re, Finset.mul_sum]
  exact HasDerivAt.fun_sum fun i _ => entry_deriv hs hx hz i

lemma testNorm_deriv (hs : 1 < s) (hx : Test s x) (hz : Z.IsHermitian) :
    HasDerivAt (fun t : ℝ => testNorm s (D x + t • Z)) (mean (s-1) x Z).re 0 := by
  have he : trPower s (D x + (0:ℝ) • Z) = 1 := by
    rw [zero_smul, add_zero, trPower_D _ hx.1, hx.2]
  have hd := (trPower_deriv hs hx.1 hz).rpow_const (p := s⁻¹) (Or.inl (by rw [he]; exact one_ne_zero))
  rw [he, one_rpow, mul_one, mul_right_comm, mul_inv_cancel₀ (by linarith : s ≠ 0), one_mul] at hd
  exact hd

end IdAmp
