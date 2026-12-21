module

public import IdentityAmplification.Response

/-! The two bounds from positivity. A partial inverse is enough on
the support. -/

@[expose] public section

noncomputable section
open Matrix Real
open scoped Classical ComplexConjugate
namespace IdAmp

variable {n m : Type} [Fintype n] [Fintype m] {L : Form n m}
    {s t : ℝ} {x : n → ℝ} {y : m → ℝ} {U : Mat n} {V : Mat m}

def rootD (x : n → ℝ) : Mat n := D (fun i => √(x i))
def divideD (x : n → ℝ) (U : Mat n) := U * D (fun i => (√(x i))⁻¹)

lemma rootD_sq (hx : ∀ i, 0 ≤ x i) : rootD x * (rootD x)ᴴ = D x := by
  rw [rootD, (herm_D _).eq, D, diagonal_mul_diagonal, D]
  congr 1
  ext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hx i)]

lemma divideD_mul (hu : Active x U) : divideD x U * (rootD x)ᴴ = U := by
  rw [rootD, (herm_D _).eq]
  ext i j
  rw [mul_D, divideD, mul_D]
  by_cases h : U i j = 0
  · simp [h]
  have hs := (Real.sqrt_pos.mpr (hu i j h).2).ne'
  rw [Complex.ofReal_inv, mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs), mul_one]

lemma row_norm (U : Mat n) (i : n) : ((U * Uᴴ) i i).re = ∑ j, ‖U i j‖^2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma mean_sq (α : ℝ) (hu : Active x U) :
    (mean α x (divideD x U * (divideD x U)ᴴ)).re = wt (C α x) U := by
  rw [mean_re]
  apply Finset.sum_congr rfl
  intro i _
  rw [row_norm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [divideD, mul_D, norm_mul]
  by_cases h : U i j = 0
  · simp [h]
  obtain ⟨hi,hj⟩ := hu i j h
  rw [C,nz_eq hi,nz_eq hj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),mul_pow,inv_pow,Real.sq_sqrt hj.le]
  ring

lemma Maximum.square_bound (hl : Maximum L s t x y) (hu : Active x U) (hv : Active y V) :
    2 * (L U V).re ≤ wt (C (s-1) x) U + wt (C (t-1) y) V := by
  have h := hl.cs (divideD x U) (rootD x) (divideD y V) (rootD y)
  rwa [divideD_mul hu, divideD_mul hv, rootD_sq hl.testX.1, rootD_sq hl.testY.1, hl.response,
    hl.response', mean_sq _ hu, mean_sq _ hv] at h

lemma Maximum.square_bound' (hl : Maximum L s t x y) (hu : Active x U) (hv : Active y V) :
    2 * (L U V).re ≤ wt (rev (C (s-1) x)) U + wt (rev (C (t-1) y)) V := by
  simpa only [wt_adj, hl.star, Complex.conj_re] using hl.square_bound hu.adj hv.adj

end IdAmp
