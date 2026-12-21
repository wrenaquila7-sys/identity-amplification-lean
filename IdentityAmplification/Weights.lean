module

public import IdentityAmplification.TracePower

/-! Entry weights in an eigenbasis. The arbitrary replacement 1 at
a zero eigenvalue is only used for masked directions. -/

@[expose] public section

noncomputable section
open Matrix Real
open scoped Classical ComplexConjugate
namespace IdAmp
variable {n : Type} {x : n → ℝ} {Z : Mat n}

def nz (x : n → ℝ) (i : n) : ℝ := if 0 < x i then x i else 1
def Active (x : n → ℝ) (Z : Mat n) : Prop :=
  ∀ i j, Z i j ≠ 0 → 0 < x i ∧ 0 < x j

lemma nz_pos (x : n → ℝ) (i : n) : 0 < nz x i := by unfold nz; split <;> positivity
lemma nz_eq {i : n} (hi : 0 < x i) : nz x i = x i := by simp [nz,hi]
lemma Active.adj (hz : Active x Z) : Active x Zᴴ := by
  intro i j h
  exact (hz j i (by simpa using h)).symm

def H (α : ℝ) (x : n → ℝ) (i j : n) : ℝ := hess α (nz x i) (nz x j)
def C (α : ℝ) (x : n → ℝ) (i j : n) : ℝ := nz x i ^ α / nz x j
def E (α : ℝ) (x : n → ℝ) (_ j : n) : ℝ := nz x j ^ (α-1)
def rev (w : n → n → ℝ) (i j : n) := w j i

lemma H_pos {α : ℝ} (ha : 0 < α) (x : n → ℝ) (i j : n) : 0 < H α x i j :=
  mul_pos (rpow_pos_of_pos (nz_pos x i) _) (secant_pos ha (div_pos (nz_pos x j) (nz_pos x i)))
lemma C_pos {α : ℝ} (x : n → ℝ) (i j : n) : 0 < C α x i j :=
  div_pos (rpow_pos_of_pos (nz_pos x i) _) (nz_pos x j)
lemma H_sym (α : ℝ) (x : n → ℝ) (i j : n) : H α x i j = H α x j i :=
  hess_sym _ (nz_pos x i) (nz_pos x j)

variable [Fintype n]

def wt (w : n → n → ℝ) (Z : Mat n) : ℝ :=
  ∑ i, ∑ j, w i j * ‖Z i j‖^2

lemma wt_adj (w : n → n → ℝ) (Z : Mat n) : wt w Zᴴ = wt (rev w) Z := by
  unfold wt
  rw [Finset.sum_comm]
  simp [rev]

lemma sandwich_re (hz : Z.IsHermitian) (x : n → ℝ) (i : n) :
    ((Z * D x * Z) i i).re = ∑ j, x j * ‖Z i j‖^2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_D, show Z j i = conj (Z i j) from (hz.apply j i).symm,
    mul_right_comm, Complex.mul_conj]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.normSq_eq_norm_sq, mul_comm]

lemma second_sum (s : ℝ) (ha : Active x Z) (hz : Z.IsHermitian) :
    2 * wt (fun i j => second s (x i) (x j)) Z = s * wt (H (s-1) x) Z := by
  have swap : wt (fun i j => second s (x j) (x i)) Z =
      wt (fun i j => second s (x i) (x j)) Z := by
    simpa only [hz.eq] using!
      (wt_adj (fun i j => second s (x i) (x j)) Z).symm
  rw [two_mul]
  conv_lhs => lhs; rw [← swap]
  unfold wt
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : Z i j = 0
  · simp [h]
  have hp := ha i j h
  rw [← add_mul, add_comm, second_swap s hp.1 hp.2, H, nz_eq hp.1, nz_eq hp.2, mul_assoc]

end IdAmp
