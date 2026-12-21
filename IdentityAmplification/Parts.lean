module

public import IdentityAmplification.PairStatement

/-! Real and imaginary Hermitian parts. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexConjugate Classical
namespace IdAmp
variable {n m : Type} {x : n → ℝ} {U V : Mat n} {α : ℝ}

lemma Active.add (h : Active x U) (k : Active x V) : Active x (U+V) := by
  intro i j hij
  by_cases hu : U i j = 0
  · exact k i j (by simpa [hu] using hij)
  · exact h i j hu

lemma Active.smul (h : Active x U) (c : ℂ) : Active x (c • U) :=
  fun i j hij => h i j (fun he => hij (by simp [he]))

lemma Active.sub (h : Active x U) (k : Active x V) : Active x (U-V) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

lemma active_D (hx : ∀ i, 0 ≤ x i) : Active x (D x) := by
  intro i j h
  by_cases e : i = j
  · subst j
    have hp := lt_of_le_of_ne (hx i) (by intro he; simp [D, ← he] at h)
    exact ⟨hp,hp⟩
  · simp [D,e] at h

def rp (U : Mat n) : Mat n := (1/2 : ℂ) • (U+Uᴴ)
def ip (U : Mat n) : Mat n := (-Complex.I/2) • (U-Uᴴ)

lemma herm_rp (U : Mat n) : (rp U).IsHermitian := by
  simp [rp, IsHermitian, add_comm]

lemma herm_ip (U : Mat n) : (ip U).IsHermitian := by
  simp only [ip, IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
    star_div₀, star_neg, star_ofNat, Complex.star_def, Complex.conj_I, neg_neg]
  rw [← neg_sub U Uᴴ, smul_neg, ← neg_smul, neg_div]

lemma parts (U : Mat n) : rp U + Complex.I • ip U = U := by
  ext i j
  simp only [rp,ip, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  linear_combination - (U i j - Uᴴ i j) / 2 * Complex.I_sq

variable [Fintype n]
lemma mean_add (α : ℝ) (x : n → ℝ) (U V : Mat n) :
    mean α x (U+V) = mean α x U + mean α x V := by
  simp [mean, mul_add, Finset.sum_add_distrib]

lemma mean_sub (α : ℝ) (x : n → ℝ) (U V : Mat n) :
    mean α x (U-V) = mean α x U - mean α x V := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

lemma mean_smul (α : ℝ) (x : n → ℝ) (U : Mat n) (c : ℂ) :
    mean α x (c • U) = c * mean α x U := by
  simp [mean, Finset.mul_sum, mul_left_comm]

lemma mean_adj (α : ℝ) (x : n → ℝ) (U : Mat n) :
    mean α x Uᴴ = conj (mean α x U) := by
  simp [mean]

lemma mean_rp (hu : mean α x U = 0) : mean α x (rp U) = 0 := by
  rw [rp, mean_smul, mean_add, mean_adj, hu]; simp

lemma mean_ip (hu : mean α x U = 0) : mean α x (ip U) = 0 := by
  rw [ip, mean_smul, mean_sub, mean_adj, hu]; simp

lemma wt_parts (α : ℝ) (x : n → ℝ) (U : Mat n) :
    wt (H α x) (rp U) + wt (H α x) (ip U) = wt (H α x) U := by
  have h : wt (H α x) Uᴴ = wt (H α x) U := by
    rw [wt_adj, show rev (H α x) = H α x from funext fun i => funext fun j => H_sym _ _ j i]
  suffices 2 * (wt (H α x) (rp U) + wt (H α x) (ip U)) =
      wt (H α x) U + wt (H α x) Uᴴ by linarith
  simp only [wt, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [rp,ip,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul,
    norm_mul, norm_div, norm_one, norm_neg, Complex.norm_I, Complex.norm_ofNat]
  linear_combination (H α x i j)/2 * parallelogram_law_with_norm ℝ (U i j) (Uᴴ i j)

end IdAmp
