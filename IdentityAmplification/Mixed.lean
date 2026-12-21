module

public import IdentityAmplification.Additive


@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexConjugate
namespace IdAmp
variable {n : Type} [Fintype n] {U : Mat n} {w : n → n → ℝ}

lemma wt_smul (w : n → n → ℝ) (U : Mat n) (z : ℂ) :
    wt w (z • U) = ‖z‖^2 * wt w U := by
  simp only [wt, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma wt_pos (hw : ∀ i j, 0 < w i j) (hu : U ≠ 0) : 0 < wt w U := by
  obtain ⟨i,j,hij⟩ : ∃ i j, U i j ≠ 0 := by
    by_contra! h
    exact hu (Matrix.ext fun i j => h i j)
  have h0 (i j : n) := mul_nonneg (hw i j).le (sq_nonneg ‖U i j‖)
  exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => h0 i j)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ => h0 i j)
      ⟨j,Finset.mem_univ _,mul_pos (hw i j) (sq_pos_of_pos (norm_pos_iff.mpr hij))⟩⟩

lemma strict_product {z : ℂ} {a b : ℝ} (ha : 0 < a)
    (h : ∀ c : ℂ, 2 * (c*z).re < ‖c‖^2 * a + b) : ‖z‖^2 < a*b := by
  have ht := h (conj z / a)
  rw [div_mul_eq_mul_div, mul_comm (conj z) z, Complex.mul_conj, ← Complex.ofReal_div, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, norm_div, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ha] at ht
  field_simp at ht
  linarith

theorem mixed_estimate : MixedEstimate := by
  intro n m _ _ L s t x y hl U V hu hv cx cy hU hV
  apply strict_product (wt_pos (fun _ _ => Real.rpow_pos_of_pos (nz_pos x _) _) hU)
  intro c
  have h := hl.additive (c • U) V (hu.smul c) hv (by rw [mean_smul,cx,mul_zero]) cy (Or.inr hV)
  rwa [map_smul, LinearMap.smul_apply, smul_eq_mul, wt_smul] at h

end IdAmp
#print axioms IdAmp.mixed_estimate
