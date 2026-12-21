module

public import IdentityAmplification.ComparisonStatement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Module


@[expose] public section

noncomputable section
namespace IdAmp

variable {I : Type} [Fintype I] {x y w : I → ℝ}

theorem quad_nonneg (hw : ∀ i, 0 ≤ w i) (x : I → ℝ) : 0 ≤ quad w x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem quad_pos (hw : ∀ i, 0 < w i) (hx : x ≠ 0) : 0 < quad w x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hw i) (sq_pos_of_ne_zero hi)⟩

theorem quad_mono {v : I → ℝ} (h : ∀ i, w i ≤ v i) (x : I → ℝ) : quad w x ≤ quad v x :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

@[simp] lemma quad_zero (w : I → ℝ) : quad w 0 = 0 := by simp [quad]
@[simp] lemma quad_neg (w x : I → ℝ) : quad w (-x) = quad w x := by simp [quad]

end IdAmp
