module

public import IdentityAmplification.Weights

/-! The second variation at a diagonal test. No distinct-eigenvalue or
invertibility assumption. -/

@[expose] public section

noncomputable section
open Matrix Real Filter
open scoped Classical Topology
namespace IdAmp

variable {n : Type} [Fintype n] {x : n → ℝ} {Z : Mat n} {s : ℝ}

private def remTerm (s : ℝ) (x : n → ℝ) (Z : Mat n) (i : n) (t : ℝ) : ℝ :=
  ((Z * cfc (second s (x i)) (D x + t • Z) * Z) i i).re

private lemma rem_cont (hs : 1 < s) (ha : Active x Z) (hz : Z.IsHermitian) (i : n) :
    Continuous (remTerm s x Z i) := by
  by_cases hi : 0 < x i
  · have hd := absPow_analytic s hi
    have hc := dslope_cont (dslope_cont (absPow_cont (by linarith : 0 < s)) hd.differentiableAt)
      (hd.dslope (x i)).differentiableAt
    have ht := cfc_line_cont x hz hc
    exact Complex.continuous_re.comp
      (((continuous_const.matrix_mul ht).matrix_mul continuous_const).matrix_elem i i)
  have hi0 (j : n) : Z i j = 0 := Classical.byContradiction fun h => hi (ha i j h).1
  have he : remTerm s x Z i = fun _ => 0 := by
    ext t
    simp [remTerm, Matrix.mul_apply, hi0]
  rw [he]
  exact continuous_const

theorem trPower_expands (hs : 1 < s) (hx : Test s x) (ha : Active x Z) (hz : Z.IsHermitian)
    (hc : mean (s-1) x Z = 0) :
    Expands (fun t : ℝ => trPower s (D x + t • Z)) 1 (s * wt (H (s-1) x) Z / 2) := by
  refine ⟨fun t => ∑ i, remTerm s x Z i t,
    (continuous_finsetSum _ fun i _ => rem_cont hs ha hz i).continuousAt, ?_, ?_⟩
  · dsimp only
    rw [← second_sum s ha hz, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    unfold wt
    apply Finset.sum_congr rfl
    intro i _
    rw [remTerm, zero_smul, add_zero, cfc_D, sandwich_re hz]
    rfl
  · intro t
    have hm : (∑ i, t * (deriv (absPow s) (x i) * (Z i i).re)) = 0 := by
      calc
        _ = t * s * (mean (s-1) x Z).re := by
          rw [mean_re, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            rw [(absPow_deriv hs (hx.1 i)).deriv]
            ring
        _ = 0 := by simp [hc]
    have hc0 : (∑ i, absPow s (x i)) = 1 := by
      simpa [mass, absPow, abs_of_nonneg (hx.1 _)] using hx.2
    simp only [trPower, trace_re_sum, entry_second x hz, Finset.sum_add_distrib, ← Finset.mul_sum,
      hc0]
    simp only [← Finset.mul_sum] at hm
    rw [hm, add_zero]
    rfl

theorem second_variation (hs : 1 < s) (hx : Test s x) (ha : Active x Z) (hz : Z.IsHermitian)
    (hc : mean (s-1) x Z = 0) :
    Expands (fun t : ℝ => testNorm s (D x + t • Z)) 1 (wt (H (s-1) x) Z / 2) := by
  have hs0 : 0 < s := by linarith
  have h := (trPower_expands hs hx ha hz hc).outer
    (k := fun y => y ^ s⁻¹) (Real.continuous_rpow_const (inv_pos.mpr hs0).le)
      (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero))
  simp only [one_rpow, mul_one] at h
  rw [← mul_div_assoc, inv_mul_cancel_left₀ hs0.ne'] at h
  exact h

end IdAmp
#print axioms IdAmp.second_variation
