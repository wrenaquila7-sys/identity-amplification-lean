module

public import IdentityAmplification.Secant
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.DSlope

/-! Second divided differences of the absolute trace power. -/

@[expose] public section

noncomputable section
open Real Filter
open scoped Topology
namespace IdAmp

def absPow (s x : ℝ) := |x| ^ s

lemma absPow_cont {s : ℝ} (hs : 0 < s) : Continuous (absPow s) :=
  continuous_abs.rpow_const (fun _ => Or.inr hs.le)

lemma absPow_analytic (s : ℝ) {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ (absPow s) x := by
  have h : AnalyticAt ℝ (fun y => Real.exp (Real.log y * s)) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp
  apply h.congr
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [absPow, abs_of_pos hy, Real.rpow_def_of_pos hy]

lemma absPow_pos_deriv (s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (absPow s) (s * x ^ (s-1)) x := by
  apply (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [absPow, abs_of_pos hy]

lemma absPow_deriv {s x : ℝ} (hs : 1 < s) (hx : 0 ≤ x) :
    HasDerivAt (absPow s) (s * x ^ (s-1)) x := by
  rcases hx.eq_or_lt with h|h
  · subst x
    have hs' := sub_pos.mpr hs
    rw [Real.zero_rpow hs'.ne', mul_zero, hasDerivAt_iff_tendsto_slope]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have he : Tendsto (absPow (s-1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [absPow, Real.zero_rpow hs'.ne'] using
        ((absPow_cont hs').continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    refine he.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    change y ≠ 0 at hy
    rw [slope_def_field]
    simp only [absPow, abs_zero, Real.zero_rpow (show s ≠ 0 by linarith), sub_zero,
      norm_div, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_sub_one (abs_ne_zero.mpr hy) s
  · exact absPow_pos_deriv s h

lemma dslope_cont {f : ℝ → ℝ} {x : ℝ} (hf : Continuous f) (hd : DifferentiableAt ℝ f x) :
    Continuous (dslope f x) :=
  continuousOn_univ.mp ((continuousOn_dslope Filter.univ_mem).mpr ⟨hf.continuousOn,hd⟩)

lemma second_dslope {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    2 * dslope (dslope f x) x x = deriv (deriv f) x := by
  let g := dslope f x
  have hg := hf.dslope x
  have he : deriv f =ᶠ[𝓝 x] (fun y => g y + (y-x)*deriv g y) := by
    filter_upwards [hg.eventually_analyticAt] with y hy
    have h := (((hasDerivAt_id' y).sub_const x).mul hy.differentiableAt.hasDerivAt).add_const (f x)
    have e : (fun z => (z-x)*g z + f x) = f := by
      ext z
      have ht := sub_smul_dslope f x z
      rw [smul_eq_mul] at ht
      exact (sub_eq_iff_eq_add.mp ht.symm).symm
    change HasDerivAt (fun z => (z-x)*g z + f x) (1 * g y + (y-x)*deriv g y) y at h
    rw [e, one_mul] at h
    exact h.deriv
  have h := hg.differentiableAt.hasDerivAt.add
    (((hasDerivAt_id' x).sub_const x).mul hg.deriv.differentiableAt.hasDerivAt)
  rw [he.deriv_eq, dslope_same]
  simpa only [g, one_mul, sub_self, zero_mul, add_zero, two_mul] using! h.deriv.symm

def second (s a b : ℝ) := dslope (dslope (absPow s) a) a b
def hess (α x y : ℝ) := x ^ (α-1) * secant α (y/x)

theorem second_diag {x : ℝ} (s : ℝ) (hx : 0 < x) :
    2 * second s x x = s * ((s-1) * x ^ (s-1-1)) := by
  rw [second, second_dslope (absPow_analytic s hx)]
  have he : deriv (absPow s) =ᶠ[𝓝 x] (fun y => s * y ^ (s-1)) := by
    filter_upwards [lt_mem_nhds hx] with y hy using (absPow_pos_deriv s hy).deriv
  rw [he.deriv_eq]
  exact ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul s).deriv

theorem hess_ne {x y : ℝ} (α : ℝ) (hx : 0 < x) (hy : 0 < y) (hn : y ≠ x) :
    hess α x y = (y ^ α - x ^ α) / (y - x) := by
  have he : y/x ≠ 1 := fun h => hn ((div_eq_one_iff_eq hx.ne').mp h)
  have hp := rpow_pos_of_pos hx α
  rw [hess, secant, ite_eq_right he, div_rpow hy.le hx.le, rpow_sub_one hx.ne',
    show y / x - 1 = (y-x)/x by field_simp]
  have := sub_ne_zero.mpr hn
  field_simp

lemma hess_sym (α : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    hess α x y = hess α y x := by
  rcases eq_or_ne y x with e|e
  · rw [e]
  rw [hess_ne α hx hy e, hess_ne α hy hx e.symm, ← neg_div_neg_eq, neg_sub, neg_sub]

theorem second_swap {x y : ℝ} (s : ℝ) (hx : 0 < x) (hy : 0 < y) :
    second s x y + second s y x = s * hess (s-1) x y := by
  rcases eq_or_ne y x with e|e
  · subst y
    rw [← two_mul, second_diag s hx, hess, div_self hx.ne']
    simp only [secant, ite_true]
    ring
  rw [hess_ne (s-1) hx hy e, second, second, dslope_of_ne _ e,
    dslope_of_ne _ e.symm, slope_def_field, slope_def_field, dslope_same, dslope_same,
    (absPow_pos_deriv s hx).deriv, (absPow_pos_deriv s hy).deriv, dslope_of_ne _ e,
    dslope_of_ne _ e.symm, slope_def_field, slope_def_field, ← neg_sub y x]
  have := sub_ne_zero.mpr e
  field_simp
  ring

end IdAmp
