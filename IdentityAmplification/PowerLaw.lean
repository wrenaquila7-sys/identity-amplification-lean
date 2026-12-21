module

public import IdentityAmplification.Secant
public import IdentityAmplification.Average
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A probability density representing every secant of the same order,
including the derivative at 1. -/

@[expose] public section

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace IdAmp

private theorem avg_frac_int (P : Law) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t => P.w t * (t / (t + x))) P.μ := by
  refine P.int.mono' (P.int.aestronglyMeasurable.mul (measurable_id.div (measurable_id.add_const x)).aestronglyMeasurable) ?_
  filter_upwards [P.pos, P.nonneg] with t ht hw
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right hw ((div_le_one (by positivity)).mpr (by linarith))

private theorem avg_frac_one (P : Law) (κ : ℝ)
    (h : ∀ x : ℝ, 0 < x → x ≠ 1 → Avg P (fun t => t / (t + x)) (secant κ x)) :
    Avg P (fun t => t / (t + 1)) (secant κ 1) := by
  refine ⟨avg_frac_int P zero_lt_one, ?_⟩
  have hp : ∀ᶠ x : ℝ in 𝓝[≠] 1, 0 < x :=
    (show ∀ᶠ x : ℝ in 𝓝 1, 0 < x from lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have ht : Tendsto (fun x => ∫ t, P.w t * (t / (t + x)) ∂P.μ) (𝓝[≠] 1)
      (𝓝 (∫ t, P.w t * (t / (t + 1)) ∂P.μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence P.w
    · exact hp.mono fun _ hx => (avg_frac_int P hx).aestronglyMeasurable
    · filter_upwards [hp] with x hx
      filter_upwards [P.pos, P.nonneg] with t ht hw
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right hw ((div_le_one (by positivity)).mpr (by linarith))
    · exact P.int
    · filter_upwards [P.pos] with t ht
      exact tendsto_const_nhds.mul (tendsto_const_nhds.div
        (tendsto_const_nhds.add nhdsWithin_le_nhds) (by positivity))
  have hd : HasDerivAt (fun x : ℝ => x ^ κ) (secant κ 1) 1 := by
    simpa [secant] using Real.hasDerivAt_rpow_const (x := 1) (p := κ) (Or.inl one_ne_zero)
  refine tendsto_nhds_unique ht ((hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_)
  filter_upwards [hp, eventually_mem_nhdsWithin] with x hx hn
  change x ≠ 1 at hn
  rw [(h _ hx hn).2, slope_def_field]
  simp [secant, hn]

theorem power_law {κ : ℝ} (hk : κ ∈ Ioo (0:ℝ) 1) :
    ∃ P : Law, ∀ x : ℝ, 0 < x → Avg P (fun t => t / (t + x)) (secant κ x) := by
  obtain ⟨μ,hμ⟩ := Real.exists_measure_rpow_eq_integral_rpowIntegrand₀₁ hk
  let P : Law :=
    { μ := μ.restrict (Ioi 0)
      w := fun t => rpowIntegrand₀₁ κ t 1
      pos := ae_restrict_mem measurableSet_Ioi
      nonneg := ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        rpowIntegrand₀₁_nonneg hk.1 (le_of_lt ht) zero_le_one
      int := (hμ 1 (show (0:ℝ) ≤ 1 from zero_le_one)).1
      mass := by simpa using (hμ 1 (show (0:ℝ) ≤ 1 from zero_le_one)).2.symm }
  have h (x : ℝ) (hx : 0 < x) (hn : x ≠ 1) :
      Avg P (fun t => t / (t + x)) (secant κ x) := by
    have e : (fun t => P.w t * (t / (t + x))) =ᵐ[P.μ]
        fun t => (rpowIntegrand₀₁ κ t x - P.w t) / (x-1) := by
      filter_upwards [P.pos] with t ht
      simp only [P, rpowIntegrand₀₁_eq_pow_div hk ht.le hx.le,
        rpowIntegrand₀₁_eq_pow_div hk ht.le zero_le_one]
      have := sub_ne_zero.mpr hn
      field_simp
      ring
    refine ⟨avg_frac_int P hx, ?_⟩
    have hi : Integrable (fun t => rpowIntegrand₀₁ κ t x) P.μ := (hμ x hx.le).1
    have he : (∫ t, rpowIntegrand₀₁ κ t x ∂P.μ) = x ^ κ := (hμ x hx.le).2.symm
    rw [integral_congr_ae e, integral_div, integral_sub hi P.int, he, P.mass,
      secant, ite_eq_right hn]
  refine ⟨P, fun x hx => ?_⟩
  by_cases hn : x = 1
  · subst x
    exact avg_frac_one P κ h
  · exact h _ hx hn

def F (κ x : ℝ) : ℝ := x * secant κ x / (1 - secant κ x)

theorem harmonic_law {κ : ℝ} (hk : κ ∈ Ioo (0:ℝ) 1) :
    ∃ P : Law, ∀ x b : ℝ, 0 < x → 0 < b →
      Avg P (fun t => (b*x + b*F κ x) / (b*x + t*b)) 1 := by
  obtain ⟨P,hP⟩ := power_law hk
  refine ⟨P, fun x b hx hb => ?_⟩
  have hd := sub_pos.mpr (secant_lt_one hk.2 hx)
  apply (((Avg.const P 1).sub (hP x hx)).scale (1 - secant κ x)⁻¹).congr
  · intro t ht
    unfold F
    field_simp
    ring
  · exact inv_mul_cancel₀ hd.ne'

end IdAmp
