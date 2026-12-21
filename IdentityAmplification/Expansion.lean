module

public import IdentityAmplification.ScalarTaylor

/-! A second variation at a stationary point, encoded by a continuous
coefficient of t². Only its value at 0 is prescribed. -/

@[expose] public section

noncomputable section
open Real Filter
open scoped Topology
namespace IdAmp

def Expands (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ r : ℝ → ℝ, ContinuousAt r 0 ∧ r 0 = b ∧ ∀ t, f t = a + t^2 * r t

namespace Expands
variable {f k : ℝ → ℝ} {a b c d : ℝ}

lemma zero (h : Expands f a b) : f 0 = a := by
  obtain ⟨r,_,_,e⟩ := h
  simpa using e 0

lemma cont (h : Expands f a b) : ContinuousAt f 0 := by
  obtain ⟨r,hr,_,e⟩ := h
  rw [funext e]
  fun_prop

lemma outer (h : Expands f a b) (hk : Continuous k) (hd : HasDerivAt k d a) :
    Expands (fun t => k (f t)) (k a) (d*b) := by
  have hc := h.cont
  have h0 := h.zero
  obtain ⟨r,hr,hr0,e⟩ := h
  refine ⟨fun t => dslope k a (f t) * r t,
    ((dslope_cont hk hd.differentiableAt).continuousAt.comp hc).mul hr, ?_, ?_⟩
  · dsimp only
    rw [h0, dslope_same, hd.deriv, hr0]
  intro t
  have he := sub_smul_dslope k a (f t)
  rw [smul_eq_mul, show f t - a = t^2 * r t by linarith [e t]] at he
  linear_combination -he

lemma mul (hf : Expands f a b) (hk : Expands k c d) :
    Expands (fun t => f t * k t) (a*c) (a*d+b*c) := by
  obtain ⟨r,hr,hr0,e⟩ := hf
  obtain ⟨s,hs,hs0,g⟩ := hk
  refine ⟨fun t => a*s t + r t*c + t^2*r t*s t, by fun_prop, by simp [hr0,hs0], fun t => ?_⟩
  dsimp only
  rw [e,g]
  ring

lemma mono (hf : Expands f a b) (hk : Expands k a d)
    (hle : ∀ t, f t ≤ k t) : b ≤ d := by
  obtain ⟨r,hr,rfl,e⟩ := hf
  obtain ⟨s,hs,rfl,g⟩ := hk
  apply le_of_tendsto_of_tendsto (hr.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (hs.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h := hle t
  rw [e,g] at h
  exact le_of_mul_le_mul_left (le_of_add_le_add_left h) (sq_pos_of_pos (show 0 < t from ht))

end Expands

lemma hasDeriv_of_linear {f c : ℝ → ℝ} {a : ℝ} (hc : ContinuousAt c 0)
    (he : ∀ t, f t = a + t * c t) : HasDerivAt f (c 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  rw [slope_def_field, he, he]
  field_simp
  ring

end IdAmp
