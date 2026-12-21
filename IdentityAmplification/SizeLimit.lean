module

public import IdentityAmplification.Size

@[expose] public section

noncomputable section
open Real Filter
open scoped Topology
namespace IdAmp

variable {n : Type} [Fintype n] [Nonempty n] {r : ℝ} {x : n → ℝ}

lemma max_le_size (hr : 0 ≤ r) (hx : ∀ i, 0 ≤ x i) : (⨆ i, x i) ≤ size r x :=
  ciSup_le (entry_le_size hr hx)

lemma size_le_max (hr : 0 ≤ r) (hx : ∀ i, 0 ≤ x i) :
    size r x ≤ (Fintype.card n : ℝ) ^ r * (⨆ i, x i) := by
  rcases hr.eq_or_lt with e|h
  · subst r; simp [size]
  let a := ⨆ i, x i
  have hle (i : n) : x i ≤ a := le_ciSup (Set.finite_range _).bddAbove i
  have ha : 0 ≤ a := (hx (Classical.arbitrary n)).trans (hle _)
  rw [size,ite_eq_right h.ne']
  calc
    _ ≤ ((Fintype.card n : ℝ) * a ^ r⁻¹)^r := by
      apply Real.rpow_le_rpow (mass_nonneg hx _) _ h.le
      simpa only [mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
          Real.rpow_le_rpow (hx i) (hle i) (inv_pos.mpr h).le))
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow ha h.ne']

lemma continuous_max {X : Type} [TopologicalSpace X] {f : X → n → ℝ}
    (hf : ∀ i, Continuous fun z => f z i) : Continuous fun z => ⨆ i, f z i := by
  simp_rw [← Finset.sup'_univ_eq_ciSup]
  exact Continuous.finset_sup'_apply _ (fun i _ => hf i)

lemma continuous_size {X : Type} [TopologicalSpace X] {f : X → n → ℝ} {r : X → ℝ}
    (hr : Continuous r) (hf : ∀ i, Continuous fun z => f z i)
    (hp : ∀ z, 0 ≤ r z) (hx : ∀ z i, 0 ≤ f z i) :
    Continuous fun z => size (r z) (f z) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases (hp z).eq_or_lt with e|h
  · have h1 := (continuous_max hf).tendsto z
    have hc : Continuous (fun z => (Fintype.card n : ℝ) ^ r z * ⨆ i, f z i) :=
      (continuous_const.rpow hr (fun _ => Or.inl (by positivity))).mul (continuous_max hf)
    have h2 := hc.tendsto z
    simp only [← e, Real.rpow_zero, one_mul] at h2
    rw [ContinuousAt]
    simp only [← e, show ∀ u : n → ℝ, size 0 u = ⨆ i, u i from fun u => by simp [size]]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
      (.of_forall fun w => max_le_size (hp w) (hx w))
      (.of_forall fun w => size_le_max (hp w) (hx w))
  have ht : ContinuousAt (fun w => mass (r w)⁻¹ (f w)) z := by
    unfold mass
    rw [ContinuousAt]
    apply tendsto_finsetSum
    exact fun i _ => (hf i).continuousAt.rpow
      (hr.continuousAt.inv₀ h.ne') (Or.inr (inv_pos.mpr h))
  apply (ht.rpow hr.continuousAt (Or.inr h)).congr
  filter_upwards [hr.continuousAt.eventually (lt_mem_nhds h)] with w hw
  simp [size, hw.ne']

end IdAmp
