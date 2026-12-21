module

public import IdentityAmplification.SVD
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.MeanInequalities

/-! Finite list norms, with the reciprocal order r = 0 at infinity. -/

@[expose] public section

noncomputable section
open Real
namespace IdAmp
variable {n : Type} [Fintype n] {r c : ℝ} {x : n → ℝ}

def size (r : ℝ) (x : n → ℝ) : ℝ :=
  if r = 0 then ⨆ i, x i else mass r⁻¹ x ^ r

lemma schatten_size (r : ℝ) (Z : Mat n) : schatten r Z = size r (singular Z) := rfl

lemma size_one (x : n → ℝ) : size 1 x = ∑ i, x i := by
  simp [size,mass]

lemma mass_nonneg (hx : ∀ i, 0 ≤ x i) (p : ℝ) : 0 ≤ mass p x :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hx i) _

lemma mass_pos (hx : ∀ i, 0 ≤ x i) (hn : x ≠ 0) (p : ℝ) : 0 < mass p x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact Finset.sum_pos' (fun i _ => Real.rpow_nonneg (hx i) _)
    ⟨i,Finset.mem_univ _,Real.rpow_pos_of_pos ((hx i).lt_of_ne' hi) _⟩

lemma size_pos (r : ℝ) (hx : ∀ i, 0 ≤ x i) (hn : x ≠ 0) : 0 < size r x := by
  unfold size
  split
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact lt_of_lt_of_le ((hx i).lt_of_ne' hi) (le_ciSup (Set.finite_range _).bddAbove i)
  · exact Real.rpow_pos_of_pos (mass_pos hx hn _) _

lemma size_zero [Nonempty n] (hr : 0 ≤ r) : size r (0 : n → ℝ) = 0 := by
  rcases hr.eq_or_lt with e|h
  · subst r; simp [size]
  simp [size,mass,h.ne', Real.zero_rpow (inv_pos.mpr h).ne', Real.zero_rpow h.ne']

lemma size_nonneg [Nonempty n] (hr : 0 ≤ r) (hx : ∀ i, 0 ≤ x i) : 0 ≤ size r x := by
  by_cases hn : x = 0
  · rw [hn,size_zero hr]
  exact (size_pos r hx hn).le

lemma size_smul [Nonempty n] (hr : 0 ≤ r) (hx : ∀ i, 0 ≤ x i) (hc : 0 ≤ c) :
    size r (c • x) = c * size r x := by
  rcases hr.eq_or_lt with e|h
  · subst r
    simp only [size, ite_true, Pi.smul_apply,smul_eq_mul]
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    have he : (⨆ j, x j) = x i := le_antisymm (ciSup_le fun j => hi j (Finset.mem_univ _))
      (le_ciSup (Set.finite_range _).bddAbove i)
    rw [he]
    exact le_antisymm (ciSup_le fun j => mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) hc)
      (le_ciSup (f := fun j => c * x j) (Set.finite_range _).bddAbove i)
  have e : mass r⁻¹ (c • x) = c ^ r⁻¹ * mass r⁻¹ x := by
    simp only [mass, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Real.mul_rpow hc (hx _)]
  simp only [size, ite_eq_right h.ne', e, Real.mul_rpow (Real.rpow_nonneg hc _)
      (mass_nonneg hx _), Real.rpow_inv_rpow hc h.ne']

lemma size_unit {s : ℝ} (hs : 0 < s) (hx : ∀ i, 0 ≤ x i) :
    size s⁻¹ x = 1 ↔ mass s x = 1 := by
  rw [size, ite_eq_right (inv_pos.mpr hs).ne', inv_inv]
  constructor
  · intro h
    rw [← Real.rpow_inv_rpow (mass_nonneg hx s) hs.ne', h, one_rpow]
  · intro h
    rw [h, one_rpow]

lemma entry_le_size (hr : 0 ≤ r) (hx : ∀ i, 0 ≤ x i) (i : n) : x i ≤ size r x := by
  rcases hr.eq_or_lt with e|h
  · subst r
    simpa [size] using le_ciSup (f := x) (Set.finite_range _).bddAbove i
  rw [size, ite_eq_right h.ne']
  exact (Real.rpow_inv_rpow (hx i) h.ne').symm.le.trans (Real.rpow_le_rpow
    (Real.rpow_nonneg (hx i) r⁻¹)
    (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hx j) r⁻¹) (Finset.mem_univ i)) h.le)

end IdAmp
