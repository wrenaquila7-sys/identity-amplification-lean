module

public import IdentityAmplification.Schatten

@[expose] public section

noncomputable section
open Real
open scoped Classical
namespace IdAmp
variable {n : Type} [Fintype n] {r : ℝ} {x : n → ℝ}

def UnitList (r : ℝ) (x : n → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ size r x = 1

lemma UnitList.le_one (hr : 0 ≤ r) (hx : UnitList r x) (i : n) : x i ≤ 1 :=
  (entry_le_size hr hx.1 i).trans_eq hx.2

lemma unit_mass (hr : 0 < r) (hx : ∀ i, 0 ≤ x i) : size r x = 1 ↔ mass r⁻¹ x = 1 := by
  simpa only [inv_inv] using size_unit (inv_pos.mpr hr) hx

lemma UnitList.cost (hr : 0 ≤ r) (hx : UnitList r x) :
    ∑ i, r * x i ^ r⁻¹ = r := by
  rcases hr.eq_or_lt with h|h
  · subst r; simp
  rw [← Finset.mul_sum, show ∑ i, x i ^ r⁻¹ = 1 from (unit_mass h hx.1).mp hx.2, mul_one]

lemma orders_conjugate (hr : 0 < r) (hr1 : r < 1) : (r⁻¹).HolderConjugate ((1-r)⁻¹) := by
  apply Real.holderConjugate_iff.mpr
  exact ⟨(one_lt_inv₀ hr).mpr hr1,by rw [inv_inv,inv_inv]; ring⟩

lemma UnitList.young {y : n → ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : UnitList r x) (hy : UnitList (1-r) y) (i j : n) :
    x i * y j ≤ r * x i ^ r⁻¹ + (1-r) * y j ^ (1-r)⁻¹ := by
  rcases hr.eq_or_lt with e|h
  · subst r
    simpa using mul_le_of_le_one_left (hy.1 j) (hx.le_one le_rfl i)
  rcases hr1.eq_or_lt with e|h'
  · subst r
    simpa using mul_le_of_le_one_right (hx.1 i) (hy.le_one (by simp) j)
  simpa only [div_inv_eq_mul, mul_comm] using
    Real.young_inequality_of_nonneg (hx.1 i) (hy.1 j) (orders_conjugate h h')

variable [Nonempty n]

def normal (r : ℝ) (x : n → ℝ) : n → ℝ := (size r x)⁻¹ • x

lemma normal_unit (hr : 0 ≤ r) (hx : ∀ i, 0 ≤ x i) (hn : x ≠ 0) : UnitList r (normal r x) := by
  have hs := size_pos r hx hn
  exact ⟨fun i => mul_nonneg (inv_pos.mpr hs).le (hx i), by
    rw [normal,size_smul hr hx (inv_pos.mpr hs).le,inv_mul_cancel₀ hs.ne']⟩

omit [Nonempty n] in
lemma normal_eq (r : ℝ) (hx : ∀ i, 0 ≤ x i) (hn : x ≠ 0) :
    size r x • normal r x = x := smul_inv_smul₀ (size_pos r hx hn).ne' x

lemma UnitList.ne (hr : 0 ≤ r) (hx : UnitList r x) : x ≠ 0 := by
  rintro rfl
  exact zero_ne_one ((size_zero hr).symm.trans hx.2)

lemma UnitList.norming (hr : 0 ≤ r) (hr1 : r ≤ 1) (hx : UnitList r x) :
    ∃ y, UnitList (1-r) y ∧ ∑ i, x i * y i = 1 := by
  rcases hr.eq_or_lt with h|h
  · subst r
    obtain ⟨i,hi⟩ := Finite.exists_max x
    have he : x i = 1 := le_antisymm (hx.le_one le_rfl _) (by
      rw [← hx.2, size,ite_eq_left rfl]; exact ciSup_le hi)
    refine ⟨Pi.single i 1, ⟨fun j => ?_,?_⟩,?_⟩
    · simp [Pi.single_apply]; split <;> norm_num
    · simp [size_one, Pi.single_apply]
    · simp [Pi.single_apply,he]
  rcases hr1.eq_or_lt with e|h'
  · subst r
    refine ⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp [size]⟩,?_⟩
    simpa [size_one] using hx.2
  have hc := orders_conjugate h h'
  have hp := Real.holderConjugate_iff.mp hc |>.1
  let y := fun i => x i ^ (r⁻¹-1)
  have hy (i : n) : 0 ≤ y i := Real.rpow_nonneg (hx.1 i) _
  have he := (unit_mass h hx.1).mp hx.2
  refine ⟨y, ⟨hy,(unit_mass (sub_pos.mpr h') hy).mpr ?_⟩,?_⟩
  · simpa only [y,mass,← Real.rpow_mul (hx.1 _),hc.sub_one_mul_conj] using he
  · rw [← he]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_comm, ← Real.rpow_add_one' (hx.1 i) (by linarith : r⁻¹-1+1 ≠ 0), sub_add_cancel]

lemma list_norming (hr : 0 ≤ r) (hr1 : r ≤ 1) (hx : ∀ i, 0 ≤ x i) :
    ∃ y, UnitList (1-r) y ∧ ∑ i, x i * y i = size r x := by
  by_cases hn : x = 0
  · subst x
    let u : n → ℝ := fun _ => 1
    have hu : u ≠ 0 := Function.ne_iff.mpr ⟨Classical.arbitrary n,one_ne_zero⟩
    exact ⟨normal (1-r) u, normal_unit (sub_nonneg.mpr hr1) (fun _ => zero_le_one) hu,
      by simp [size_zero hr]⟩
  obtain ⟨y,hy,he⟩ := (normal_unit hr hx hn).norming hr hr1
  refine ⟨y,hy,?_⟩
  conv_lhs => rw [← normal_eq r hx hn]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,he,mul_one]

end IdAmp
