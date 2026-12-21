module

public import IdentityAmplification.ListDual
public import IdentityAmplification.TwoSquares

/-! Trace Hölder for positive tests and a norming test for every
complex matrix. All endpoints included. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexConjugate ComplexOrder
namespace IdAmp

variable {n : Type} [Fintype n] {U V X Y : Mat n} {x y : n → ℝ} {r : ℝ}

lemma Uni.rows (hu : Uni U) (i : n) : ∑ j, ‖U i j‖^2 = 1 := by
  rw [← row_norm, hu.rev, Matrix.one_apply_eq, Complex.one_re]

lemma Uni.cols (hu : Uni U) (j : n) : ∑ i, ‖U i j‖^2 = 1 := by
  simpa using hu.adj.rows j

lemma trace_rot_mul (U V : Mat n) (x y : n → ℝ) :
    (rot U (D x) * rot V (D y)).trace.re =
      ∑ i, ∑ j, x i * y j * ‖(Uᴴ * V) i j‖^2 := by
  have e : (rot U (D x) * rot V (D y)).trace =
      (D x * ((Uᴴ * V) * D y * (Uᴴ * V)ᴴ)).trace := by
    simp only [rot, Matrix.mul_assoc, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [e, trace_re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_D, conjTranspose_apply, Complex.star_def, mul_right_comm, Complex.mul_conj]
  simp only [Complex.mul_re, Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.normSq_eq_norm_sq]
  ring

lemma weighted_young (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : UnitList r x) (hy : UnitList (1-r) y) (hu : Uni U) :
    ∑ i, ∑ j, x i * y j * ‖U i j‖^2 ≤ 1 := by
  let a := fun i => r * x i ^ r⁻¹
  let b := fun j => (1-r) * y j ^ (1-r)⁻¹
  have hA : (∑ i, ∑ j, a i * ‖U i j‖^2) = r := by
    simp_rw [← Finset.mul_sum, hu.rows, mul_one]
    exact hx.cost hr
  have hB : (∑ i, ∑ j, b j * ‖U i j‖^2) = 1-r := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hu.cols, mul_one]
    exact hy.cost (sub_nonneg.mpr hr1)
  calc
    _ ≤ ∑ i, ∑ j, (a i + b j) * ‖U i j‖^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hx.young hr hr1 hy i j) (sq_nonneg _)
    _ = 1 := by simp only [add_mul,Finset.sum_add_distrib,hA,hB]; ring

lemma trace_holder_unit (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hu : Uni U) (hv : Uni V) (hx : UnitList r x) (hy : UnitList (1-r) y) :
    (rot U (D x) * rot V (D y)).trace.re ≤ 1 := by
  rw [trace_rot_mul]
  exact weighted_young hr hr1 hx hy (hu.adj.mul hv)

omit [Fintype n] in
lemma D_smul (c : ℝ) (x : n → ℝ) : D (c • x) = (c : ℂ) • D x := by
  ext i j
  by_cases h : i = j <;> simp [D,h]

lemma rot_smul (U X : Mat n) (c : ℂ) : rot U (c • X) = c • rot U X := by
  rw [rot, rot, Matrix.mul_smul, Matrix.smul_mul]

lemma rot_zero (U : Mat n) : rot U 0 = 0 := by simp [rot]

lemma norm_factor (r : ℝ) (hx : ∀ i, 0 ≤ x i) (hn : x ≠ 0) (U : Mat n) :
    rot U (D x) = (size r x : ℂ) • rot U (D (normal r x)) := by
  rw [← rot_smul, ← D_smul, normal_eq r hx hn]

variable [Nonempty n]

lemma trace_holder (hr : 0 ≤ r) (hr1 : r ≤ 1) (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (h1 : schatten (1-r) Y = 1) : (X * Y).trace.re ≤ schatten r X := by
  obtain ⟨U,x,hu,hx,rfl⟩ := spectral_pos hX
  obtain ⟨V,y,hv,hy,rfl⟩ := spectral_pos hY
  rw [schatten_rot hv hy (sub_nonneg.mpr hr1)] at h1
  rw [schatten_rot hu hx hr]
  by_cases hn : x = 0
  · subst x
    simp [D,rot,size_zero hr]
  rw [norm_factor r hx hn, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_le_of_le_one_right (size_nonneg hr hx)
    (trace_holder_unit hr hr1 hu hv (normal_unit hr hx hn) ⟨hy,h1⟩)

lemma trace_norming (hr : 0 ≤ r) (hr1 : r ≤ 1) (X : Mat n) :
    ∃ Y, schatten (1-r) Y = 1 ∧ (X * Y).trace.re = schatten r X := by
  obtain ⟨U,V,hu,hv,he⟩ := svd X
  obtain ⟨y,hy,hyx⟩ := list_norming hr hr1 (singular_nonneg X)
  refine ⟨V * D y * Uᴴ, (schatten_svd hv hu hy.1 (sub_nonneg.mpr hr1)).trans hy.2,?_⟩
  have ht : X * (V * D y * Uᴴ) = rot U (D (singular X) * D y) := by
    conv_lhs => rw [he]
    simp only [rot, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V,hv,one_mul]
  rw [ht,hu.trace,D,D,diagonal_mul_diagonal,trace_diagonal,Complex.re_sum,schatten_size]
  simpa [Complex.mul_re] using hyx

end IdAmp
