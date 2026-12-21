module

public import IdentityAmplification.Schur

/-! Theorem 1 and Corollary 2 of the paper restated in the letters p and
q, and two checks of the definitions they rest on. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder
namespace Restated
open IdAmp

/-- schatten r of a nonnegative diagonal matrix is the ℓ^{1/r} norm of
its diagonal, and the largest diagonal entry at r = 0. -/
theorem schatten_diag {n : Type} [Fintype n] [Nonempty n] (x : n → ℝ) (hx : ∀ i, 0 ≤ x i) {r : ℝ} (hr : 0 ≤ r) :
    schatten r (D x) = size r x := by
  have h := schatten_svd (n := n) (U := 1) (V := 1) Uni.one Uni.one hx hr
  simpa using h

theorem schatten_diag_pos {n : Type} [Fintype n] [Nonempty n] (x : n → ℝ) (hx : ∀ i, 0 ≤ x i) {r : ℝ} (hr : 0 < r) :
    schatten r (D x) = (∑ i, x i ^ r⁻¹) ^ r := by
  rw [schatten_diag x hx hr.le, size, ite_eq_right hr.ne', mass]

theorem schatten_diag_zero {n : Type} [Fintype n] [Nonempty n] (x : n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    schatten 0 (D x) = ⨆ i, x i := by
  rw [schatten_diag x hx le_rfl, size, ite_eq_left rfl]

/-- The identity map, the Kraus map of the single operator 1, has induced
norm one at equal orders. -/
theorem induced_identity {n : Type} [Fintype n] [Nonempty n] (r : ℝ) :
    induced r r (kraus (fun _ : Unit => (1 : Mat n))) = 1 := by
  have hk : ∀ Z : Mat n, kraus (fun _ : Unit => (1 : Mat n)) Z = Z := by
    intro Z; simp [kraus]
  have h1 : (1 : Mat n) ≠ 0 := one_ne_zero
  have : Nonempty {Z : Mat n // Z ≠ 0} := ⟨⟨1, h1⟩⟩
  have : (fun Z : {Z : Mat n // Z ≠ 0} => schatten r (kraus (fun _ : Unit => (1 : Mat n)) Z.1) / schatten r Z.1) =
      fun _ => 1 := by
    funext Z; rw [hk]; exact div_self (schatten_pos r Z.2).ne'
  unfold induced
  rw [this, ciSup_const]

variable {ι l : Type} [Fintype ι] [Nonempty ι] [Fintype l] {H K : ι → Type} [∀ i, Fintype (H i)] [∀ i, Fintype (K i)]
    [∀ i, Nonempty (H i)] [∀ i, Nonempty (K i)]

/-- Theorem 1 of the paper in the letters p and q, for 1 ≤ p ≤ q < ∞. -/
theorem theorem1_finite (A : l → Matrix (Σ i, K i) (Σ i, H i) ℂ) (hA : ∀ j a b, a.1 ≠ b.1 → A j a b = 0)
    (p q : ℝ) (hp : 1 ≤ p) (hpq : p ≤ q) :
    induced p⁻¹ q⁻¹ (kraus A) =
      ⨆ i, induced p⁻¹ q⁻¹ (kraus fun j => (A j).submatrix (Sigma.mk i) (Sigma.mk i)) :=
  block_formula A hA p⁻¹ q⁻¹ (inv_nonneg.mpr (by linarith)) (inv_anti₀ (by linarith) hpq) (inv_le_one_of_one_le₀ hp)

/-- Theorem 1 of the paper at q = ∞ (operator norm on the output), for
every 1 ≤ p ≤ ∞, written as r = 1/p in [0, 1]. -/
theorem theorem1_qinf (A : l → Matrix (Σ i, K i) (Σ i, H i) ℂ) (hA : ∀ j a b, a.1 ≠ b.1 → A j a b = 0)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    induced r 0 (kraus A) = ⨆ i, induced r 0 (kraus fun j => (A j).submatrix (Sigma.mk i) (Sigma.mk i)) :=
  block_formula A hA r 0 le_rfl hr hr1

variable {n m d : Type} [Fintype n] [Fintype m] [Fintype d] [Nonempty n] [Nonempty m] [Nonempty d]

/-- Identity (2) of Corollary 2 in the letters p and q, for
1 ≤ p ≤ q < ∞. Complete positivity is positivity of every finite
amplification. -/
theorem corollary2_id (T : Mat n →ₗ[ℂ] Mat m) (hT : CP T) (p q : ℝ) (hp : 1 ≤ p) (hpq : p ≤ q) :
    induced p⁻¹ q⁻¹ (amplify d T) = induced p⁻¹ q⁻¹ T :=
  amplification_formula T hT p⁻¹ q⁻¹ (inv_nonneg.mpr (by linarith)) (inv_anti₀ (by linarith) hpq)
    (inv_le_one_of_one_le₀ hp)

/-- Identity (3) of Corollary 2 in the letters p and q, for
1 ≤ p ≤ q < ∞. -/
theorem corollary2_schur (T : Mat n →ₗ[ℂ] Mat m) (hT : CP T) (C : Mat d) (hC : C.PosSemidef) (p q : ℝ)
    (hp : 1 ≤ p) (hpq : p ≤ q) :
    induced p⁻¹ q⁻¹ (schur C T) = (⨆ i, (C i i).re) * induced p⁻¹ q⁻¹ T :=
  schur_formula T hT C hC p⁻¹ q⁻¹ (inv_nonneg.mpr (by linarith)) (inv_anti₀ (by linarith) hpq)
    (inv_le_one_of_one_le₀ hp)

end Restated

#print axioms Restated.schatten_diag_pos
#print axioms Restated.schatten_diag_zero
#print axioms Restated.induced_identity
#print axioms Restated.theorem1_finite
#print axioms Restated.theorem1_qinf
#print axioms Restated.corollary2_id
#print axioms Restated.corollary2_schur
