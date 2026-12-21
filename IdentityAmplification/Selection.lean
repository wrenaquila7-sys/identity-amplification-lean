module

public import IdentityAmplification.Saturation

/-! A projection of a maximizing test onto a block is either zero or
the whole test. Equality cases are proved as matrix identities. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexConjugate
namespace IdAmp

variable {n m : Type} [Fintype n] [Fintype m] {L : Form n m}
    {s t : ℝ} {x : n → ℝ} {y : m → ℝ} {P : Mat n} {Q : Mat m}

lemma Maximum.masses (hl : Maximum L s t x y) (h : Intertwines L P Q) :
    mean (s-1) x (P * D x) = mean (t-1) y (D y * Q) := by
  rw [← hl.response, h, hl.response']

lemma Maximum.unitX (hl : Maximum L s t x y) : mean (s-1) x (D x) = 1 := by
  rw [← hl.response, hl.value]

lemma Maximum.unitY (hl : Maximum L s t x y) : mean (t-1) y (D y) = 1 := hl.flip.unitX

lemma mean_cast_real (α : ℝ) (x : n → ℝ) (hp : P.IsHermitian) :
    conj (mean α x (P * D x)) = mean α x (P * D x) := by
  rw [← mean_adj, conjTranspose_mul, hp.eq, (herm_D _).eq]
  unfold mean
  exact Finset.sum_congr rfl fun i _ => by rw [D_mul, mul_D, mul_comm (P i i)]

lemma Maximum.select (hl : Maximum L s t x y)
    (hp : P.IsHermitian) (hp2 : P * P = P) (hq : Q.IsHermitian)
    (h : Intertwines L P Q)
    (hu : Active x (P * D x)) (hv : Active y (D y * Q)) :
    (P * D x = 0 ∧ D y * Q = 0) ∨ (P * D x = D x ∧ D y * Q = D y) := by
  let a := mean (s-1) x (P * D x)
  let S := P - a • 1
  let T := Q - a • 1
  have ha : conj a = a := mean_cast_real _ _ hp
  have hs : Sᴴ = S := by
    simp [S, conjTranspose_smul, hp.eq, ha]
  have ht : Tᴴ = T := by
    simp [T, conjTranspose_smul, hq.eq, ha]
  have hst : Intertwines L S T := h.shift a
  have hst' : Intertwines L Sᴴ Tᴴ := by rwa [hs,ht]
  have e₁ : S * D x = P * D x - a • D x := by
    unfold S; rw [Matrix.sub_mul, Matrix.smul_mul, one_mul]
  have e₂ : D y * Tᴴ = D y * Q - a • D y := by
    rw [ht]; unfold T; rw [Matrix.mul_sub, Matrix.mul_smul, mul_one]
  have hh := hl.saturated hst hst'
    (by rw [e₁]; exact hu.sub ((active_D hl.testX.1).smul a))
    (by rw [e₂]; exact hv.sub ((active_D hl.testY.1).smul a))
    (by rw [e₁,mean_sub,mean_smul,hl.unitX,mul_one]; exact sub_self _)
    (by rw [e₂,mean_sub,mean_smul,hl.unitY,mul_one, ← hl.masses h]; exact sub_self _)
  rw [e₁,e₂,sub_eq_zero,sub_eq_zero] at hh
  have hf : P * (P * D x) = a • (P * D x) := by
    conv_lhs => rw [hh.1, Matrix.mul_smul]
  rw [← Matrix.mul_assoc,hp2] at hf
  have hc := congrArg (mean (s-1) x) hf
  rw [mean_smul] at hc
  change a = a * a at hc
  have he : a * (a-1) = 0 := by rw [mul_sub,mul_one,← hc,sub_self]
  rcases mul_eq_zero.mp he with h0|h1
  · left; simpa [h0] using hh
  · right; simpa [sub_eq_zero.mp h1] using hh

theorem selects_block : SelectsBlock := by
  intro n m _ _ L s t x y hl P Q hp hp2 hq _ h hu hv
  rcases hl.select hp hp2 hq h hu hv with ⟨a,b⟩|⟨a,b⟩
  · left; simp [a,b,mean]
  · right; rw [a,b,hl.unitX,hl.unitY]; exact ⟨rfl,rfl⟩

end IdAmp
#print axioms IdAmp.selects_block
