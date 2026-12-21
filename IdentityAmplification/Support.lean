module

public import IdentityAmplification.Projection

/-! Strict positivity on matching blocks rules out leakage into the
kernel of a maximizing test. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexConjugate ComplexOrder
namespace IdAmp

variable {n m : Type} [Fintype n] [Fintype m] {P : Mat n} {Q : Mat m}
    {L : Form n m} {x : n → ℝ} {y : m → ℝ} {s t : ℝ}

def Rich (L : Form n m) (P : Mat n) (Q : Mat m) : Prop :=
  ∀ X Y, X.PosSemidef → Y.PosSemidef → 0 < (P * X).trace.re → 0 < (Q * Y).trace.re →
    0 < (L X Y).re

lemma Rich.flip (h : Rich L P Q) : Rich L.flip Q P :=
  fun X Y hx hy hx' hy' => h Y X hy hx hy' hx'

lemma Intertwines.flip (h : Intertwines L P Q) (hl : PositiveForm L)
    (hp : P.IsHermitian) (hq : Q.IsHermitian) : Intertwines L.flip Q P := by
  intro X Y
  have he := congrArg (starRingEnd ℂ) (h Yᴴ Xᴴ)
  simp only [← hl.star,conjTranspose_mul,hp.eq,hq.eq,conjTranspose_conjTranspose] at he
  exact he.symm

def spike (i : n) : n → ℝ := fun j => if j = i then 1 else 0

lemma Maximum.support (hl : Maximum L s t x y) (hp : Projector P) (hq : Projector Q)
    (h : Intertwines L P Q) (k : Rich L P Q) : Active x (P * D x) := by
  intro i j hij
  rw [mul_D] at hij
  have hj := lt_of_le_of_ne (hl.testX.1 j)
    (show 0 ≠ x j from by intro e; simp [← e] at hij)
  refine ⟨?_,hj⟩
  have e := left_ne_zero_of_mul hij
  have hm := hp.mass_pos hl.testX.1 (s-1) (hp.pos' e) hj
  rw [hl.masses h,← mean_comm] at hm
  have hy := hq.trace_pos hl.testY.1 hm
  have hx : 0 < (P * D (spike i)).trace.re := by
    rw [trace_diag]
    simpa [spike] using hp.pos e
  have hw := k _ _ (pos_D (x := spike i) (by intro a; unfold spike; split <;> simp))
    (pos_D hl.testY.1) hx hy
  refine lt_of_le_of_ne (hl.testX.1 i) fun he => ?_
  rw [hl.response] at hw
  have ht := (sub_pos.mpr hl.sx).ne'
  simp [mean,D,spike,← he,Real.zero_rpow ht] at hw

lemma Maximum.projection (hl : Maximum L s t x y) (hp : Projector P) (hq : Projector Q)
    (h : Intertwines L P Q) (k : Rich L P Q) :
    (P * D x = 0 ∧ D y * Q = 0) ∨ (P * D x = D x ∧ D y * Q = D y) := by
  refine hl.select hp.herm hp.sq hq.herm h (hl.support hp hq h k) ?_
  have he := (hl.flip.support hq hp (h.flip hl.toPositiveForm hp.herm hq.herm) k.flip).adj
  rwa [conjTranspose_mul,hq.herm.eq,(herm_D y).eq] at he

end IdAmp
#print axioms IdAmp.Maximum.projection
