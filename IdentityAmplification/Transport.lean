module

public import IdentityAmplification.Support


@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder
namespace IdAmp

variable {n m : Type} [Fintype n] [Fintype m] {P U : Mat n} {Q V : Mat m}
    {L : Form n m} {c : ℝ}

lemma Uni.left (h : Uni U) (P X : Mat n) :
    rot U (rot Uᴴ P * X) = P * rot U X := by
  change embed U (_ * _) = _
  rw [Iso.embed_mul h]
  exact congrArg (· * rot U X) (h.rerot P)

lemma Uni.right (h : Uni U) (P X : Mat n) :
    rot U (X * rot Uᴴ P) = rot U X * P := by
  change embed U (_ * _) = _
  rw [Iso.embed_mul h]
  exact congrArg (rot U X * ·) (h.rerot P)

lemma Uni.trace_left (h : Uni U) (P X : Mat n) :
    (P * rot U X).trace = (rot Uᴴ P * X).trace := by rw [← h.left,h.trace]

lemma Rich.transport (k : Rich L P Q) (hu : Uni U) (hv : Uni V) (hc : 0 < c) :
    Rich (basisForm L U V c) (rot Uᴴ P) (rot Vᴴ Q) := by
  intro X Y hx hy h1 h2
  rw [basis_real]
  exact mul_pos hc (k _ _ (hx.mul_mul_conjTranspose_same U) (hy.mul_mul_conjTranspose_same V)
    (by rw [hu.trace_left]; exact h1) (by rw [hv.trace_left]; exact h2))

lemma Intertwines.transport (h : Intertwines L P Q) (hu : Uni U) (hv : Uni V) (c : ℝ) :
    Intertwines (basisForm L U V c) (rot Uᴴ P) (rot Vᴴ Q) := by
  intro X Y
  rw [basis_apply,basis_apply,hu.left,hv.right,h]

lemma Interior.projection [Nonempty n] [Nonempty m] {r u : ℝ} (h : Interior r u)
    (hl : PositiveForm L) (hg : 0 < gain r u L) {p : Trial n × Trial m}
    (he : gain r u L = score r u L p) (hp : Projector P) (hq : Projector Q)
    (hi : Intertwines L P Q) (k : Rich L P Q)
    (hne : P * Trial.test r p.1 ≠ 0) :
    P * Trial.test r p.1 = Trial.test r p.1 ∧ Trial.test u p.2 * Q = Trial.test u p.2 := by
  have hu := p.1.1.property
  have hv := p.2.1.property
  have ht := (h.normalize hl hg he).projection (hp.rotated hu.adj) (hq.rotated hv.adj)
    (hi.transport hu hv _) (k.transport hu hv (inv_pos.mpr hg))
  unfold Trial.test at hne ⊢
  rw [← hu.left] at hne
  rw [← hu.left,← hv.right]
  rcases ht with a|a
  · rw [a.1] at hne
    simp [rot] at hne
  · rw [a.1,a.2]; exact ⟨rfl,rfl⟩

end IdAmp
