module

public import IdentityAmplification.Noise

/-! Two resolutions of the identity indexed by the same finite set.
The blockwise noise preserves the intertwining identities. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder
namespace IdAmp

variable {ι n m : Type} [Fintype ι] [Fintype n] [Fintype m] {H K : ι → Type}
    [∀ i, Fintype (H i)] [∀ i, Fintype (K i)]
    {S : ∀ i, Matrix n (H i) ℂ} {T : ∀ i, Matrix m (K i) ℂ} {L : Form n m}

structure Split (S : ∀ i, Matrix n (H i) ℂ) : Prop where
  iso : ∀ i, Iso (S i)
  orth : ∀ i j, i ≠ j → proj (S i) * proj (S j) = 0
  total : ∑ i, proj (S i) = 1

lemma Split.ne {X : Mat n} (hs : Split S) (hx : X ≠ 0) : ∃ i, proj (S i) * X ≠ 0 := by
  have he : ∑ i, proj (S i) * X ≠ 0 := by rw [← Matrix.sum_mul,hs.total,one_mul]; exact hx
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact ⟨i,hi⟩

def Aligned (L : Form n m) (S : ∀ i, Matrix n (H i) ℂ) (T : ∀ i, Matrix m (K i) ℂ) : Prop :=
  ∀ i, Intertwines L (proj (S i)) (proj (T i))

def perturbation (S : ∀ i, Matrix n (H i) ℂ) (T : ∀ i, Matrix m (K i) ℂ) :=
  noise (fun i => proj (S i)) (fun i => proj (T i))

lemma Split.positive (hs : Split S) (ht : Split T) : PositiveForm (perturbation S T) :=
  noise_positive (fun i => (hs.iso i).projector) (fun i => (ht.iso i).projector)

lemma Split.rich (hs : Split S) (ht : Split T) (i : ι) :
    Rich (perturbation S T) (proj (S i)) (proj (T i)) :=
  noise_rich (fun i => (hs.iso i).projector) (fun i => (ht.iso i).projector) i

lemma Split.aligned (hs : Split S) (ht : Split T) : Aligned (perturbation S T) S T := by
  intro i X Y
  unfold perturbation
  rw [noise_apply,noise_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [depol_apply,depol_apply,← Matrix.mul_assoc,trace_mul_cycle' (proj (T j)) Y,
    ← Matrix.mul_assoc (proj (T i))]
  by_cases h : j = i
  · subst j
    rw [(hs.iso i).projector.sq,(ht.iso i).projector.sq]
  · rw [hs.orth j i h,ht.orth i j (Ne.symm h)]
    simp

variable {c r u : ℝ} {N : Form n m}

omit [Fintype n] [Fintype m] in
lemma noisy_apply (L N : Form n m) (X : Mat n) (Y : Mat m) (c : ℝ) :
    ((L + (c : ℂ) • N) X Y).re = (L X Y).re + c * (N X Y).re := by
  simp

lemma Rich.add {P : Mat n} {Q : Mat m} (h : Rich N P Q) (hl : PositiveForm L) (hc : 0 < c) :
    Rich (L + (c : ℂ) • N) P Q := by
  intro X Y hx hy ha hb
  rw [noisy_apply]
  exact add_pos_of_nonneg_of_pos (hl.nonneg hx hy) (mul_pos hc (h X Y hx hy ha hb))

omit [Fintype ι] in
lemma Aligned.add (h : Aligned L S T) (g : Aligned N S T) (c : ℝ) :
    Aligned (L + (c : ℂ) • N) S T := by
  intro i X Y
  simp [h i X Y,g i X Y]

lemma Iso.tr_pos {k : Type} [Fintype k] [Nonempty k] {U : Matrix n k ℂ}
    (h : Iso U) : 0 < (proj U * (1 : Mat n)).trace.re := by
  rw [mul_one,proj,trace_mul_comm,h]
  simp [Matrix.trace_one]
  exact Fintype.card_pos

lemma Rich.gain_pos [Nonempty n] [Nonempty m] {k j : Type} [Fintype k] [Fintype j]
    [Nonempty k] [Nonempty j] {U : Matrix n k ℂ} {V : Matrix m j ℂ}
    (h : Rich L (proj U) (proj V)) (hl : PositiveForm L) (a : Iso U) (b : Iso V)
    (hr : 0 ≤ r) (hu : 0 ≤ u) : 0 < gain r u L := by
  have hp := h _ _ PosSemidef.one PosSemidef.one a.tr_pos b.tr_pos
  exact pos_of_mul_pos_left (hp.trans_le (hl.polar hr hu 1 1))
    (mul_nonneg (schatten_nonneg hr _) (schatten_nonneg hu _))

end IdAmp
