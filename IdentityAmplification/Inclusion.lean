module

public import IdentityAmplification.Split

/-! Coordinate inclusions for direct sums, including dependent sizes. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical
namespace IdAmp

variable {ι n m j k : Type}

def incl (e : k → n) : Matrix n k ℂ :=
  of fun a b => if a = e b then 1 else 0

variable [Fintype n] [Fintype m] {e : k → n} {f : j → m}

lemma incl_iso (he : Function.Injective e) : Iso (incl e) := by
  ext a b
  simp [Matrix.mul_apply,incl,he.eq_iff,Matrix.one_apply,eq_comm]

lemma incl_sub (e : k → n) (f : j → m) (A : Matrix m n ℂ) :
    (incl f)ᴴ * A * incl e = A.submatrix f e := by
  ext a b
  simp [Matrix.mul_apply,incl]

variable {H : ι → Type} [∀ i, Fintype (H i)] {p : n → ι} {E : ∀ i, H i → n}

structure Sections (p : n → ι) (E : ∀ i, H i → n) : Prop where
  inj : ∀ i, Function.Injective (E i)
  part : ∀ i x, p (E i x) = i
  full : ∀ a, ∃ x, E (p a) x = a

omit [Fintype n] in
lemma Sections.proj_eq (h : Sections p E) (i : ι) :
    proj (incl (E i)) = diagonal (fun a => if p a = i then 1 else 0) := by
  ext a b
  by_cases e : p a = i
  · subst i
    obtain ⟨x,hx⟩ := h.full a
    rw [diagonal_apply,ite_eq_left (rfl : p a = p a)]
    have he (j : H (p a)) : a = E (p a) j ↔ x = j := by simpa only [hx] using (show E (p a) x = E (p a) j ↔ x = j from (h.inj (p a)).eq_iff)
    rw [IdAmp.proj,Matrix.mul_apply,Finset.sum_eq_single x]
    · simp [incl,hx,eq_comm]
    · intro j _ hj; simp [incl,he,Ne.symm hj]
    · simp
  · have he (j : H i) : a ≠ E i j := fun ha => e ((congrArg p ha).trans (h.part i j))
    simp [IdAmp.proj,Matrix.mul_apply,incl,he,diagonal_apply,e]

variable [Fintype ι]

lemma Sections.split (h : Sections p E) : Split (fun i => incl (E i)) where
  iso i := incl_iso (h.inj i)
  orth i j hij := by
    rw [h.proj_eq i,h.proj_eq j]
    ext a b
    rw [diagonal_mul,diagonal_apply,Matrix.zero_apply]
    by_cases e : p a = i
    · simp [e,hij]
    · simp [e]
  total := by
    ext a b
    simp only [Matrix.sum_apply,h.proj_eq,diagonal_apply,Matrix.one_apply]
    by_cases e : a = b <;> simp [e]

omit [Fintype ι] in
lemma Sections.blocks {K : ι → Type} [∀ i, Fintype (K i)] {q : m → ι} {F : ∀ i, K i → m}
    (h : Sections p E) (k : Sections q F) {A : Matrix m n ℂ}
    (ha : ∀ a b, q a ≠ p b → A a b = 0) (i : ι) :
    A * proj (incl (E i)) = proj (incl (F i)) * A := by
  rw [h.proj_eq,k.proj_eq]
  ext a b
  rw [diagonal_mul,mul_diagonal]
  by_cases e : q a = p b
  · rw [e,mul_comm]
  · rw [ha a b e,zero_mul,mul_zero]

end IdAmp
