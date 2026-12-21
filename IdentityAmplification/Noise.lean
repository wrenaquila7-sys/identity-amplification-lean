module

public import IdentityAmplification.Transport
public import IdentityAmplification.Kraus

/-! The perturbation is a sum of products of unnormalised block traces. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder ComplexConjugate Kronecker
namespace IdAmp
variable {ι n m : Type} [Fintype ι] [Fintype n] [Fintype m] {P : Mat n} {Q : Mat m}

def depol (P : Mat n) (Q : Mat m) : Form n m where
  toFun X :=
    { toFun Y := (P * X).trace * (Q * Y).trace
      map_add' Y Z := by simp [mul_add]
      map_smul' c Y := by simp [mul_left_comm] }
  map_add' X Y := by
    ext Z
    simp [Matrix.mul_add,add_mul]
  map_smul' c X := by
    ext Z
    simp [mul_assoc]

lemma depol_apply (P X : Mat n) (Q Y : Mat m) :
    depol P Q X Y = (P * X).trace * (Q * Y).trace := rfl

lemma Projector.star (h : Projector P) (X : Mat n) :
    (P * Xᴴ).trace = conj (P * X).trace := by
  rw [starRingEnd_apply,← trace_conjTranspose,conjTranspose_mul,h.herm.eq,trace_mul_comm]

lemma Projector.real (h : Projector P) {X : Mat n} (hx : X.IsHermitian) :
    (P * X).trace.im = 0 := by
  have e := h.star X
  rw [hx.eq] at e
  have he := congrArg Complex.im e
  simp only [Complex.conj_im] at he
  linarith

lemma Projector.tr (h : Projector P) (A B : Mat n) :
    (P * (A * Bᴴ)).trace = (P * A * (P * B)ᴴ).trace := by
  rw [conjTranspose_mul,h.herm.eq,← Matrix.mul_assoc _ Bᴴ,trace_mul_cycle,← Matrix.mul_assoc P P,
    h.sq,Matrix.mul_assoc]

lemma depol_product (hp : Projector P) (hq : Projector Q) (A B : Mat n) (C D : Mat m) :
    depol P Q (A * Bᴴ) (C * Dᴴ) =
      (((P * A) ⊗ₖ (Q * D)ᴴ) * ((P * B) ⊗ₖ (Q * C)ᴴ)ᴴ).trace := by
  rw [depol_apply,hp.tr,hq.tr,conjTranspose_kronecker,conjTranspose_conjTranspose,
    ← mul_kronecker_mul,trace_kronecker,trace_mul_comm (Q * D)ᴴ]

lemma depol_positive (hp : Projector P) (hq : Projector Q) : PositiveForm (depol P Q) where
  star X Y := by rw [depol_apply,depol_apply,hp.star,hq.star,map_mul]
  cs A B C D := by simp only [depol_product hp hq]; exact frob_cs _ _

def noise (P : ι → Mat n) (Q : ι → Mat m) : Form n m :=
  ∑ i, depol (P i) (Q i)

variable {Ps : ι → Mat n} {Qs : ι → Mat m}

lemma noise_apply (X : Mat n) (Y : Mat m) :
    noise Ps Qs X Y = ∑ i, depol (Ps i) (Qs i) X Y := by
  simp only [noise,LinearMap.sum_apply]

lemma noise_positive (hp : ∀ i, Projector (Ps i)) (hq : ∀ i, Projector (Qs i)) :
    PositiveForm (noise Ps Qs) where
  star X Y := by
    simp only [noise_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ => (depol_positive (hp i) (hq i)).star _ _
  cs A B C D := by
    simp only [noise_apply,Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (depol_positive (hp i) (hq i)).cs _ _ _ _

lemma noise_rich (hp : ∀ i, Projector (Ps i)) (hq : ∀ i, Projector (Qs i)) (i : ι) :
    Rich (noise Ps Qs) (Ps i) (Qs i) := by
  intro X Y hx hy ha hb
  rw [noise_apply,Complex.re_sum]
  refine Finset.sum_pos' (fun j _ => (depol_positive (hp j) (hq j)).nonneg hx hy)
    ⟨i,Finset.mem_univ _,?_⟩
  rw [depol_apply,Complex.mul_re,(hp i).real hx.1,zero_mul,sub_zero]
  exact mul_pos ha hb

end IdAmp
