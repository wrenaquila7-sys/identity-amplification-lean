module

public import IdentityAmplification.Blocks
public import IdentityAmplification.SchurStatement

/-! Action of a sum of block-diagonal Kraus operators, including
the off-diagonal blocks. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder
namespace IdAmp

variable {d n m l : Type}

def directSum (A : d → Matrix m n ℂ) : Matrix (d × m) (d × n) ℂ :=
  of fun i j => if i.1 = j.1 then A i.1 i.2 j.2 else 0

lemma directSum_sub (A : d → Matrix m n ℂ) (i : d) :
    (directSum A).submatrix (Prod.mk i) (Prod.mk i) = A i := by
  ext; simp [directSum]

variable [Fintype d] [Fintype n] [Fintype l]

lemma directSum_apply (A : d → Matrix m n ℂ) (X : Mat (d × n)) (a b : d × m) :
    (directSum A * X * (directSum A)ᴴ) a b =
      (A a.1 * X.submatrix (Prod.mk a.1) (Prod.mk b.1) * (A b.1)ᴴ) a.2 b.2 := by
  simp [directSum,Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,apply_ite (starRingEnd ℂ)]

def family (G : Mat d) (A : l → Matrix m n ℂ) (k : d × l) (i : d) : Matrix m n ℂ :=
  G i k.1 • A k.2

lemma family_action (G : Mat d) (A : l → Matrix m n ℂ) (i j : d) (X : Mat n) :
    (∑ k, family G A k i * X * (family G A k j)ᴴ) = (G * Gᴴ) i j • kraus A X := by
  rw [Matrix.mul_apply,Finset.sum_smul,Fintype.sum_prod_type]
  simp only [conjTranspose_apply,kraus,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [family,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm (star (G j a))]

lemma schur_kraus (G : Mat d) (A : l → Matrix m n ℂ) :
    schur (G * Gᴴ) (kraus A) = kraus (fun k => directSum (family G A k)) := by
  funext X
  ext a b
  have h := family_action G A a.1 b.1 (X.submatrix (Prod.mk a.1) (Prod.mk b.1))
  have e := Matrix.ext_iff.mpr h a.2 b.2
  rw [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at e
  rw [kraus,Matrix.sum_apply]
  simp only [directSum_apply]
  exact e.symm

lemma amplify_kraus (d : Type) [Fintype d] (A : l → Matrix m n ℂ) :
    amplify d (kraus A) = kraus (fun k => directSum fun _ => A k) := by
  funext X
  ext a b
  rw [kraus,Matrix.sum_apply]
  simp only [directSum_apply,amplify,of_apply,kraus,Matrix.sum_apply]

lemma CP_channel (A : l → Matrix m n ℂ) : CP (channel A) := by
  intro d _ X hx
  change (amplify d (kraus A) X).PosSemidef
  rw [amplify_kraus]
  exact kraus_pos _ hx

end IdAmp
