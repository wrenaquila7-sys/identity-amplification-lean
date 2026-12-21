module

public import IdentityAmplification.PairStatement

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder ComplexConjugate
namespace IdAmp

variable {n m l : Type} [Fintype n] [Fintype m] [Fintype l]

def traceForm (T : Mat n →ₗ[ℂ] Mat m) : Form n m where
  toFun X :=
    { toFun Y := (T X * Y).trace
      map_add' Y Z := by rw [Matrix.mul_add,trace_add]
      map_smul' c Y := by rw [Matrix.mul_smul,trace_smul]; rfl }
  map_add' X Y := by
    ext Z
    simp [Matrix.add_mul]
  map_smul' c X := by
    ext Z
    simp

def channel (A : l → Matrix m n ℂ) : Mat n →ₗ[ℂ] Mat m where
  toFun := kraus A
  map_add' X Y := by simp [kraus, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp [kraus, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

def pair (A : l → Matrix m n ℂ) := traceForm (channel A)

lemma pair_def (A : l → Matrix m n ℂ) (X : Mat n) (Y : Mat m) :
    pair A X Y = (kraus A X * Y).trace := rfl

lemma pair_sum (A : l → Matrix m n ℂ) (X : Mat n) (Y : Mat m) :
    pair A X Y = ∑ i, (A i * X * (A i)ᴴ * Y).trace := by
  rw [pair_def,kraus,Matrix.sum_mul,Matrix.trace_sum]

omit [Fintype m] in
lemma kraus_pos (A : l → Matrix m n ℂ) {X : Mat n} (hx : X.PosSemidef) :
    (kraus A X).PosSemidef := by
  open scoped MatrixOrder in
    exact (Finset.sum_nonneg fun i _ => (hx.mul_mul_conjTranspose_same (A i)).nonneg).posSemidef

lemma trace_star (A : Matrix m n ℂ) (X : Mat n) (Y : Mat m) :
    (A * Xᴴ * Aᴴ * Yᴴ).trace = conj (A * X * Aᴴ * Y).trace := by
  rw [starRingEnd_apply, ← trace_conjTranspose]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose]
  rw [trace_mul_comm Yᴴ]
  simp only [Matrix.mul_assoc]

lemma frob_nonneg (Z : Matrix m n ℂ) : 0 ≤ (Z * Zᴴ).trace.re := by
  have h := (posSemidef_self_mul_conjTranspose Z).trace_nonneg
  exact h.1

lemma frob_cs (X Y : Matrix m n ℂ) :
    2 * (X * Yᴴ).trace.re ≤ (X * Xᴴ).trace.re + (Y * Yᴴ).trace.re := by
  have h := frob_nonneg (X-Y)
  have he : (Y * Xᴴ).trace.re = (X * Yᴴ).trace.re := by
    have e := trace_conjTranspose (X * Yᴴ)
    rw [conjTranspose_mul,conjTranspose_conjTranspose] at e
    rw [e,Complex.star_def,Complex.conj_re]
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, Complex.sub_re, he] at h
  linarith

lemma pair_product (K : Matrix m n ℂ) (A B : Mat n) (C D : Mat m) :
    (K * (A*Bᴴ) * Kᴴ * (C*Dᴴ)).trace = ((Dᴴ*K*A) * (Cᴴ*K*B)ᴴ).trace := by
  rw [← Matrix.mul_assoc _ C Dᴴ, trace_mul_comm _ Dᴴ]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem pair_positive (A : l → Matrix m n ℂ) : PositiveForm (pair A) where
  star X Y := by
    simp only [pair_sum,map_sum,trace_star]
  cs B C D E := by
    simp only [pair_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, pair_product]
    exact Finset.sum_le_sum fun i _ => frob_cs _ _

end IdAmp
