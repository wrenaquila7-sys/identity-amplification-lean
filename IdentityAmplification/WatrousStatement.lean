module

public import IdentityAmplification.Basic

/-! Theorem 1 of the paper (BlockFormula) and identity amplification for
maps given by Kraus operators (IdentityFormula). The real arguments r
and t are 1/p and 1/q, so the order condition reads 0 ≤ t ≤ r ≤ 1, and
the value 0 stands for ∞. Corollary 2 for completely positive maps is in
SchurStatement. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder
namespace IdAmp

variable {n m d l : Type} [Fintype n] [Fintype m] [Fintype d] [Fintype l]

def singular (Z : Mat n) (i : n) : ℝ :=
  Real.sqrt ((posSemidef_conjTranspose_mul_self Z).1.eigenvalues i)

/-- The Schatten norm with exponent 1/r, computed from the singular values
with unnormalised trace. At r = 0 it is the largest singular value, the
operator norm. -/
def schatten (r : ℝ) (Z : Mat n) : ℝ :=
  if r = 0 then ⨆ i, singular Z i else (∑ i, singular Z i ^ r⁻¹) ^ r

/-- The supremum of schatten t (T Z) / schatten r Z over all nonzero
complex matrices Z. -/
def induced (r t : ℝ) (T : Mat n → Mat m) : ℝ :=
  ⨆ Z : {Z : Mat n // Z ≠ 0}, schatten t (T Z.1) / schatten r Z.1

def kraus (A : l → Matrix m n ℂ) (Z : Mat n) : Mat m :=
  ∑ j, A j * Z * (A j)ᴴ

/-- Theorem 1: if the Kraus operators are block diagonal (A j a b = 0
when a and b lie in different blocks), the induced norm is the largest
induced norm of the diagonal restrictions. The off-diagonal block maps
are not restricted. -/
def BlockFormula : Prop :=
  ∀ {ι l : Type} [Fintype ι] [Nonempty ι] [Fintype l]
    {H K : ι → Type} [∀ i, Fintype (H i)] [∀ i, Fintype (K i)]
    [∀ i, Nonempty (H i)] [∀ i, Nonempty (K i)]
    (A : l → Matrix (Σ i, K i) (Σ i, H i) ℂ),
    (∀ j a b, a.1 ≠ b.1 → A j a b = 0) →
    ∀ r t : ℝ, 0 ≤ t → t ≤ r → r ≤ 1 →
    induced r t (kraus A) =
      ⨆ i, induced r t (kraus fun j => (A j).submatrix (Sigma.mk i) (Sigma.mk i))

/-- Identity on the block index, T on each matrix block: id_d ⊗ T, with
the d coordinate first. -/
def amplify (d : Type) (T : Mat n → Mat m) (Z : Mat (d × n)) : Mat (d × m) :=
  of fun a b => T (Z.submatrix (Prod.mk a.1) (Prod.mk b.1)) a.2 b.2

/-- Identity (2) of the paper for a map given by finitely many Kraus
operators. -/
def IdentityFormula : Prop :=
  ∀ {n m l d : Type} [Fintype n] [Fintype m] [Fintype l] [Fintype d]
    [Nonempty n] [Nonempty m] [Nonempty d] (A : l → Matrix m n ℂ)
    (r t : ℝ), 0 ≤ t → t ≤ r → r ≤ 1 →
    induced r t (amplify d (kraus A)) = induced r t (kraus A)

end IdAmp
