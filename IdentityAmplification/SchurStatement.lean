module

public import IdentityAmplification.WatrousStatement

/-! The entire finite-dimensional Corollary 2, using positivity at
all matrix levels as the definition of complete positivity. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder
namespace IdAmp
variable {n m d : Type}

/-- Complete positivity: for every finite type d, amplify d T maps
positive semidefinite matrices to positive semidefinite matrices. -/
def CP (T : Mat n →ₗ[ℂ] Mat m) : Prop :=
  ∀ {d : Type} [Fintype d] (X : Mat (d × n)), X.PosSemidef → (amplify d T X).PosSemidef

/-- Schur multiplication by C on the d coordinate, tensored with T: the
(a, b) entry is C a.1 b.1 times the (a, b) entry of amplify d T X.
The d coordinate comes first. -/
def schur (C : Mat d) (T : Mat n → Mat m) (X : Mat (d × n)) : Mat (d × m) :=
  of fun a b => C a.1 b.1 * amplify d T X a b

/-- Identity (3) of Corollary 2: for completely positive T and positive
semidefinite C, the induced norm of schur C T is the largest diagonal
entry of C (real, since C is positive semidefinite) times that of T. -/
def SchurFormula : Prop :=
  ∀ {n m d : Type} [Fintype n] [Fintype m] [Fintype d] [Nonempty n] [Nonempty m] [Nonempty d]
    (T : Mat n →ₗ[ℂ] Mat m), CP T → ∀ C : Mat d, C.PosSemidef →
    ∀ r t : ℝ, 0 ≤ t → t ≤ r → r ≤ 1 →
    induced r t (schur C T) = (⨆ i, (C i i).re) * induced r t T

/-- Identity (2) of Corollary 2: amplification by the identity on a
nonempty finite type d does not change the induced norm of a completely
positive map. -/
def AmplificationFormula : Prop :=
  ∀ {n m d : Type} [Fintype n] [Fintype m] [Fintype d] [Nonempty n] [Nonempty m] [Nonempty d]
    (T : Mat n →ₗ[ℂ] Mat m), CP T → ∀ r t : ℝ, 0 ≤ t → t ≤ r → r ≤ 1 →
    induced r t (amplify d T) = induced r t T

end IdAmp
