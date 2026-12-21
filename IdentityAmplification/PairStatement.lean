module

public import IdentityAmplification.Weights

/-! Section 2 of the paper. Normalise the maximum to 1 and use
eigenbases of both positive inputs. Λ(U,V) = tr(T(U) V)/M uses the
actual input U, absorbing the paper's transpose into the first slot. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexConjugate
namespace IdAmp

abbrev Form (n m : Type) := Mat n →ₗ[ℂ] Mat m →ₗ[ℂ] ℂ

variable {n m : Type} [Fintype n] [Fintype m]

/-- The adjoint identity and the two-square test, two properties of
the trace form of a completely positive map. -/
structure PositiveForm (L : Form n m) : Prop where
  star : ∀ U V, L Uᴴ Vᴴ = conj (L U V)
  cs : ∀ A B : Mat n, ∀ C D : Mat m,
    2 * (L (A * Bᴴ) (C * Dᴴ)).re ≤ (L (A * Aᴴ) (D * Dᴴ)).re + (L (B * Bᴴ) (C * Cᴴ)).re

/-- Global maximum over Hermitian tests, specified before taking
any variations. No response equation or differentiability is assumed. -/
structure Maximum (L : Form n m) (s t : ℝ) (x : n → ℝ) (y : m → ℝ) : Prop
    extends PositiveForm L where
  sx : 1 < s
  ty : 1 < t
  orders : (s - 1) * (t - 1) < 1
  testX : Test s x
  testY : Test t y
  value : L (D x) (D y) = 1
  bound : ∀ U V, U.IsHermitian → V.IsHermitian → (L U V).re ≤ testNorm s U * testNorm t V

/-- Lemma 4 of the paper (strict mixed estimate), in the convention above,
for every form L with a global maximizing pair (Maximum), including
singular tests on their active supports. The weights E and rev E use
the column and row eigenvalue respectively. -/
def MixedEstimate : Prop :=
  ∀ {n m : Type} [Fintype n] [Fintype m] (L : Form n m)
    (s t : ℝ) (x : n → ℝ) (y : m → ℝ), Maximum L s t x y →
    ∀ U V, Active x U → Active y V → mean (s-1) x U = 0 → mean (t-1) y V = 0 →
    U ≠ 0 → V ≠ 0 →
    ‖L U V‖^2 < wt (E (s-1) x) U * wt (rev (E (t-1) y)) V

/-- An intertwining pair of projections respecting the active supports has
common mass 0 or 1. In particular the two answers agree. -/
def SelectsBlock : Prop :=
  ∀ {n m : Type} [Fintype n] [Fintype m] (L : Form n m)
    (s t : ℝ) (x : n → ℝ) (y : m → ℝ), Maximum L s t x y →
    ∀ P : Mat n, ∀ Q : Mat m, P.IsHermitian → P * P = P → Q.IsHermitian → Q * Q = Q →
    (∀ U V, L (P * U) V = L U (V * Q)) →
    Active x (P * D x) → Active y (D y * Q) →
    (mean (s-1) x (P * D x) = 0 ∧ mean (t-1) y (D y * Q) = 0) ∨
    (mean (s-1) x (P * D x) = 1 ∧ mean (t-1) y (D y * Q) = 1)

end IdAmp
