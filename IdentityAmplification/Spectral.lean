module

public import IdentityAmplification.Prep
public import IdentityAmplification.WatrousStatement

/-! Spectral coordinates. Independence of the diagonalising basis is
proved entrywise, also for rectangular intertwiners. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder MatrixOrder
namespace IdAmp
variable {n m : Type}

def D (x : n → ℝ) : Mat n := diagonal (fun i => (x i : ℂ))

lemma herm_D (x : n → ℝ) : (D x).IsHermitian := by
  apply isHermitian_diagonal_of_self_adjoint
  funext i
  change star (x i : ℂ) = _
  simp

lemma pos_D {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) : (D x).PosSemidef :=
  PosSemidef.diagonal (fun i => by simpa using hx i)

variable [Fintype n] [Fintype m]

def rot (U X : Mat n) : Mat n := U * X * Uᴴ

def Uni (U : Mat n) : Prop := Uᴴ * U = 1

variable {U V X Y : Mat n}

lemma Uni.rev (h : Uni U) : U * Uᴴ = 1 := mul_eq_one_comm.mp h

lemma Uni.adj (h : Uni U) : Uni Uᴴ := by
  rw [Uni, conjTranspose_conjTranspose]
  exact h.rev

lemma Uni.one : Uni (1 : Mat n) := by simp [Uni]

lemma Uni.mul (h : Uni U) (k : Uni V) : Uni (U*V) := by
  rw [Uni, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ U, h, mul_one]
  exact k

lemma Uni.trace (h : Uni U) (X : Mat n) : (rot U X).trace = X.trace := by
  rw [rot, trace_mul_cycle, h, one_mul]

lemma Uni.unrot (h : Uni U) (X : Mat n) : rot Uᴴ (rot U X) = X := by
  simp only [rot, conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, one_mul,
    Matrix.mul_assoc, h, mul_one]

lemma Uni.rerot (h : Uni U) (X : Mat n) : rot U (rot Uᴴ X) = X := by
  simpa using h.adj.unrot X

lemma herm_rot (h : X.IsHermitian) (U : Mat n) : (rot U X).IsHermitian := by
  rw [rot, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    h.eq, Matrix.mul_assoc]

lemma spectral (h : X.IsHermitian) :
    ∃ U : Mat n, Uni U ∧ X = rot U (D h.eigenvalues) := by
  exact ⟨h.eigenvectorUnitary, h.eigenvectorUnitary.2.1, h.spectral_theorem⟩

lemma spectral_pos (h : X.PosSemidef) :
    ∃ (U : Mat n) (x : n → ℝ), Uni U ∧ (∀ i, 0 ≤ x i) ∧ X = rot U (D x) := by
  obtain ⟨U, hu, e⟩ := spectral h.1
  exact ⟨U, _, hu, h.eigenvalues_nonneg, e⟩

lemma diag_intertwine {x : n → ℝ} {y : m → ℝ} (L : Matrix n m ℂ)
    (eq : D x * L = L * D y) (f : ℝ → ℝ) : D (f ∘ x) * L = L * D (f ∘ y) := by
  ext i j
  have he := congrArg (fun M => M i j) eq
  simp only [D, diagonal_mul, mul_diagonal, Function.comp_apply] at he ⊢
  by_cases h : L i j = 0
  · simp [h]
  · rw [mul_comm] at he
    have hx := Complex.ofReal_injective (mul_left_cancel₀ h he)
    rw [hx, mul_comm]

lemma cfc_intertwine (h : X.IsHermitian) (L : Matrix n m ℂ) {y : m → ℝ}
    (eq : X * L = L * D y) (f : ℝ → ℝ) : cfc f X * L = L * D (f ∘ y) := by
  let W : Mat n := h.eigenvectorUnitary
  have hw : Uni W := h.eigenvectorUnitary.2.1
  have e : X = W * D h.eigenvalues * Wᴴ := h.spectral_theorem
  have eq' := congrArg (fun M => Wᴴ * M) eq
  change Wᴴ * (X * L) = Wᴴ * (L * D y) at eq'
  have he : Wᴴ * X = D h.eigenvalues * Wᴴ := calc
    _ = Wᴴ * (W * D h.eigenvalues * Wᴴ) := congrArg (Wᴴ * ·) e
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hw, one_mul]
  rw [← Matrix.mul_assoc, he, ← Matrix.mul_assoc Wᴴ] at eq'
  rw [Matrix.mul_assoc _ Wᴴ L] at eq'
  rw [h.cfc_eq]
  change W * D (f ∘ h.eigenvalues) * Wᴴ * L = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, diag_intertwine _ eq' f,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hw.rev, Matrix.one_mul]

lemma cfc_rot (hu : Uni U) (x : n → ℝ) (f : ℝ → ℝ) :
    cfc f (rot U (D x)) = rot U (D (f ∘ x)) := by
  have hx : rot U (D x) * U = U * D x := by rw [rot, Matrix.mul_assoc, hu, mul_one]
  have he := cfc_intertwine (herm_rot (herm_D x) U) U hx f
  change _ = U * D (f ∘ x) * Uᴴ
  rw [← he, Matrix.mul_assoc, hu.rev, mul_one]

@[simp] lemma cfc_D (x : n → ℝ) (f : ℝ → ℝ) : cfc f (D x) = D (f ∘ x) := by
  simpa [rot] using cfc_rot Uni.one x f

end IdAmp
