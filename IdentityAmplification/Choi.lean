module

public import IdentityAmplification.SchurStatement
public import IdentityAmplification.Induced

/-! A completely positive matrix map has a finite Kraus family.
Only positivity at the input dimension is needed in this direction. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder
namespace IdAmp
variable {n m l : Type} [Fintype n] [Fintype m] [Fintype l]

lemma gram {X : Mat n} (hx : X.PosSemidef) : ∃ G : Mat n, X = G * Gᴴ := by
  obtain ⟨U,x,_,h,e⟩ := spectral_pos hx
  exact ⟨half U x,e.trans (half_mul U U h).symm⟩

lemma matrix_units (X : Mat n) : X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ) := by
  ext i j
  simp [Matrix.sum_apply,Matrix.single_apply,ite_and]

omit [Fintype m] in
lemma kraus_single (A : l → Matrix m n ℂ) (i j : n) (a b : m) :
    kraus A (Matrix.single i j 1) a b = ∑ k, A k a i * star (A k b j) := by
  simp [kraus,Matrix.sum_apply,Matrix.mul_apply,Matrix.single_apply,ite_and,conjTranspose_apply]

def bell (n : Type) : n × n → ℂ := fun ij => if ij.1 = ij.2 then 1 else 0

omit [Fintype n] in
lemma bell_block (i j : n) :
    (vecMulVec (bell n) (star (bell n))).submatrix (Prod.mk i) (Prod.mk j) =
      Matrix.single i j 1 := by
  ext a b
  simp [vecMulVec_apply,bell,Matrix.single_apply,ite_and]
  split_ifs <;> rfl

theorem CP.kraus {T : Mat n →ₗ[ℂ] Mat m} (ht : CP T) :
    ∃ A : (n × m) → Matrix m n ℂ, (T : Mat n → Mat m) = IdAmp.kraus A := by
  obtain ⟨G,he⟩ := gram (ht _ (posSemidef_vecMulVec_self_star (bell n)))
  let A : (n × m) → Matrix m n ℂ := fun k => of fun a i => G (i,a) k
  have h (i j : n) : T (Matrix.single i j 1) = channel A (Matrix.single i j 1) := by
    ext a b
    have h' := Matrix.ext_iff.mpr he (i,a) (j,b)
    change T _ a b = IdAmp.kraus A (Matrix.single i j 1) a b
    rw [kraus_single]
    simpa only [A,amplify,of_apply,bell_block,Matrix.mul_apply,conjTranspose_apply] using h'
  refine ⟨A,?_⟩
  funext X
  change T X = channel A X
  rw [matrix_units X]
  simp only [map_sum,map_smul,h]

end IdAmp
#print axioms IdAmp.CP.kraus
