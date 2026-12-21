module

public import IdentityAmplification.Comparison
public import IdentityAmplification.Response

/-! Real coordinates of a complex matrix. Every entry weight is repeated
for its real and imaginary parts. -/

@[expose] public section

noncomputable section
open Matrix Real
open scoped Classical
namespace IdAmp

abbrev Coord (n : Type) := n × n × Bool
variable {n m : Type}

def readM (n : Type) : (Coord n → ℝ) →ₗ[ℝ] Mat n where
  toFun z := of fun i j => ⟨z (i,j,false), z (i,j,true)⟩
  map_add' := by intros; rfl
  map_smul' := by intros; ext i j; apply Complex.ext <;> simp [Complex.real_smul, Complex.mul_re, Complex.mul_im]

lemma readM_apply (z : Coord n → ℝ) (i j : n) :
    readM n z i j = ⟨z (i,j,false), z (i,j,true)⟩ := rfl

def vec (U : Mat n) (i : Coord n) : ℝ :=
  if i.2.2 then (U i.1 i.2.1).im else (U i.1 i.2.1).re

@[simp] lemma read_vec (U : Mat n) : readM n (vec U) = U := rfl

lemma vec_ne {U : Mat n} (hu : U ≠ 0) : vec U ≠ 0 := by
  intro e
  apply hu
  rw [← read_vec U, e, map_zero]

def repeatW (w : n → n → ℝ) (i : Coord n) := w i.1 i.2.1

lemma quad_coord [Fintype n] (w : n → n → ℝ) (z : Coord n → ℝ) :
    quad (repeatW w) z = wt w (readM n z) := by
  simp only [quad, repeatW, Fintype.sum_prod_type, Fintype.sum_bool, wt, readM_apply,
    ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def realPair (L : Form n m) (X : Mat n →ₗ[ℂ] Mat n) (Y : Mat m →ₗ[ℂ] Mat m) :
    Pairing (Coord n) (Coord m) :=
  let T := fun p q => (L (X (readM n p)) (Y (readM m q))).re
  { toFun := fun p =>
      { toFun := T p
        map_add' := by intros; simp [T]
        map_smul' := by
          intro r q
          change (L _ (Y (readM m (r • q)))).re = r * (L _ (Y (readM m q))).re
          rw [map_smul, real_mat_smul, map_smul, map_smul, smul_eq_mul]
          simp [Complex.mul_re] }
    map_add' := by intros; ext; simp [T]
    map_smul' := by
      intro r p
      ext q
      change (L (X (readM n (r • p))) (Y (readM m q))).re = r * (L (X (readM n p)) _).re
      rw [map_smul, real_mat_smul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      simp [Complex.mul_re] }

lemma realPair_apply (L : Form n m) (X : Mat n →ₗ[ℂ] Mat n) (Y : Mat m →ₗ[ℂ] Mat m)
    (p : Coord n → ℝ) (q : Coord m → ℝ) :
    realPair L X Y p q = (L (X (readM n p)) (Y (readM m q))).re := rfl

end IdAmp
