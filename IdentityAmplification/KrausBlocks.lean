module

public import IdentityAmplification.Boundary
public import IdentityAmplification.Induced

/-! Kraus maps restricted to arbitrary direct summands. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical
namespace IdAmp

variable {ι n m j k l : Type} [Fintype ι] [Fintype n] [Fintype m] [Fintype l]
    [Fintype j] [Fintype k] {A : l → Matrix m n ℂ}

lemma pair_intertwines {P : Mat n} {Q : Mat m} (h : ∀ a, A a * P = Q * A a) :
    Intertwines (pair A) P Q := by
  intro X Y
  rw [pair_sum,pair_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.mul_assoc,h i,← Matrix.mul_assoc _ Y Q,trace_mul_comm _ Q]
  simp only [Matrix.mul_assoc]

lemma pair_restrict (S : Matrix n k ℂ) (T : Matrix m j ℂ) (A : l → Matrix m n ℂ) :
    corner (pair A) S T = pair (fun a => Tᴴ * A a * S) := by
  refine LinearMap.ext fun X => LinearMap.ext fun Y => ?_
  rw [corner_apply,pair_sum,pair_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [embed,embed,← Matrix.mul_assoc _ _ Tᴴ,trace_mul_comm _ Tᴴ]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

variable [Nonempty ι] [Nonempty n] [Nonempty m]
    {H K : ι → Type} [∀ i, Fintype (H i)] [∀ i, Fintype (K i)]
    [∀ i, Nonempty (H i)] [∀ i, Nonempty (K i)]
    {S : ∀ i, Matrix n (H i) ℂ} {T : ∀ i, Matrix m (K i) ℂ} {r t : ℝ}

theorem induced_blocks (hs : Split S) (ht : Split T)
    (h : ∀ i a, A a * proj (S i) = proj (T i) * A a)
    (ht0 : 0 ≤ t) (e : t ≤ r) (hr : r ≤ 1) :
    induced r t (kraus A) = ⨆ i, induced r t (kraus fun a => (T i)ᴴ * A a * S i) := by
  have hr0 := ht0.trans e
  have ht1 := e.trans hr
  simp_rw [induced_eq_gain hr0 ht0 ht1]
  rw [gain_blocks (pair_positive A) hs ht (fun i => pair_intertwines (h i))
    hr0 hr (sub_nonneg.mpr ht1) (by linarith) (by linarith)]
  simp_rw [pair_restrict]

end IdAmp
