module

public import IdentityAmplification.Normalize


@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexConjugate ComplexOrder
namespace IdAmp

variable {n m k : Type} [Fintype n] [Fintype m] [Fintype k]
    {P U : Mat n} {Q : Mat m} {S : Matrix n k ℂ}

structure Projector (P : Mat n) : Prop where
  herm : P.IsHermitian
  sq : P * P = P

lemma Iso.projector (h : Iso S) : Projector (proj S) where
  herm := (posSemidef_self_mul_conjTranspose S).1
  sq := by rw [proj,Matrix.mul_assoc,← Matrix.mul_assoc Sᴴ,h,Matrix.one_mul]

lemma Projector.rotated (h : Projector P) (a : Uni U) : Projector (rot U P) where
  herm := herm_rot h.herm U
  sq := by
    change embed U P * embed U P = embed U P
    rw [← Iso.embed_mul a,h.sq]

lemma Projector.diag (h : Projector P) (i : n) : (P i i).re = ∑ j, ‖P i j‖^2 := by
  rw [← row_norm,h.herm.eq,h.sq]

lemma Projector.nn (h : Projector P) (i : n) : 0 ≤ (P i i).re :=
  (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans_eq (h.diag i).symm

lemma Projector.pos (h : Projector P) {i j : n} (e : P i j ≠ 0) : 0 < (P i i).re := by
  rw [h.diag]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr e)⟩

lemma Projector.pos' (h : Projector P) {i j : n} (e : P i j ≠ 0) : 0 < (P j j).re := by
  apply h.pos (j := i)
  intro he
  apply e
  rw [← h.herm.eq,conjTranspose_apply,he,star_zero]

lemma trace_diag (P : Mat n) (x : n → ℝ) :
    (P * D x).trace.re = ∑ i, (P i i).re * x i := by
  simp [Matrix.trace,Complex.re_sum,mul_D]

lemma mean_diag (P : Mat n) (x : n → ℝ) (a : ℝ) :
    (mean a x (P * D x)).re = ∑ i, x i ^ a * ((P i i).re * x i) := by
  simp [mean,Complex.re_sum,mul_D]

lemma mean_comm (P : Mat n) (x : n → ℝ) (a : ℝ) :
    mean a x (P * D x) = mean a x (D x * P) := by
  unfold mean
  exact Finset.sum_congr rfl fun i _ => by rw [D_mul, mul_D, mul_comm (P i i)]

lemma Projector.mass_pos (h : Projector P) {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) (a : ℝ)
    {i : n} (hi : 0 < (P i i).re) (hp : 0 < x i) : 0 < (mean a x (P * D x)).re := by
  rw [mean_diag]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (Real.rpow_nonneg (hx j) _) (mul_nonneg (h.nn j) (hx j)))
    ⟨i,Finset.mem_univ _,mul_pos (Real.rpow_pos_of_pos hp _) (mul_pos hi hp)⟩

lemma Projector.trace_pos (h : Projector P) {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) {a : ℝ}
    (he : 0 < (mean a x (P * D x)).re) : 0 < (P * D x).trace.re := by
  rw [mean_diag] at he
  rw [trace_diag]
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he.ne'
  have nn (j : n) := mul_nonneg (h.nn j) (hx j)
  exact Finset.sum_pos' (fun j _ => nn j)
    ⟨i,Finset.mem_univ _,(nn i).lt_of_ne (right_ne_zero_of_mul hi).symm⟩

end IdAmp
