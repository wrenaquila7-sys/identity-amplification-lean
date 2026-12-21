module

public import IdentityAmplification.Coordinates
public import IdentityAmplification.IdWeights
public import IdentityAmplification.Curvature
public import IdentityAmplification.TwoSquares

/-! Apply strict comparison to the projected bilinear form. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical
namespace IdAmp

variable {n m : Type} [Fintype n] [Fintype m] {L : Form n m}
    {s t : ℝ} {x : n → ℝ} {y : m → ℝ}

def ratios (x : n → ℝ) : Coord n → ℝ := repeatW fun i j => nz x j / nz x i

omit [Fintype n] in
lemma ratios_pos (x : n → ℝ) (i : Coord n) : 0 < ratios x i := div_pos (nz_pos x _) (nz_pos x _)

lemma Maximum.additive (hl : Maximum L s t x y) (U : Mat n) (V : Mat m)
    (hu : Active x U) (hv : Active y V) (cx : mean (s-1) x U = 0) (cy : mean (t-1) y V = 0)
    (hne : U ≠ 0 ∨ V ≠ 0) :
    2 * (L U V).re < wt (E (s-1) x) U + wt (rev (E (t-1) y)) V := by
  let b := realPair L (project s x) (project t y)
  have ha := sub_pos.mpr hl.sx
  have hd := sub_pos.mpr hl.ty
  have h0 : Bound b (repeatW (H (s-1) x)) (repeatW (H (t-1) y)) := by
    intro p q
    rw [quad_coord,quad_coord]
    exact (hl.curvature (proj_active hl.testX _) (proj_active hl.testY _)
      (proj_mean hl.sx hl.testX _) (proj_mean hl.ty hl.testY _)).trans
      (add_le_add (proj_H hl.sx hl.testX (readM _ p)) (proj_H hl.ty hl.testY (readM _ q)))
  have hA : Bound b (repeatW (C (s-1) x)) (repeatW (C (t-1) y)) := by
    intro p q
    rw [quad_coord,quad_coord]
    exact (hl.square_bound (proj_active hl.testX _) (proj_active hl.testY _)).trans
      (add_le_add (proj_C hl.sx hl.testX (readM _ p)) (proj_C hl.ty hl.testY (readM _ q)))
  have hB : Bound b (repeatW (rev (C (s-1) x))) (repeatW (rev (C (t-1) y))) := by
    intro p q
    rw [quad_coord,quad_coord]
    exact (hl.square_bound' (proj_active hl.testX _) (proj_active hl.testY _)).trans
      (add_le_add (proj_revC hl.sx hl.testX (readM _ p)) (proj_revC hl.ty hl.testY (readM _ q)))
  have e := strict_comparison _ _ (ratios x) (repeatW (H (s-1) x))
    (ratios y) (repeatW (H (t-1) y)) b ha hd hl.orders (ratios_pos x) (ratios_pos y)
    (fun _ => H_pos ha _ _ _) (fun _ => H_pos hd _ _ _) h0
  simp only [ratios,repeatW,HC ha,HC hd,HC' ha,HC' hd,HE ha,HE' hd] at e
  have h := e hA hB (vec U) (vec V) (hne.imp vec_ne vec_ne)
  change 2 * realPair L (project s x) (project t y) (vec U) (vec V) <
    quad (repeatW (E (s-1) x)) (vec U) + quad (repeatW (rev (E (t-1) y))) (vec V) at h
  rwa [quad_coord, quad_coord, realPair_apply, read_vec, read_vec, proj_eq hu cx, proj_eq hv cy] at h

end IdAmp
#print axioms IdAmp.Maximum.additive
