module

public import IdentityAmplification.Energy

/-! Equivalence between the diagonal upper bounds and the row estimates
in the block form. We only need the strict reverse implication. -/

@[expose] public section

noncomputable section
namespace IdAmp
variable {I J : Type} [Fintype I] [Fintype J]
  {h a : I → ℝ} {m c : J → ℝ} {b : Pairing I J}

def Row (b : Pairing I J) (h : I → ℝ) (m : J → ℝ) (a : I → ℝ) (c : J → ℝ) : Prop :=
  ∀ x y, quad (h*a) (x + rep h b y) + quad (m*c) (y + rep m b.flip x) ≤ energy h m b x y

def StrictRow (b : Pairing I J) (h : I → ℝ) (m : J → ℝ) (a : I → ℝ) (c : J → ℝ) : Prop :=
  ∀ x y, 0 < energy h m b x y →
    quad (h*a) (x + rep h b y) + quad (m*c) (y + rep m b.flip x) < energy h m b x y

lemma weight_eq (ha : ∀ i, 0 < a i) (h p : I → ℝ) :
    quad h (a*p) + quad (fun i => h i * g (a i)) (a*p) = quad (h*a) p := by
  simp only [quad, ← Finset.sum_add_distrib, Pi.mul_apply, g]
  apply Finset.sum_congr rfl
  intro i _
  have := ha i
  field_simp
  ring

lemma dot_diag (h a p : I → ℝ) : dot h p (a*p) = quad (h*a) p := by
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.mul_apply]; ring

lemma to_row (hh : ∀ i, 0 < h i) (hm : ∀ j, 0 < m j)
    (ha : ∀ i, 0 < a i) (hc : ∀ j, 0 < c j) (hb : Bound b h m)
    (hw : Bound b (fun i => h i * g (a i)) (fun j => m j * g (c j))) :
    Row b h m a c := by
  intro x y
  let p := x + rep h b y
  let q := y + rep m b.flip x
  have hn := hb.nonneg (x - a*p) (y - c*q)
  rw [energy_sub hh hm, dot_diag, dot_diag] at hn
  have he : energy h m b (a*p) (c*q) ≤ quad (h*a) p + quad (m*c) q := by
    rw [energy, ← weight_eq ha, ← weight_eq hc]
    linarith only [hw (a*p) (c*q)]
  linarith only [hn, he]

lemma dot_bound (hh : ∀ i, 0 < h i) (ha : ∀ i, 0 < a i) (p x : I → ℝ) :
    2 * dot h p x ≤ quad (h*a) p + (quad h x + quad (fun i => h i * g (a i)) x) := by
  simp only [dot, quad, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.mul_apply, g]
  apply Finset.sum_le_sum
  intro i _
  have hw := hh i
  have hv := ha i
  field_simp
  nlinarith [sq_nonneg (a i * p i - x i)]

lemma strict_of_row (hh : ∀ i, 0 < h i) (hm : ∀ j, 0 < m j)
    (ha : ∀ i, 0 < a i) (ha1 : ∀ i, a i < 1) (hc : ∀ j, 0 < c j) (hc1 : ∀ j, c j < 1)
    (hr : StrictRow b h m a c) (x : I → ℝ) (y : J → ℝ) (hn : x ≠ 0 ∨ y ≠ 0) :
    2 * b x y < quad (fun i => h i * g (a i)) x + quad (fun j => m j * g (c j)) y := by
  by_cases hE : 0 < energy h m b x y
  · have t := dot_bound hh ha (x + rep h b y) x
    have s := dot_bound hm hc (y + rep m b.flip x) y
    rw [dot_add, dot_self, dot_rep hh] at t
    rw [dot_add, dot_self, dot_rep hm, LinearMap.flip_apply] at s
    have hrow := hr x y hE
    unfold energy at hrow
    linarith only [t,s,hrow]
  have hp {z : ℝ} (hz : 0 < z) (hz' : z < 1) : 0 < g z :=
    sub_pos.mpr (one_lt_inv₀ hz |>.mpr hz')
  have hx := quad_nonneg (fun i => (mul_pos (hh i) (hp (ha i) (ha1 i))).le) x
  have hy := quad_nonneg (fun j => (mul_pos (hm j) (hp (hc j) (hc1 j))).le) y
  unfold energy at hE
  rcases hn with hn|hn
  · linarith [quad_pos hh hn, quad_nonneg (fun j => (hm j).le) y]
  · linarith [quad_pos hm hn, quad_nonneg (fun i => (hh i).le) x]

end IdAmp
