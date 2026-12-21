module

public import IdentityAmplification.Prep

/-! Polarisation of the block form. Working on the original pair
of spaces avoids choosing a square root or an ambient dilation. -/

@[expose] public section

noncomputable section
open scoped Classical
namespace IdAmp

abbrev Pairing (I J : Type) := (I → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ
variable {I J : Type} [Fintype I] [Fintype J]

def dot (h x y : I → ℝ) := ∑ i, h i * x i * y i

lemma dot_self (h x : I → ℝ) : dot h x x = quad h x := by
  simp [dot, quad, sq, mul_assoc]

lemma dot_add (h x y u : I → ℝ) :
    dot h (x+y) u = dot h x u + dot h y u := by
  simp [dot, mul_add, add_mul, Finset.sum_add_distrib]

lemma quad_sub (h x y : I → ℝ) :
    quad h (x-y) = quad h x + quad h y - 2 * dot h x y := by
  simp only [dot, quad, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

def rep (h : I → ℝ) (b : Pairing I J) : (J → ℝ) →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi fun i => (h i)⁻¹ • b (Pi.single i 1)

variable {h : I → ℝ} {m : J → ℝ} {b : Pairing I J}

omit [Fintype J] in
lemma dot_rep (hh : ∀ i, 0 < h i) (b : Pairing I J) (y : J → ℝ) (u : I → ℝ) :
    dot h (rep h b y) u = b u y := by
  have e : (∑ i, u i • (Pi.single i 1 : I → ℝ)) = u := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← e, map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rep, LinearMap.pi_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
  rw [mul_inv_cancel_left₀ (hh i).ne', mul_comm]

def energy (h : I → ℝ) (m : J → ℝ) (b : Pairing I J) (x : I → ℝ) (y : J → ℝ) :=
  quad h x + quad m y + 2 * b x y

lemma Bound.flip (hb : Bound b h m) : Bound b.flip m h :=
  fun x y => (hb y x).trans_eq (add_comm ..)

lemma Bound.nonneg (hb : Bound b h m) (x : I → ℝ) (y : J → ℝ) :
    0 ≤ energy h m b x y := by
  have ht := hb (-x) y
  simp only [map_neg, LinearMap.neg_apply, quad_neg] at ht
  unfold energy
  linarith

lemma energy_flip (h : I → ℝ) (m : J → ℝ) (b : Pairing I J) (x : I → ℝ) (y : J → ℝ) :
    energy m h b.flip y x = energy h m b x y := by
  simp [energy, add_comm]

lemma energy_sub (hh : ∀ i, 0 < h i) (hm : ∀ j, 0 < m j)
    (b : Pairing I J) (x : I → ℝ) (y : J → ℝ) (u : I → ℝ) (v : J → ℝ) :
    energy h m b (x-u) (y-v) = energy h m b x y + energy h m b u v -
      2 * (dot h (x + rep h b y) u + dot m (y + rep m b.flip x) v) := by
  simp only [energy, quad_sub, map_sub, LinearMap.sub_apply, dot_add, dot_rep hh, dot_rep hm,
    LinearMap.flip_apply]
  ring

lemma Bound.proj₁ (hb : Bound b h m) (hh : ∀ i, 0 < h i) (hm : ∀ j, 0 < m j)
    (x : I → ℝ) (y : J → ℝ) :
    quad h (x + rep h b y) ≤ energy h m b x y := by
  let p := x + rep h b y
  have he := hb.nonneg (x-p) (y-0)
  rw [energy_sub hh hm, dot_self] at he
  simp [energy, dot, p] at he
  unfold energy
  linarith

lemma Bound.proj₂ (hb : Bound b h m) (hh : ∀ i, 0 < h i) (hm : ∀ j, 0 < m j)
    (x : I → ℝ) (y : J → ℝ) :
    quad m (y + rep m b.flip x) ≤ energy h m b x y :=
  (hb.flip.proj₁ hm hh y x).trans_eq (energy_flip h m b x y)

end IdAmp
