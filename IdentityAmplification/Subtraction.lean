module

public import IdentityAmplification.Minima

/-! Subtracting the minima (Section 3.5 of the paper), for the case
β > 1 of Lemma 6 written with κ = 1/β. Subtraction takes place entirely
in the original two spaces, without an auxiliary isometry. -/

@[expose] public section

noncomputable section
namespace IdAmp
variable {I J : Type} [Fintype I] [Fintype J]
  {h u a : I → ℝ} {m v c : J → ℝ} {b : Pairing I J} {α κ : ℝ}

lemma compressed (hr : Row b h m a (1-c)) : Supports (rep h b) (h*a) (m*c) := by
  intro z
  have t := hr 0 z
  rw [quad_compl] at t
  simp [energy] at t
  linarith only [t]

lemma remainder (hm : ∀ j, 0 < m j) (h : I → ℝ) (b : Pairing I J) (x : I → ℝ) (y : J → ℝ) :
    energy h m b x y - quad m (y + rep m b.flip x) = quad h x - quad m (rep m b.flip x) := by
  have e : quad m (y + rep m b.flip x) = quad m y + quad m (rep m b.flip x) +
      2*b x y := by
    have ht := quad_sub m (rep m b.flip x) (-y)
    rw [sub_neg_eq_add, quad_neg, add_comm (rep _ _ _)] at ht
    have hn : dot m (rep m b.flip x) (-y) = -(b x y) := by
      rw [dot_rep hm, LinearMap.flip_apply, map_neg]
    linarith
  rw [energy,e]
  ring

lemma diff_row (hm : ∀ j, 0 < m j) (hr : Row b h m a (1-c))
    (x : I → ℝ) (y z : J → ℝ) :
    quad (h*a) ((x + rep h b y) + rep h b z) -
    quad (m*c) ((y + rep m b.flip x) + z) ≤
    energy h m b x y - quad m (y + rep m b.flip x) := by
  have t := hr x (y+z)
  rw [quad_compl, map_add, ← add_assoc, add_right_comm y z] at t
  have e := (remainder hm h b x (y+z)).trans (remainder hm h b x y).symm
  rw [add_right_comm y z] at e
  linarith only [e,t]

lemma diff_proj (hh : ∀ i, 0 < h i) (hm : ∀ j, 0 < m j) (hb : Bound b h m)
    (x : I → ℝ) (y z : J → ℝ) :
    quad h ((x + rep h b y) + rep h b z) - quad m ((y + rep m b.flip x) + z) ≤
    energy h m b x y - quad m (y + rep m b.flip x) := by
  have t := hb.proj₁ hh hm x (y+z)
  rw [map_add, ← add_assoc] at t
  have e := (remainder hm h b x (y+z)).trans (remainder hm h b x y).symm
  rw [add_right_comm y z] at e
  linarith only [e,t]

theorem subtract_minima (ha : 0 < α) (hak : α < κ) (hk : κ < 1)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hh : ∀ i, 0 < h i) (hm : ∀ j, 0 < m j)
    (hb : Bound b h m)
    (hA : Row b h m (A α ∘ u) (1 - A κ ∘ v))
    (hB : Row b h m (B α ∘ u) (1 - B κ ∘ v)) :
    StrictRow b h m (K α ∘ u) (1 - K κ ∘ v) := by
  intro x y he
  let p := x + rep h b y
  let q := y + rep m b.flip x
  let z := (center κ ∘ v) * q
  have h1 := diff_row hm hA x y (2 • z)
  have h2 := diff_row hm hB x y (-(2 • z))
  have h3 := diff_proj hh hm hb x y (-(2 • z))
  simp only [map_neg, map_nsmul, ← sub_eq_add_neg] at h1 h2 h3
  have hi := cost_ge ha (hak.trans hk) hu hh p (rep h b z)
  have hj : cost m v κ q z = 4 * quad (m * (K κ ∘ v)) q :=
    cost_min (ha.trans hak) hk hv m q
  unfold cost at hi hj
  rw [quad_compl]
  have hp := hb.proj₂ hh hm x y
  by_cases hq : q = 0
  · have h0 : z = 0 := by simp [z,hq]
    have hr : quad (h * (R α ∘ u)) (rep h b z) = quad (m * (R κ ∘ v)) z := by
      simp [h0]
    have hs : quad m q < energy h m b x y := by simpa [hq] using he
    linarith only [h1,h2,h3,hi,hj,hr,hs]
  · have hr : quad (h * (R α ∘ u)) (rep h b z) < quad (m * (R κ ∘ v)) z :=
      strict_R ha hak hk hu hv hh hm _ (compressed hA) (compressed hB)
        (center_ne (ha.trans hak) hk hv hq)
    linarith only [h1,h2,h3,hi,hj,hr,hp]

end IdAmp
