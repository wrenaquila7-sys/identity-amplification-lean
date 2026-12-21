module

public import IdentityAmplification.Polar

/-! Extending a matrix by zero in any isometric copy of its space. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder
namespace IdAmp

variable {n k j : Type} [Fintype n] [Fintype k] [Fintype j]

def Iso (S : Matrix n k ℂ) : Prop := Sᴴ * S = 1

def embed (S : Matrix n k ℂ) (X : Mat k) : Mat n := S * X * Sᴴ

def proj (S : Matrix n k ℂ) : Mat n := S * Sᴴ

variable {S : Matrix n k ℂ} {V : Matrix k j ℂ}

omit [Fintype j] in
lemma Iso.mul (h : Iso S) (hv : Iso V) : Iso (S * V) := by
  rw [Iso,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ _ S,h,Matrix.mul_one]
  exact hv

omit [Fintype n] in
lemma embed_comp (S : Matrix n k ℂ) (V : Matrix k j ℂ) (X : Mat j) :
    embed S (embed V X) = embed (S * V) X := by
  simp only [embed,conjTranspose_mul,Matrix.mul_assoc]

omit [Fintype n] in
lemma embed_star (S : Matrix n k ℂ) (X : Mat k) :
    (embed S X)ᴴ = embed S Xᴴ := by
  simp only [embed,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [Fintype n] in
lemma herm_embed (S : Matrix n k ℂ) {X : Mat k} (hx : X.IsHermitian) :
    (embed S X).IsHermitian := by rw [IsHermitian,embed_star,hx.eq]

lemma Iso.embed_mul (h : Iso S) (X Y : Mat k) :
    embed S (X * Y) = embed S X * embed S Y := by
  simp only [embed,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Sᴴ S,h,Matrix.one_mul]

lemma Iso.trace (h : Iso S) (X : Mat k) : (embed S X).trace = X.trace := by
  rw [embed,trace_mul_cycle,h,Matrix.one_mul]

lemma Iso.cfc_D (h : Iso S) (x : k → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    cfc f (embed S (D x)) = embed S (D (f ∘ x)) := by
  let X := embed S (D x)
  have e : X * S = S * D x := by rw [show X = embed S (D x) from rfl,embed,Matrix.mul_assoc,h,Matrix.mul_one]
  have hx := herm_embed S (herm_D x)
  have e' : X * (1 - proj S) = (1 - proj S) * D (0 : n → ℝ) := by
    rw [Matrix.mul_sub,Matrix.mul_one,proj,← Matrix.mul_assoc,e]
    simp [X,embed,D]
  have he := cfc_intertwine hx _ e' f
  rw [Matrix.mul_sub,Matrix.mul_one,proj,← Matrix.mul_assoc,cfc_intertwine hx _ e f] at he
  exact sub_eq_zero.mp (show _ = (0 : Mat n) by simpa [embed,D,Function.comp_def,hf] using he)

lemma Iso.trace_cfc (h : Iso S) {X : Mat k} (hx : X.IsHermitian) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (cfc f (embed S X)).trace = (cfc f X).trace := by
  obtain ⟨V,hv,e⟩ := spectral hx
  rw [e,cfc_rot hv,hv.trace]
  unfold rot
  rw [show V * D hx.eigenvalues * Vᴴ = embed V (D hx.eigenvalues) from rfl,embed_comp,
    (h.mul hv).cfc_D _ _ hf,(h.mul hv).trace]

lemma schatten_embed [Nonempty n] [Nonempty k] {r : ℝ} (hr : 0 ≤ r) (h : Iso S) (X : Mat k) :
    schatten r (embed S X) = schatten r X := by
  apply size_congr (singular_nonneg _) (singular_nonneg _) _ hr
  intro p hp
  rw [mass_singular,mass_singular,embed_star,← h.embed_mul,
    h.trace_cfc (posSemidef_conjTranspose_mul_self X).1 _ (by simp [Real.zero_rpow hp.ne'])]

end IdAmp
