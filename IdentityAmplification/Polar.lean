module

public import IdentityAmplification.Gain

/-! Polarisation of both SVDs. Unit positive tests suffice. -/

@[expose] public section

noncomputable section
open Matrix Real
open scoped Classical ComplexOrder
namespace IdAmp
variable {n m : Type} [Fintype n] [Fintype m] {L : Form n m}

def half (U : Mat n) (x : n → ℝ) := U * rootD x

lemma half_mul (U V : Mat n) {x : n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    half U x * (half V x)ᴴ = U * D x * Vᴴ := by
  rw [half,half,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc U,rootD_sq hx]

lemma PositiveForm.nonneg (hl : PositiveForm L) {X : Mat n} {Y : Mat m}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (L X Y).re := by
  obtain ⟨U,x,hU,hx,rfl⟩ := spectral_pos hX
  obtain ⟨V,y,hV,hy,rfl⟩ := spectral_pos hY
  have h := hl.cs (-half U x) (half U x) (half V y) (half V y)
  simp only [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, map_neg, LinearMap.neg_apply,
    Complex.neg_re,half_mul _ _ hx,half_mul _ _ hy] at h
  unfold rot
  linarith

variable [Nonempty n] [Nonempty m] {r u : ℝ}

lemma PositiveForm.gain_nonneg (hl : PositiveForm L) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    0 ≤ gain r u L := by
  obtain ⟨p,he,_⟩ := gain_attained hr hu L
  rw [he]
  exact hl.nonneg (Trial.psd hr p.1) (Trial.psd hu p.2)

lemma PositiveForm.polar (hl : PositiveForm L) (hr : 0 ≤ r) (hu : 0 ≤ u) (X : Mat n) (Y : Mat m) :
    (L X Y).re ≤ gain r u L * (schatten r X * schatten u Y) := by
  obtain ⟨U,V,hU,hV,e⟩ := svd X
  obtain ⟨P,Q,hP,hQ,f⟩ := svd Y
  have hx := singular_nonneg X
  have hy := singular_nonneg Y
  have h := hl.cs (half U (singular X)) (half V (singular X)) (half P (singular Y)) (half Q (singular Y))
  rw [half_mul _ _ hx, half_mul _ _ hy, half_mul _ _ hx,half_mul _ _ hy,half_mul _ _ hx,
    half_mul _ _ hy] at h
  conv_lhs => rw [e,f]
  have huq := gain_weighted hr hu L hU hQ hx hy
  have hvp := gain_weighted hr hu L hV hP hx hy
  rw [schatten_size,schatten_size]
  unfold rot at huq hvp
  linarith only [h,huq,hvp]

lemma PositiveForm.gain_bound (hl : PositiveForm L) (hr : 0 ≤ r) (hu : 0 ≤ u) (c : ℝ) :
    gain r u L ≤ c ↔ ∀ X Y, (L X Y).re ≤ c * (schatten r X * schatten u Y) := by
  refine ⟨fun h X Y => (hl.polar hr hu X Y).trans
    (mul_le_mul_of_nonneg_right h (mul_nonneg (schatten_nonneg hr X) (schatten_nonneg hu Y))),
    fun h => (gain_le_iff hr hu L c).mpr fun p => ?_⟩
  simpa only [score,Trial.norm hr,Trial.norm hu,mul_one] using
    h (Trial.test r p.1) (Trial.test u p.2)

end IdAmp
