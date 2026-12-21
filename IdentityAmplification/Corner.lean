module

public import IdentityAmplification.Embed
public import IdentityAmplification.Selection

/-! Compression of bilinear forms and transport of extremizers. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder ComplexConjugate
namespace IdAmp

variable {n m j k : Type} [Fintype n] [Fintype m] [Fintype j] [Fintype k]
    {S : Matrix n k ℂ} {T : Matrix m j ℂ} {L : Form n m}

def corner (L : Form n m) (S : Matrix n k ℂ) (T : Matrix m j ℂ) : Form k j where
  toFun X :=
    { toFun Y := L (embed S X) (embed T Y)
      map_add' Y Z := by simp [embed,Matrix.mul_add,Matrix.add_mul]
      map_smul' c Y := by simp [embed] }
  map_add' X Y := by
    ext Z
    simp [embed,Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by
    ext Z
    simp [embed]

omit [Fintype n] [Fintype m] in
lemma corner_apply (L : Form n m) (S : Matrix n k ℂ) (T : Matrix m j ℂ) (X : Mat k) (Y : Mat j) :
    corner L S T X Y = L (embed S X) (embed T Y) := rfl

lemma PositiveForm.corner (hl : PositiveForm L) (hs : Iso S) (ht : Iso T) :
    PositiveForm (corner L S T) where
  star U V := by simp only [corner_apply, ← embed_star,hl.star]
  cs A B C D := by
    simp only [corner_apply,hs.embed_mul,ht.embed_mul,← embed_star]
    exact hl.cs _ _ _ _

lemma PositiveForm.scale (hl : PositiveForm L) {c : ℝ} (hc : 0 ≤ c) :
    PositiveForm ((c : ℂ) • L) where
  star U V := by simp [hl.star]
  cs A B C D := by
    simp only [LinearMap.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    linarith only [mul_le_mul_of_nonneg_left (hl.cs A B C D) hc]

lemma PositiveForm.add {K : Form n m} (hl : PositiveForm L) (hk : PositiveForm K) :
    PositiveForm (L+K) where
  star U V := by simp [hl.star,hk.star]
  cs A B C D := by
    simp only [LinearMap.add_apply,Complex.add_re]
    linarith only [hl.cs A B C D,hk.cs A B C D]

variable [Nonempty n] [Nonempty m] [Nonempty k] [Nonempty j] {r u : ℝ}

lemma gain_corner (hr : 0 ≤ r) (hu : 0 ≤ u) (hs : Iso S) (ht : Iso T) (L : Form n m) :
    gain r u (corner L S T) ≤ gain r u L := by
  apply (gain_le_iff hr hu _ _).mpr
  intro p
  exact gain_upper hr hu L ((Trial.psd hr p.1).mul_mul_conjTranspose_same S)
    ((Trial.psd hu p.2).mul_mul_conjTranspose_same T)
    ((schatten_embed hr hs _).trans (Trial.norm hr p.1))
    ((schatten_embed hu ht _).trans (Trial.norm hu p.2))

omit [Nonempty n] [Nonempty m] [Nonempty k] in
lemma Iso.recover (_hs : Iso S) {X : Mat n} (hx : X.IsHermitian) (he : proj S * X = X) :
    embed S (Sᴴ * X * S) = X := by
  have he' := congrArg conjTranspose he
  simp only [proj,conjTranspose_mul,conjTranspose_conjTranspose,hx.eq] at he'
  rw [embed,← Matrix.mul_assoc,← Matrix.mul_assoc,show S * Sᴴ * X = X from he,Matrix.mul_assoc,he']

lemma gain_of_supported (hr : 0 ≤ r) (hu : 0 ≤ u) (hl : PositiveForm L) (hs : Iso S) (ht : Iso T)
    {X : Mat n} {Y : Mat m} (hx : X.PosSemidef) (hy : Y.PosSemidef) (nx : schatten r X = 1)
    (ny : schatten u Y = 1) (px : proj S * X = X) (qy : Y * proj T = Y) :
    (L X Y).re ≤ gain r u (corner L S T) := by
  have py := congrArg conjTranspose qy
  simp only [proj,conjTranspose_mul,conjTranspose_conjTranspose,hy.1.eq] at py
  have h := (hl.corner hs ht).polar hr hu (Sᴴ * X * S) (Tᴴ * Y * T)
  rwa [← schatten_embed hr hs,← schatten_embed hu ht,corner_apply,hs.recover hx.1 px,
    ht.recover hy.1 py,nx,ny,mul_one,mul_one] at h

end IdAmp
