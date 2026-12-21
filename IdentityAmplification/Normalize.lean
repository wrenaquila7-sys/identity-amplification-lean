module

public import IdentityAmplification.Corner

/-! From an attained global maximum to Maximum in the two eigenbases. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical
namespace IdAmp

variable {n m : Type} [Fintype n] [Fintype m] {L : Form n m} {r u : ℝ}

structure Interior (r u : ℝ) : Prop where
  rpos : 0 < r
  rlt : r < 1
  upos : 0 < u
  ult : u < 1
  strict : 1 < r + u

lemma Interior.prod (h : Interior r u) : (r⁻¹-1) * (u⁻¹-1) < 1 := by
  have hr := h.rpos
  have hu := h.upos
  field_simp
  linarith [h.strict]

def basisForm (L : Form n m) (U : Mat n) (V : Mat m) (c : ℝ) :=
  (c : ℂ) • corner L U V

lemma basis_apply (L : Form n m) (U X : Mat n) (V Y : Mat m) (c : ℝ) :
    basisForm L U V c X Y = c * L (rot U X) (rot V Y) := rfl

lemma basis_real (L : Form n m) (U X : Mat n) (V Y : Mat m) (c : ℝ) :
    (basisForm L U V c X Y).re = c * (L (rot U X) (rot V Y)).re := by
  simp [basis_apply]

lemma Interior.normalize [Nonempty n] [Nonempty m] (h : Interior r u)
    (hl : PositiveForm L) (hg : 0 < gain r u L) {p : Trial n × Trial m}
    (he : gain r u L = score r u L p) :
    Maximum (basisForm L p.1.1.val p.2.1.val (gain r u L)⁻¹) r⁻¹ u⁻¹
      (Trial.weights r p.1) (Trial.weights u p.2) := by
  have ar := h.rpos
  have au := h.upos
  have hr := ar.le
  have hu := au.le
  have hx := Trial.valid hr p.1
  have hy := Trial.valid hu p.2
  have hU : Iso p.1.1.val := p.1.1.property
  have hV : Iso p.2.1.val := p.2.1.property
  have hk := (hl.corner hU hV).scale (inv_pos.mpr hg).le
  refine ⟨hk,one_lt_inv₀ ar |>.mpr h.rlt,one_lt_inv₀ au |>.mpr h.ult,h.prod,
    ⟨hx.1,(unit_mass ar hx.1).mp hx.2⟩,⟨hy.1,(unit_mass au hy.1).mp hy.2⟩,?_,?_⟩
  · apply Complex.ext
    · rw [basis_real,Complex.one_re]
      change _ * score _ _ _ _ = _
      rw [← he,inv_mul_cancel₀ hg.ne']
    · rw [basisForm,hk.im_zero (herm_D _) (herm_D _),Complex.one_im]
  · intro X Y hX hY
    rw [basis_real, ← schatten_herm (inv_pos.mpr ar) hX, ← schatten_herm (inv_pos.mpr au) hY,
      inv_inv,inv_inv,inv_mul_le_iff₀ hg]
    have ht := hl.polar hr hu (embed p.1.1.val X) (embed p.2.1.val Y)
    rwa [schatten_embed hr hU,schatten_embed hu hV] at ht

end IdAmp
