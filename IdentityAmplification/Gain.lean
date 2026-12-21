module

public import IdentityAmplification.Trial

/-! A maximum on a fixed compact set. Both arguments r,u are
reciprocal test orders, so u = 1 - 1/q in applications. -/

@[expose] public section

noncomputable section
open Matrix Set
open scoped Classical Matrix.Norms.L2Operator ComplexOrder
namespace IdAmp
variable {n m : Type} [Fintype n] [Fintype m]

lemma form_cont {X : Type} [TopologicalSpace X] (L : Form n m)
    {f : X → Mat n} {g : X → Mat m} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => L (f z) (g z) := by
  let T : Mat n →ₗ[ℂ] (Mat m →L[ℂ] ℂ) := LinearMap.toContinuousLinearMap.toLinearMap.comp L
  exact (T.continuous_of_finiteDimensional.comp hf).clm_apply hg

def score (r u : ℝ) (L : Form n m) (p : Trial n × Trial m) : ℝ :=
  (L (Trial.test r p.1) (Trial.test u p.2)).re

def gain (r u : ℝ) (L : Form n m) : ℝ :=
  sSup (score r u L '' Set.univ)

variable [Nonempty n] [Nonempty m] {r u : ℝ}

lemma score_cont (hr : 0 ≤ r) (hu : 0 ≤ u) (L : Form n m) : Continuous (score r u L) :=
  Complex.continuous_re.comp (form_cont L
    (Trial.continuous_test continuous_fst continuous_const fun _ => hr)
    (Trial.continuous_test continuous_snd continuous_const fun _ => hu))

lemma gain_attained (hr : 0 ≤ r) (hu : 0 ≤ u) (L : Form n m) :
    ∃ p, gain r u L = score r u L p ∧ ∀ p', score r u L p' ≤ gain r u L := by
  let := trial_compact n
  let := trial_compact m
  let := trial_nonempty n
  let := trial_nonempty m
  obtain ⟨p,_,he,h⟩ := isCompact_univ.exists_sSup_image_eq_and_ge univ_nonempty
    (score_cont hr hu L).continuousOn
  exact ⟨p,he,fun p' => (h p' (mem_univ _)).trans_eq he.symm⟩

lemma gain_cont {X : Type} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (ha' : ∀ z, 0 ≤ a z) (hb' : ∀ z, 0 ≤ b z)
    (L : Form n m) : Continuous fun z => gain (a z) (b z) L := by
  let := trial_compact n
  let := trial_compact m
  exact isCompact_univ.continuous_sSup (f := fun z => score (a z) (b z) L)
    (Complex.continuous_re.comp (form_cont L
      (Trial.continuous_test continuous_snd.fst (ha.comp continuous_fst) (fun z => ha' z.1))
      (Trial.continuous_test continuous_snd.snd (hb.comp continuous_fst) (fun z => hb' z.1))))

lemma gain_le_iff (hr : 0 ≤ r) (hu : 0 ≤ u) (L : Form n m) (c : ℝ) :
    gain r u L ≤ c ↔ ∀ p, score r u L p ≤ c := by
  obtain ⟨p,h,k⟩ := gain_attained hr hu L
  exact ⟨fun hc p' => (k p').trans hc,fun h' => h.trans_le (h' p)⟩

lemma gain_upper (hr : 0 ≤ r) (hu : 0 ≤ u) (L : Form n m)
    {X : Mat n} {Y : Mat m} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hx : schatten r X = 1) (hy : schatten u Y = 1) : (L X Y).re ≤ gain r u L := by
  obtain ⟨U,x,hU,hx',rfl⟩ := spectral_pos hX
  obtain ⟨V,y,hV,hy',rfl⟩ := spectral_pos hY
  rw [schatten_rot hU hx' hr] at hx
  rw [schatten_rot hV hy' hu] at hy
  obtain ⟨p,hp⟩ := Trial.realize hr hU ⟨hx',hx⟩
  obtain ⟨q,hq⟩ := Trial.realize hu hV ⟨hy',hy⟩
  rw [← hp,← hq]
  exact (gain_le_iff hr hu L _).mp le_rfl (p,q)

lemma gain_weighted (hr : 0 ≤ r) (hu : 0 ≤ u) (L : Form n m)
    {U : Mat n} {V : Mat m} {x : n → ℝ} {y : m → ℝ}
    (hU : Uni U) (hV : Uni V) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (L (rot U (D x)) (rot V (D y))).re ≤ gain r u L * (size r x * size u y) := by
  by_cases nx : x = 0
  · subst x; simp [size_zero hr,rot,D]
  by_cases ny : y = 0
  · subst y; simp [size_zero hu,rot,D]
  obtain ⟨p,hp⟩ := Trial.realize hr hU (normal_unit hr hx nx)
  obtain ⟨q,hq⟩ := Trial.realize hu hV (normal_unit hu hy ny)
  rw [norm_factor r hx nx, norm_factor u hy ny, ← hp, ← hq, map_smul L, LinearMap.smul_apply,
    map_smul, smul_eq_mul, smul_eq_mul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← mul_assoc,mul_comm (size r x * _)]
  exact mul_le_mul_of_nonneg_right ((gain_le_iff hr hu L _).mp le_rfl (p,q))
    (mul_nonneg (size_nonneg hr hx) (size_nonneg hu hy))

end IdAmp
