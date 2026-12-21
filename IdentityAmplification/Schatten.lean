module

public import IdentityAmplification.SizeLimit

/-! The literal singular-value norm in WatrousStatement, computed in
any SVD, and its identification with the Hermitian test norm. -/

@[expose] public section

noncomputable section
open Matrix Real Filter
open scoped Classical Topology ComplexOrder
namespace IdAmp

variable {n m : Type} [Fintype n] [Fintype m] {U V Z : Mat n} {x : n → ℝ} {r : ℝ}

lemma svd_gram (hu : Uni U) (V : Mat n) (x : n → ℝ) :
    (U * D x * Vᴴ)ᴴ * (U * D x * Vᴴ) = rot V (D fun i => x i ^ 2) := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (herm_D _).eq]
  simp only [rot, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hu, one_mul, ← Matrix.mul_assoc (D x), D_sq]

lemma svd_trace (hu : Uni U) (hv : Uni V) (x : n → ℝ) (f : ℝ → ℝ) :
    (cfc f ((U * D x * Vᴴ)ᴴ * (U * D x * Vᴴ))).trace.re = ∑ i, f (x i ^ 2) := by
  rw [svd_gram hu, cfc_rot hv, hv.trace, D, trace_diagonal]
  simp [Complex.re_sum]

lemma mass_singular (Z : Mat n) (p : ℝ) :
    mass p (singular Z) = (cfc (fun a : ℝ => √a ^ p) (Zᴴ*Z)).trace.re := by
  obtain ⟨U,V,hu,hv,he⟩ := svd Z
  calc
    _ = ∑ i, √(singular Z i ^ 2) ^ p := by simp [mass, Real.sqrt_sq (singular_nonneg Z _)]
    _ = _ := by
      conv_rhs => rw [he, svd_trace hu hv]

lemma size_congr [Nonempty n] [Nonempty m] {y : m → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (he : ∀ p : ℝ, 0 < p → mass p x = mass p y) (hr : 0 ≤ r) :
    size r x = size r y := by
  have h (u : ℝ) (hu : 0 < u) : size u x = size u y := by
    simp [size,hu.ne',he u⁻¹ (inv_pos.mpr hu)]
  rcases hr.eq_or_lt with e|e
  · subst r
    have h₁ : Continuous fun a : ℝ => size |a| x :=
      continuous_size (f := fun _ => x) continuous_abs (fun _ => continuous_const)
        (fun _ => abs_nonneg _) (fun _ => hx)
    have h₂ : Continuous fun a : ℝ => size |a| y :=
      continuous_size (f := fun _ => y) continuous_abs (fun _ => continuous_const)
        (fun _ => abs_nonneg _) (fun _ => hy)
    have e : (fun a : ℝ => size |a| x) =ᶠ[𝓝[>] 0] (fun a => size |a| y) :=
      by filter_upwards [self_mem_nhdsWithin] with u hu using h _ (abs_pos.mpr (ne_of_gt (show 0 < u from hu)))
    simpa using tendsto_nhds_unique_of_eventuallyEq
      ((h₁.tendsto 0).mono_left nhdsWithin_le_nhds)
      ((h₂.tendsto 0).mono_left nhdsWithin_le_nhds) e
  · exact h _ e

variable [Nonempty n]

lemma schatten_svd (hu : Uni U) (hv : Uni V) (hx : ∀ i, 0 ≤ x i) (hr : 0 ≤ r) :
    schatten r (U * D x * Vᴴ) = size r x := by
  apply size_congr (singular_nonneg _) hx _ hr
  intro p _
  rw [mass_singular, svd_trace hu hv]
  simp [mass, Real.sqrt_sq (hx _)]

lemma schatten_rot (hu : Uni U) (hx : ∀ i, 0 ≤ x i) (hr : 0 ≤ r) :
    schatten r (rot U (D x)) = size r x := schatten_svd hu hu hx hr

lemma schatten_zero (hr : 0 ≤ r) : schatten r (0 : Mat n) = 0 := by
  have he := schatten_svd (n := n) Uni.one Uni.one (x := 0) (fun _ => le_rfl) hr
  rw [size_zero hr] at he
  simpa [D] using he

omit [Nonempty n] in
lemma singular_ne (hz : Z ≠ 0) : singular Z ≠ 0 := by
  intro h
  obtain ⟨U,V,_,_,he⟩ := svd Z
  exact hz (by simpa [h,D] using he)

omit [Nonempty n] in
lemma schatten_pos (r : ℝ) (hz : Z ≠ 0) : 0 < schatten r Z :=
  size_pos r (singular_nonneg _) (singular_ne hz)

lemma schatten_nonneg (hr : 0 ≤ r) (Z : Mat n) : 0 ≤ schatten r Z :=
  size_nonneg hr (singular_nonneg Z)

omit [Nonempty n] in
lemma schatten_herm {s : ℝ} (hs : 0 < s) (hz : Z.IsHermitian) :
    schatten s⁻¹ Z = testNorm s Z := by
  obtain ⟨U,hu,e⟩ := spectral hz
  have he : ∃ (x : n → ℝ), Z = rot U (D x) := ⟨_,e⟩
  obtain ⟨x,he⟩ := he
  rw [schatten_size,size,ite_eq_right (inv_pos.mpr hs).ne',inv_inv,
    mass_singular,testNorm,he,trPower_rot hu]
  unfold rot
  rw [svd_trace hu hu]
  simp [Real.sqrt_sq_eq_abs,absPow]

end IdAmp
