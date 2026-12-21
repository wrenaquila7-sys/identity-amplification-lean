module

public import IdentityAmplification.Subtraction

/-! Strict comparison for both order regimes. -/

@[expose] public section

noncomputable section
namespace IdAmp
variable {I J : Type} [Fintype I] [Fintype J] {α β : ℝ}
  {h u : I → ℝ} {m v : J → ℝ} {b : Pairing I J}

theorem small_orders (ha : 0 < α) (ha' : α < 1) (hb : 0 < β) (hb' : β ≤ 1)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hh : ∀ i, 0 < h i) (hm : ∀ j, 0 < m j)
    (h0 : Bound b h m)
    (hA : Row b h m (A α ∘ u) (B β ∘ v)) (hB : Row b h m (B α ∘ u) (A β ∘ v)) :
    StrictRow b h m (K α ∘ u) (K β ∘ v) := by
  intro x y he
  have h1 := hA x y
  have h2 := hB x y
  have hi := h0.proj₁ hh hm x y
  have hj := h0.proj₂ hh hm x y
  have hg := avg_K hb hb' hv hm (y + rep m b.flip x)
  by_cases hp : x + rep h b y = 0
  · have hf := avg_K ha ha'.le hu hh (x + rep h b y)
    have hn : quad h (x + rep h b y) = 0 := by rw [hp, quad_zero]
    linarith only [h1,h2,hj,hg,hf,hn,he]
  · have hf := avg_K_strict ha ha' hu hh hp
    linarith only [h1,h2,hi,hj,hg,hf]

theorem comparison_row (ha : 0 < α) (ha' : α < 1) (hb : 0 < β) (hab : α*β < 1)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hh : ∀ i, 0 < h i) (hm : ∀ j, 0 < m j)
    (h0 : Bound b h m)
    (hA : Row b h m (A α ∘ u) (B β ∘ v)) (hB : Row b h m (B α ∘ u) (A β ∘ v)) :
    StrictRow b h m (K α ∘ u) (K β ∘ v) := by
  rcases le_or_gt β 1 with hb'|hb'
  · exact small_orders ha ha' hb hb' hu hv hh hm h0 hA hB
  let w : J → ℝ := fun j => v j ^ β
  have ea : B β ∘ v = 1 - A β⁻¹ ∘ w := by
    ext j
    simp [w,A_recip hb (hv j)]
  have eb : A β ∘ v = 1 - B β⁻¹ ∘ w := by
    ext j
    simp [w,B_recip hb (hv j)]
  have ek : K β ∘ v = 1 - K β⁻¹ ∘ w := by
    ext j
    simp [w,K_recip hb (hv j)]
  rw [ea] at hA
  rw [eb] at hB
  rw [ek]
  exact subtract_minima ha (by rw [← one_div]; exact (lt_div_iff₀ hb).mpr hab) (inv_lt_one_of_one_lt₀ hb')
    hu (fun j => Real.rpow_pos_of_pos (hv j) β) hh hm h0 hA hB

theorem symmetric_comparison (ha : 0 < α) (hb : 0 < β) (hab : α*β < 1)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hh : ∀ i, 0 < h i) (hm : ∀ j, 0 < m j)
    (h0 : Bound b h m)
    (hA : Bound b (fun i => h i * g (A α (u i))) (fun j => m j * g (B β (v j))))
    (hB : Bound b (fun i => h i * g (B α (u i))) (fun j => m j * g (A β (v j))))
    (x : I → ℝ) (y : J → ℝ) (hn : x ≠ 0 ∨ y ≠ 0) :
    2 * b x y < quad (fun i => h i * g (K α (u i))) x +
      quad (fun j => m j * g (K β (v j))) y := by
  have tA : Row b h m (A α ∘ u) (B β ∘ v) :=
    to_row hh hm (fun i => A_pos ha (hu i)) (fun j => B_pos hb (hv j)) h0 hA
  have tB : Row b h m (B α ∘ u) (A β ∘ v) :=
    to_row hh hm (fun i => B_pos ha (hu i)) (fun j => A_pos hb (hv j)) h0 hB
  have hr : StrictRow b h m (K α ∘ u) (K β ∘ v) := by
    rcases lt_or_ge α 1 with ha'|ha'
    · exact comparison_row ha ha' hb hab hu hv hh hm h0 tA tB
    have hb' : β < 1 := by nlinarith
    have e : β * α < 1 := by rwa [mul_comm]
    have ts : Row b.flip m h (A β ∘ v) (B α ∘ u) := fun z w => by
      rw [energy_flip, add_comm]
      exact tB w z
    have tt : Row b.flip m h (B β ∘ v) (A α ∘ u) := fun z w => by
      rw [energy_flip, add_comm]
      exact tA w z
    intro p q he
    have hq := comparison_row hb hb' ha e hv hu hm hh h0.flip ts tt q p
    rw [energy_flip, add_comm] at hq
    exact hq he
  exact strict_of_row hh hm (fun i => K_pos ha (hu i)) (fun i => K_lt_one ha (hu i))
    (fun j => K_pos hb (hv j)) (fun j => K_lt_one hb (hv j)) hr x y hn

theorem strict_comparison : StrictComparison := by
  intro I J _ _ α β u h v m b ha hb hab hu hv hh hm h0 hA hB x y hn
  have hi := symmetric_comparison ha hb hab hu (fun j => inv_pos.mpr (hv j)) hh hm h0
  simp only [B_inv hb (hv _), A_inv hb (hv _), g_K_inv hb (hv _), g_K ha (hu _),
    mul_one_div] at hi
  exact hi hA hB x y hn

end IdAmp
#print axioms IdAmp.strict_comparison
