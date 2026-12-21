module

public import IdentityAmplification.Polar
public import IdentityAmplification.Kraus

/-! For a Kraus map the supremum over all nonzero complex matrices is
finite and equals the positive two-test maximum (induced_eq_gain), which
is attained (gain_attained). The proof uses a maximizing test as the
input. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder
namespace IdAmp

variable {n m l : Type} [Fintype n] [Fintype m] [Fintype l] [Nonempty n] [Nonempty m]
  {r t : ℝ}

lemma output_le (hr : 0 ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (A : l → Matrix m n ℂ) (Z : Mat n) :
    schatten t (kraus A Z) ≤ gain r (1-t) (pair A) * schatten r Z := by
  obtain ⟨Y,hY,he⟩ := trace_norming ht ht' (kraus A Z)
  have h := (pair_positive A).polar hr (sub_nonneg.mpr ht') Z Y
  rwa [pair_def,he,hY,mul_one] at h

theorem induced_eq_gain (hr : 0 ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1) (A : l → Matrix m n ℂ) :
    induced r t (kraus A) = gain r (1-t) (pair A) := by
  let f := fun Z : {Z : Mat n // Z ≠ 0} => schatten t (kraus A Z.val) / schatten r Z.val
  have h (Z : {Z : Mat n // Z ≠ 0}) : f Z ≤ gain r (1-t) (pair A) :=
    (div_le_iff₀ (schatten_pos _ Z.property)).mpr (output_le hr ht ht' A _)
  obtain ⟨p,hp,_⟩ := gain_attained hr (sub_nonneg.mpr ht') (pair A)
  let X := Trial.test r p.1
  let Y := Trial.test (1-t) p.2
  have hx : schatten r X = 1 := Trial.norm hr _
  have hy : schatten (1-t) Y = 1 := Trial.norm (sub_nonneg.mpr ht') _
  have hn : X ≠ 0 := by
    intro he
    rw [he,schatten_zero hr] at hx
    exact zero_ne_one hx
  let Z : {Z : Mat n // Z ≠ 0} := ⟨X,hn⟩
  have hZ : gain r (1-t) (pair A) ≤ f Z := by
    change gain r (1-t) (pair A) ≤ schatten t (kraus A X) / schatten r X
    rw [hx,div_one,hp]
    exact trace_holder ht ht' (kraus_pos A (Trial.psd hr _)) (Trial.psd (sub_nonneg.mpr ht') _) hy
  let : Nonempty {Z : Mat n // Z ≠ 0} := ⟨Z⟩
  apply le_antisymm (ciSup_le h)
  exact hZ.trans (le_ciSup (f := f) ⟨_,Set.forall_mem_range.mpr h⟩ Z)

lemma induced_bound (hr : 0 ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (A : l → Matrix m n ℂ) (Z : Mat n) :
    schatten t (kraus A Z) ≤ induced r t (kraus A) * schatten r Z := by
  rw [induced_eq_gain hr ht ht']
  exact output_le hr ht ht' A Z

end IdAmp
#print axioms IdAmp.induced_eq_gain
