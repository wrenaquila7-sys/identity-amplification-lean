module

public import IdentityAmplification.KrausBlocks
public import IdentityAmplification.Inclusion

/-! Theorem 1 of the paper (block_formula), with blocks of different
sizes indexed by a sigma type, and its specialization to blocks of one
size indexed by a product (product_blocks). -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical
namespace IdAmp

variable {ι : Type}

lemma sigma_sections (H : ι → Type) :
    Sections (Sigma.fst (β := H)) (fun i => Sigma.mk i) where
  inj _ _ _ h := by cases h; rfl
  part _ _ := rfl
  full a := ⟨a.2,rfl⟩

lemma prod_sections (d n : Type) :
    Sections (H := fun _ => n) (Prod.fst (α := d)) (fun i => Prod.mk i) where
  inj _ _ _ h := by cases h; rfl
  part _ _ := rfl
  full a := ⟨a.2,rfl⟩

theorem block_formula : BlockFormula := by
  intro ι l _ _ _ H K _ _ _ _ A ha r t ht e hr
  let i := Classical.arbitrary ι
  let : Nonempty (Σ i, H i) := ⟨⟨i, Classical.arbitrary (H i)⟩⟩
  let : Nonempty (Σ i, K i) := ⟨⟨i, Classical.arbitrary (K i)⟩⟩
  have h := induced_blocks (A := A) (sigma_sections H).split (sigma_sections K).split
    (fun i a => (sigma_sections H).blocks (sigma_sections K) (ha a) i) ht e hr
  simp only [incl_sub] at h
  exact h

lemma product_blocks {n m l d : Type} [Fintype n] [Fintype m] [Fintype l] [Fintype d]
    [Nonempty n] [Nonempty m] [Nonempty d] (A : l → Matrix (d × m) (d × n) ℂ)
    (ha : ∀ a i j, i.1 ≠ j.1 → A a i j = 0) {r t : ℝ} (ht : 0 ≤ t) (e : t ≤ r) (hr : r ≤ 1) :
    induced r t (kraus A) =
      ⨆ i, induced r t (kraus fun a => (A a).submatrix (Prod.mk i) (Prod.mk i)) := by
  have h := induced_blocks (A := A) (prod_sections d n).split (prod_sections d m).split
    (fun i a => (prod_sections d n).blocks (prod_sections d m) (ha a) i) ht e hr
  simp only [incl_sub] at h
  exact h

end IdAmp
#print axioms IdAmp.block_formula
