module

public import IdentityAmplification.BlockAction
public import IdentityAmplification.Choi


@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder
namespace IdAmp

theorem identity_formula : IdentityFormula := by
  intro n m l d _ _ _ _ _ _ _ A r t ht e hr
  rw [amplify_kraus,product_blocks _ (fun k a b h => by simp [directSum,h]) ht e hr]
  simp only [directSum_sub,ciSup_const]

theorem amplification_formula : AmplificationFormula := by
  intro n m d _ _ _ _ _ _ T h r t ht e hr
  obtain ⟨A,he⟩ := h.kraus
  rw [he]
  exact identity_formula A r t ht e hr

end IdAmp
#print axioms IdAmp.amplification_formula
