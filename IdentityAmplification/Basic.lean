module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Square complex matrices, the matrix type used throughout. -/

@[expose] public section

noncomputable section
namespace IdAmp

abbrev Mat (n : Type) := Matrix n n ℂ

end IdAmp
