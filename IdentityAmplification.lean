module

public import IdentityAmplification.Schur
public import IdentityAmplification.Mixed
public import IdentityAmplification.Restated

/-! Identity amplification of completely positive maps in Schatten norms:
the formal statements. Start with WatrousStatement and SchurStatement for
Theorem 1 and Corollary 2 of the paper, ComparisonStatement for Lemma 6
and PairStatement for Lemma 4. Restated gives Theorem 1 and Corollary 2
in the letters p and q. -/

@[expose] public section

#check IdAmp.block_formula
#check IdAmp.identity_formula
#check IdAmp.amplification_formula
#check IdAmp.schur_formula
#check IdAmp.CP.kraus
#check IdAmp.CP_channel
#check IdAmp.strict_comparison
#check IdAmp.mixed_estimate
#check IdAmp.selects_block
#check IdAmp.second_variation
#check IdAmp.induced_eq_gain
#check IdAmp.gain_blocks
#check Restated.theorem1_finite
#check Restated.theorem1_qinf
#check Restated.corollary2_id
#check Restated.corollary2_schur
#check Restated.schatten_diag
#check Restated.schatten_diag_pos
#check Restated.schatten_diag_zero
#check Restated.induced_identity
