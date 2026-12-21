module

public import IdentityAmplification.Identity


@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder
namespace IdAmp

variable {n m l k d : Type} [Fintype n] [Fintype m] [Fintype l] [Fintype k] [Fintype d]
    [Nonempty n] [Nonempty m] [Nonempty d] {r u t c : ℝ}

lemma induced_scale (hr : 0 ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1) (hc : 0 ≤ c)
    (A : l → Matrix m n ℂ) (B : k → Matrix m n ℂ)
    (h : ∀ X, kraus B X = (c : ℂ) • kraus A X) :
    induced r t (kraus B) = c * induced r t (kraus A) := by
  have hu := sub_nonneg.mpr ht'
  have e (p : Trial n × Trial m) : score r (1-t) (pair B) p = c * score r (1-t) (pair A) p := by
    simp [score,pair_def,h]
  rw [induced_eq_gain hr ht ht',induced_eq_gain hr ht ht']
  obtain ⟨p,hp,ha⟩ := gain_attained hr hu (pair A)
  obtain ⟨q,hq,hb⟩ := gain_attained hr hu (pair B)
  apply le_antisymm
  · rw [hq,e]
    exact mul_le_mul_of_nonneg_left (ha q) hc
  · rw [hp,← e]
    exact hb p

theorem schur_kraus_norm {C : Mat d} (hC : C.PosSemidef) (A : l → Matrix m n ℂ)
    (ht : 0 ≤ t) (e : t ≤ r) (hr : r ≤ 1) :
    induced r t (schur C (kraus A)) = (⨆ i, (C i i).re) * induced r t (kraus A) := by
  obtain ⟨G,rfl⟩ := gram hC
  rw [schur_kraus,product_blocks _ (fun k a b h => by simp [directSum,h]) ht e hr]
  have hn : 0 ≤ induced r t (kraus A) := by
    rw [induced_eq_gain (ht.trans e) ht (e.trans hr)]
    exact (pair_positive A).gain_nonneg (ht.trans e) (sub_nonneg.mpr (e.trans hr))
  rw [Real.iSup_mul_of_nonneg hn]
  apply iSup_congr
  intro i
  simp only [directSum_sub]
  have hz := Complex.nonneg_iff.mp (hC.diag_nonneg (i := i))
  apply induced_scale (ht.trans e) ht (e.trans hr) hz.1
  intro X
  have hc : ((((G * Gᴴ) i i).re : ℝ) : ℂ) = (G * Gᴴ) i i := Complex.ext rfl hz.2
  rw [hc]
  exact family_action G A i i X

theorem schur_formula : SchurFormula := by
  intro n m d _ _ _ _ _ _ T h C hC r t ht e hr
  obtain ⟨A,he⟩ := h.kraus
  rw [he]
  exact schur_kraus_norm hC A ht e hr

end IdAmp
#print axioms IdAmp.schur_formula
