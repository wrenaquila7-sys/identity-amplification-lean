module

public import IdentityAmplification.TraceDual
public import Mathlib.Topology.Algebra.Star.Unitary

/-! A compact fixed domain for the variational problem. Scale a
probability vector to the requested unit norm after choosing it. -/

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator
namespace IdAmp

abbrev Trial (n : Type) [Fintype n] := {U : Mat n // Uni U} × {x : n → ℝ // UnitList 1 x}
variable {n : Type} [Fintype n] [Nonempty n] {r : ℝ}

lemma trial_compact (n : Type) [Fintype n] [Nonempty n] : CompactSpace (Trial n) := by
  have hu : IsCompact {U : Mat n | Uni U} := by
    refine (isCompact_closedBall (0 : Mat n) 1).of_isClosed_subset ?_ ?_
    · exact isClosed_eq (show Continuous fun U : Mat n => Uᴴ * U by fun_prop) continuous_const
    · intro U h
      have hn : ‖U‖ = 1 := CStarRing.norm_of_mem_unitary (show U ∈ unitary (Mat n) from
        ⟨h,Uni.rev h⟩)
      simpa [Metric.mem_closedBall] using hn.le
  have hs : IsCompact {x : n → ℝ | UnitList 1 x} := by
    refine (isCompact_Icc (a := (0 : n → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · have he : {x : n → ℝ | UnitList 1 x} =
          Set.Ici 0 ∩ {x : n → ℝ | ∑ i, x i = 1} := by
        ext x
        simp only [Set.mem_ofPred_eq, UnitList, size_one, Set.mem_inter_iff, Set.mem_Ici]
        rfl
      rw [he]
      exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
    · intro x hx
      exact ⟨hx.1, UnitList.le_one zero_le_one hx⟩
  let : CompactSpace {U : Mat n // Uni U} := isCompact_iff_compactSpace.mp hu
  let : CompactSpace {x : n → ℝ // UnitList 1 x} := isCompact_iff_compactSpace.mp hs
  infer_instance

lemma trial_nonempty (n : Type) [Fintype n] [Nonempty n] : Nonempty (Trial n) :=
  ⟨⟨1,Uni.one⟩,⟨normal 1 1,normal_unit zero_le_one (fun _ => zero_le_one) one_ne_zero⟩⟩

namespace Trial

def weights (r : ℝ) (p : Trial n) := normal r p.2.val
def test (r : ℝ) (p : Trial n) := rot p.1.val (D (weights r p))

lemma valid (hr : 0 ≤ r) (p : Trial n) : UnitList r (weights r p) :=
  normal_unit hr p.2.property.1 (p.2.property.ne zero_le_one)

lemma psd (hr : 0 ≤ r) (p : Trial n) : (test r p).PosSemidef :=
  (pos_D (valid hr p).1).mul_mul_conjTranspose_same _

lemma norm (hr : 0 ≤ r) (p : Trial n) : schatten r (test r p) = 1 :=
  (schatten_rot p.1.property (valid hr p).1 hr).trans (valid hr p).2

lemma realize {x : n → ℝ} (hr : 0 ≤ r) {U : Mat n} (hu : Uni U) (hx : UnitList r x) :
    ∃ p : Trial n, test r p = rot U (D x) := by
  have h1 := size_pos 1 hx.1 (hx.ne hr)
  refine ⟨(⟨U,hu⟩, ⟨normal 1 x,normal_unit zero_le_one hx.1 (hx.ne hr)⟩),?_⟩
  change rot U (D (normal r (normal 1 x))) = _
  rw [normal,normal,size_smul hr hx.1 (inv_pos.mpr h1).le,hx.2,mul_one,inv_inv,
    smul_inv_smul₀ h1.ne']

lemma continuous_test {X : Type} [TopologicalSpace X] {p : X → Trial n} {r : X → ℝ}
    (hp : Continuous p) (hr : Continuous r) (h0 : ∀ z, 0 ≤ r z) :
    Continuous fun z => test (r z) (p z) := by
  have hx : Continuous fun z => (p z).2.val := hp.snd.subtype_val
  have hu : Continuous fun z => (p z).1.val := hp.fst.subtype_val
  have hs := continuous_size hr (f := fun z => (p z).2.val)
    (fun i => (continuous_apply i).comp hx) h0 (fun z => (p z).2.property.1)
  have hv : Continuous fun z => weights (r z) (p z) :=
    (hs.inv₀ fun z => (size_pos _ (p z).2.property.1 ((p z).2.property.ne zero_le_one)).ne').smul hx
  have hd : Continuous fun z => D (weights (r z) (p z)) := by
    apply continuous_matrix
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [D,diagonal_apply_eq]
      exact Complex.continuous_ofReal.comp ((continuous_apply i).comp hv)
    · simp [D,hij]; exact continuous_const
  exact (hu.matrix_mul hd).matrix_mul (by fun_prop)

end Trial
end IdAmp
