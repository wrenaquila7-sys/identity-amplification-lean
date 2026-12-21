module

public import IdentityAmplification.Split

/-! The maximum is a single block for the perturbed problems.
The added term is uniformly bounded by ε times a fixed maximum. -/

@[expose] public section

noncomputable section
open Matrix Filter
open scoped Classical Topology ComplexOrder
namespace IdAmp

variable {ι n m : Type} [Fintype ι] [Fintype n] [Fintype m] [Nonempty ι] [Nonempty n] [Nonempty m]
    {H K : ι → Type} [∀ i, Fintype (H i)] [∀ i, Fintype (K i)]
    [∀ i, Nonempty (H i)] [∀ i, Nonempty (K i)]
    {S : ∀ i, Matrix n (H i) ℂ} {T : ∀ i, Matrix m (K i) ℂ} {L N : Form n m} {r u c : ℝ}

lemma Interior.rich_block (h : Interior r u) (hl : PositiveForm L)
    (hs : Split S) (ht : Split T) (hi : Aligned L S T)
    (hk : ∀ i, Rich L (proj (S i)) (proj (T i))) :
    ∃ i, gain r u L ≤ gain r u (corner L (S i) (T i)) := by
  have hr := h.rpos.le
  have hu := h.upos.le
  let a := Classical.arbitrary ι
  have hg := (hk a).gain_pos hl (hs.iso a) (ht.iso a) hr hu
  obtain ⟨p,he,_⟩ := gain_attained hr hu L
  have ne : Trial.test r p.1 ≠ 0 := by
    intro e
    have eq := Trial.norm hr p.1
    rw [e,schatten_zero hr] at eq
    exact zero_ne_one eq
  obtain ⟨i,hn⟩ := hs.ne ne
  have px := h.projection hl hg he (hs.iso i).projector (ht.iso i).projector (hi i) (hk i) hn
  exact ⟨i,he.trans_le (gain_of_supported hr hu hl (hs.iso i) (ht.iso i)
    (Trial.psd hr p.1) (Trial.psd hu p.2) (Trial.norm hr p.1) (Trial.norm hu p.2) px.1 px.2)⟩

lemma noisy_lower (hr : 0 ≤ r) (hu : 0 ≤ u) (hn : PositiveForm N) (hc : 0 ≤ c) (L : Form n m) :
    gain r u L ≤ gain r u (L + (c : ℂ) • N) := by
  apply (gain_le_iff hr hu _ _).mpr
  intro p
  refine le_trans ?_ ((gain_le_iff hr hu _ _).mp le_rfl p)
  rw [score,score,noisy_apply]
  exact le_add_of_nonneg_right (mul_nonneg hc (hn.nonneg (Trial.psd hr p.1) (Trial.psd hu p.2)))

lemma noisy_upper (hr : 0 ≤ r) (hu : 0 ≤ u) (hc : 0 ≤ c) (L N : Form n m) :
    gain r u (L + (c : ℂ) • N) ≤ gain r u L + c * gain r u N := by
  apply (gain_le_iff hr hu _ _).mpr
  intro p
  rw [score,noisy_apply]
  exact add_le_add ((gain_le_iff hr hu L _).mp le_rfl p)
    (mul_le_mul_of_nonneg_left ((gain_le_iff hr hu N _).mp le_rfl p) hc)

lemma Interior.block (h : Interior r u) (hl : PositiveForm L)
    (hs : Split S) (ht : Split T) (hi : Aligned L S T) :
    gain r u L = ⨆ i, gain r u (corner L (S i) (T i)) := by
  have hr := h.rpos.le
  have hu := h.upos.le
  refine le_antisymm ?_ (ciSup_le fun i => gain_corner hr hu (hs.iso i) (ht.iso i) L)
  let a := ⨆ i, gain r u (corner L (S i) (T i))
  let N := perturbation S T
  have hh := (show Continuous (fun z : ℝ => a + z * gain r u N) by fun_prop).tendsto 0
  simp only [zero_mul,add_zero] at hh
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := gain r u L))
    (hh.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc' : 0 < c := hc
  obtain ⟨i,he⟩ := h.rich_block (hl.add ((hs.positive ht).scale hc'.le)) hs ht
    (hi.add (hs.aligned ht) c) (fun i => (hs.rich ht i).add hl hc')
  have hi' : gain r u (corner L (S i) (T i)) ≤ a := le_ciSup (Set.finite_range (fun j => gain r u (corner L (S j) (T j)))).bddAbove i
  have eq : corner (L + (c : ℂ) • N) (S i) (T i) =
      corner L (S i) (T i) + (c : ℂ) • corner N (S i) (T i) := by ext; rfl
  rw [eq] at he
  exact (noisy_lower hr hu (hs.positive ht) hc'.le L).trans
    (he.trans ((noisy_upper hr hu hc'.le _ _).trans
      (add_le_add hi' (mul_le_mul_of_nonneg_left (gain_corner hr hu (hs.iso i) (ht.iso i) N) hc'.le))))

end IdAmp
#print axioms IdAmp.Interior.block
