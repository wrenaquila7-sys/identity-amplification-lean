module

public import IdentityAmplification.Interior

/-! Extension of the block formula to the entire closed triangle of
reciprocal exponents, including the edge p = q and its vertices. -/

@[expose] public section

noncomputable section
open Matrix Filter
open scoped Classical Topology
namespace IdAmp

def approach (r z : ℝ) : ℝ := (r + 3 * |z| / 4) / (1 + |z|)

lemma approach_cont (r : ℝ) : Continuous (approach r) := by
  unfold approach
  exact (show Continuous (fun z : ℝ => r + 3 * |z| / 4) by fun_prop).div
    (show Continuous (fun z : ℝ => 1 + |z|) by fun_prop) (fun z => by dsimp; positivity)

@[simp] lemma approach_zero (r : ℝ) : approach r 0 = r := by simp [approach]

variable {r u z : ℝ}

lemma approach_pos (h : 0 ≤ r) (z : ℝ) : 0 ≤ approach r z := by unfold approach; positivity

lemma approach_interior (hr : 0 ≤ r) (hr' : r ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (e : 1 ≤ r + u) (hz : 0 < z) : Interior (approach r z) (approach u z) := by
  have hn : 0 < 1 + z := by positivity
  unfold approach
  rw [abs_of_pos hz]
  constructor
  · positivity
  · rw [div_lt_iff₀ hn]; linarith
  · positivity
  · rw [div_lt_iff₀ hn]; linarith
  · rw [← add_div,lt_div_iff₀ hn]; linarith

variable {ι n m : Type} [Fintype ι] [Fintype n] [Fintype m] [Nonempty ι] [Nonempty n] [Nonempty m]
    {H K : ι → Type} [∀ i, Fintype (H i)] [∀ i, Fintype (K i)]
    [∀ i, Nonempty (H i)] [∀ i, Nonempty (K i)]
    {S : ∀ i, Matrix n (H i) ℂ} {T : ∀ i, Matrix m (K i) ℂ} {L : Form n m}

theorem gain_blocks (hl : PositiveForm L) (hs : Split S) (ht : Split T) (hi : Aligned L S T)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) (e : 1 ≤ r + u) :
    gain r u L = ⨆ i, gain r u (corner L (S i) (T i)) := by
  have h := gain_cont (approach_cont r) (approach_cont u) (approach_pos hr) (approach_pos hu) L
  have ht' := continuous_max (f := fun z i =>
    gain (approach r z) (approach u z) (corner L (S i) (T i))) (fun _ =>
      gain_cont (approach_cont r) (approach_cont u) (approach_pos hr) (approach_pos hu) _)
  have eq : (fun z => gain (approach r z) (approach u z) L) =ᶠ[𝓝[>] 0]
      fun z => ⨆ i, gain (approach r z) (approach u z) (corner L (S i) (T i)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (approach_interior hr hr' hu hu' e hz).block hl hs ht hi
  simpa using tendsto_nhds_unique_of_eventuallyEq
    ((h.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((ht'.tendsto 0).mono_left nhdsWithin_le_nhds) eq

end IdAmp
#print axioms IdAmp.gain_blocks
