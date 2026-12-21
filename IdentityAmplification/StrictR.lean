module

public import IdentityAmplification.Perspective
public import IdentityAmplification.PowerLaw
public import IdentityAmplification.Square

/-! Inequality (17) of the paper, in diagonal base metrics h and m,
including strictness on the kernel of L. -/

@[expose] public section

noncomputable section
namespace IdAmp
variable {I J : Type} [Fintype I] [Fintype J]
  {α κ x : ℝ} {h u : I → ℝ} {m v : J → ℝ}

theorem F_strict (hak : α < κ) (hk : κ < 1) (hx : 0 < x) :
    F α x < F κ x := by
  have ht := secant_mono hx hak
  refine (div_lt_div_iff₀ (sub_pos.mpr (secant_lt_one (hak.trans hk) hx))
    (sub_pos.mpr (secant_lt_one hk hx))).mpr ?_
  linarith [mul_lt_mul_of_pos_left ht hx]

theorem R_eq (ha : 0 < α) (ha' : α < 1) (hx : 0 < x) :
    R α x = 8 * B α x * F α x := by
  have hd := secant_pos ha hx
  have hd' := sub_pos.mpr (secant_lt_one ha' hx)
  have e : 1 - A α x - B α x = (1 - secant α x) / (1 + x * secant α x) := by
    unfold A B
    field_simp
    ring
  rw [R, e, A, B, F]
  field_simp

theorem quad_strict {a b : I → ℝ} (h : ∀ i, a i < b i)
    {p : I → ℝ} (hp : p ≠ 0) : quad a p < quad b p := by
  have ht := quad_pos (w := fun i => b i - a i) (fun i => sub_pos.mpr (h i)) hp
  simpa only [quad, sub_mul, Finset.sum_sub_distrib, sub_pos] using ht

theorem strict_R (ha : 0 < α) (hak : α < κ) (hk : κ < 1)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hh : ∀ i, 0 < h i) (hm : ∀ j, 0 < m j)
    (L : (J → ℝ) →ₗ[ℝ] (I → ℝ))
    (hA : Supports L (fun i => h i * A α (u i)) (fun j => m j * A κ (v j)))
    (hB : Supports L (fun i => h i * B α (u i)) (fun j => m j * B κ (v j)))
    {z : J → ℝ} (hz : z ≠ 0) :
    quad (fun i => h i * R α (u i)) (L z) < quad (fun j => m j * R κ (v j)) z := by
  have hk0 := ha.trans hak
  by_cases hL : L z = 0
  · rw [hL, quad_zero]
    exact quad_pos (fun i => mul_pos (hm i) (R_pos hk0 hk (hv i))) hz
  obtain ⟨P,hP⟩ := harmonic_law ⟨hk0,hk⟩
  have hp (w r s : ℝ) (hw : 0 < w) (hr : 0 < r) (hs : 0 < s) :
      Avg P (fun t => (w*A s r + w*B s r*F κ r)/(w*A s r + t*(w*B s r))) 1 := by
    simpa only [A, mul_assoc, mul_left_comm, mul_comm] using
      hP r (w*B s r) hr (mul_pos hw (B_pos hs hr))
  have ht := harmonic_comparison P L _ _ (fun i => h i * B α (u i) * F κ (u i))
    _ _ (fun j => m j * B κ (v j) * F κ (v j))
    (fun i => mul_pos (hh i) (A_pos ha (hu i))) (fun i => mul_pos (hh i) (B_pos ha (hu i)))
    (fun j => mul_pos (hm j) (A_pos hk0 (hv j))) (fun j => mul_pos (hm j) (B_pos hk0 (hv j)))
    (fun i => hp _ _ _ (hh i) (hu i) ha) (fun j => hp _ _ _ (hm j) (hv j) hk0) hA hB z
  have hs := quad_strict (fun i =>
    mul_lt_mul_of_pos_left (F_strict hak hk (hu i)) (mul_pos (hh i) (B_pos ha (hu i)))) hL
  have hg := mul_lt_mul_of_pos_left (hs.trans_le ht) (show (0:ℝ) < 8 by norm_num)
  simp only [quad, Finset.mul_sum] at hg ⊢
  simpa only [R_eq ha (hak.trans hk) (hu _), R_eq hk0 hk (hv _), mul_assoc, mul_left_comm,
    mul_comm] using hg

end IdAmp
#print axioms IdAmp.strict_R
