module

public import IdentityAmplification.Average

/-! Variational proof of the compression inequality for a harmonic
mean minus the first coordinate. Only affine functions of the trial
vector are integrated. -/

@[expose] public section

noncomputable section
open Set
namespace IdAmp

variable {I J : Type} [Fintype I] [Fintype J]

def Supports (L : (J → ℝ) →ₗ[ℝ] (I → ℝ)) (a : I → ℝ) (c : J → ℝ) : Prop :=
  ∀ u, quad a (L u) ≤ quad c u

private def ratio (a b f : I → ℝ) (t : ℝ) (i : I) : ℝ :=
  (a i + f i) / (a i + t * b i)

private def affine (a b f u y : I → ℝ) (t : ℝ) :=
  ∑ i, (2 * f i * u i * y i + a i * u i ^ 2 -
    (a i + f i) * u i ^ 2 * ratio a b f t i)

private lemma energy_eq (a b f u y : I → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {t : ℝ} (ht : 0 < t) :
    quad a (y-u) + t * quad b y = affine a b f u y t +
      quad (fun i => a i + t * b i) (y - ratio a b f t * u) := by
  simp only [quad, affine, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have := ha i
  have := hb i
  simp only [Pi.sub_apply, Pi.mul_apply, ratio]
  field_simp
  ring

private lemma avg_affine (P : Law) (a b f u : I → ℝ) (y : ℝ → I → ℝ)
    (hr : ∀ i, Avg P (fun t => ratio a b f t i) 1)
    (hy : ∀ i, Avg P (fun t => y t i) (u i)) :
    Avg P (fun t => affine a b f u (y t) t) (quad f u) := by
  unfold affine quad
  apply Avg.sum
  intro i
  refine ((((hy i).scale (2 * f i * u i)).add (Avg.const P (a i * u i ^ 2))).sub
    ((hr i).scale ((a i + f i) * u i ^ 2))).congr (fun _ _ => rfl) ?_
  ring

theorem harmonic_comparison (P : Law) (L : (J → ℝ) →ₗ[ℝ] (I → ℝ))
    (a b f : I → ℝ) (c d k : J → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ j, 0 < c j) (hd : ∀ j, 0 < d j)
    (hf : ∀ i, Avg P (fun t => (a i + f i) / (a i + t * b i)) 1)
    (hk : ∀ j, Avg P (fun t => (c j + k j) / (c j + t * d j)) 1)
    (h₁ : Supports L a c) (h₂ : Supports L b d) : Supports L f k := by
  intro u
  let y := fun t => ratio c d k t * u
  have hy (j : J) : Avg P (fun t => y t j) (u j) :=
    ((hk j).scale (u j)).congr (fun _ _ => mul_comm _ _) (mul_one _)
  have hL (i : I) : Avg P (fun t => L (y t) i) (L u i) :=
    Avg.linear ((LinearMap.proj i).comp L) hy
  apply (avg_affine P a b f (L u) (fun t => L (y t)) hf hL).mono
    (avg_affine P c d k u y hk hy)
  intro t ht
  refine le_trans (b := quad a (L (y t) - L u) + t * quad b (L (y t))) ?_ ?_
  · rw [energy_eq a b f _ _ ha hb ht]
    exact le_add_of_nonneg_right (quad_nonneg
      (fun i => add_nonneg (ha i).le (mul_nonneg ht.le (hb i).le)) _)
  rw [← map_sub]
  refine (add_le_add (h₁ _) (mul_le_mul_of_nonneg_left (h₂ _) ht.le)).trans_eq ?_
  rw [energy_eq c d k _ _ hc hd ht]
  simp [y]

end IdAmp
