module

public import IdentityAmplification.Prep
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Weighted scalar integrals. Recording integrability with the value
lets us take finite linear combinations without any exchanges of limits. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter
namespace IdAmp

structure Law where
  μ : Measure ℝ
  w : ℝ → ℝ
  pos : ∀ᵐ t ∂μ, 0 < t
  nonneg : ∀ᵐ t ∂μ, 0 ≤ w t
  int : Integrable w μ
  mass : ∫ t, w t ∂μ = 1

def Avg (P : Law) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Integrable (fun t => P.w t * f t) P.μ ∧ (∫ t, P.w t * f t ∂P.μ) = x

namespace Avg
variable {P : Law} {f k : ℝ → ℝ} {x y : ℝ}

theorem const (P : Law) (c : ℝ) : Avg P (fun _ => c) c := by
  exact ⟨P.int.mul_const c, by rw [integral_mul_const, P.mass, one_mul]⟩

theorem congr (h : Avg P f x) (e : ∀ t, 0 < t → f t = k t) (hxy : x = y) : Avg P k y := by
  have hf : (fun t => P.w t * f t) =ᵐ[P.μ] fun t => P.w t * k t :=
    P.pos.mono fun t ht => congrArg _ (e t ht)
  exact ⟨h.1.congr hf, (integral_congr_ae hf).symm.trans (h.2.trans hxy)⟩

theorem add (h : Avg P f x) (g : Avg P k y) : Avg P (fun t => f t + k t) (x+y) := by
  simp only [Avg, mul_add]
  exact ⟨h.1.add g.1, by rw [integral_add h.1 g.1, h.2, g.2]⟩

theorem sub (h : Avg P f x) (g : Avg P k y) : Avg P (fun t => f t - k t) (x-y) := by
  simp only [Avg, mul_sub]
  exact ⟨h.1.sub g.1, by rw [integral_sub h.1 g.1, h.2, g.2]⟩

theorem scale (c : ℝ) (h : Avg P f x) : Avg P (fun t => c * f t) (c*x) := by
  simp only [Avg, mul_left_comm (P.w _) c]
  exact ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩

theorem sum {I : Type} [Fintype I] {F : I → ℝ → ℝ} {a : I → ℝ}
    (h : ∀ i, Avg P (F i) (a i)) : Avg P (fun t => ∑ i, F i t) (∑ i, a i) := by
  simp only [Avg, Finset.mul_sum]
  have hi := fun i (_ : i ∈ (Finset.univ : Finset I)) => (h i).1
  exact ⟨integrable_finsetSum _ hi, by rw [integral_finsetSum _ hi]; simp_rw [(h _).2]⟩

theorem linear {I : Type} [Fintype I] {v : ℝ → I → ℝ} {a : I → ℝ}
    (L : (I → ℝ) →ₗ[ℝ] ℝ) (h : ∀ i, Avg P (fun t => v t i) (a i)) :
    Avg P (fun t => L (v t)) (L a) := by
  classical
  have e (u : I → ℝ) : (∑ i, L (Pi.single i 1) * u i) = L u := by
    have hu : (∑ i, u i • (Pi.single i 1 : I → ℝ)) = u := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [← hu, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  exact (sum (fun i => scale (L (Pi.single i 1)) (h i))).congr (fun t _ => e _) (e _)

theorem mono (h : Avg P f x) (g : Avg P k y) (le : ∀ t, 0 < t → f t ≤ k t) : x ≤ y := by
  rw [← h.2, ← g.2]
  apply integral_mono_ae h.1 g.1
  exact (P.pos.and P.nonneg).mono fun t ht => mul_le_mul_of_nonneg_left (le t ht.1) ht.2

end Avg
end IdAmp
