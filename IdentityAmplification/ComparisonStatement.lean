module

public import IdentityAmplification.Basic

/-! Lemma 6 of the paper (Section 3) in real coordinates: the three
bounds and the strict conclusion. A complex entry contributes its real
and imaginary parts as two coordinates with identical weights. -/

@[expose] public section

noncomputable section
open scoped Classical
namespace IdAmp

def secant (θ x : ℝ) : ℝ := if x = 1 then θ else (x ^ θ - 1) / (x - 1)
def B (θ x : ℝ) : ℝ := secant θ x / (1 + x * secant θ x)
def A (θ x : ℝ) : ℝ := x * B θ x
def g (a : ℝ) : ℝ := a⁻¹ - 1

variable {I J : Type} [Fintype I] [Fintype J]

def quad (w x : I → ℝ) : ℝ := ∑ i, w i * x i ^ 2

/-- 2 b(x,y) ≤ ∑ wᵢ xᵢ² + ∑ vⱼ yⱼ² for all x and y. -/
def Bound (b : (I → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ) (w : I → ℝ) (v : J → ℝ) : Prop :=
  ∀ x y, 2 * b x y ≤ quad w x + quad v y

/-- Strict comparison in arbitrary diagonal base metrics h and m, for
every real bilinear form b and without the restriction α ≤ 1. Use
h = m = 1 for Lemma 6 of the paper. The conclusion uses the reciprocals
of the paper's Q₁ and Q₂. -/
def StrictComparison : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J]
    (α β : ℝ) (u h : I → ℝ) (v m : J → ℝ)
    (b : (I → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ),
    0 < α → 0 < β → α * β < 1 →
    (∀ i, 0 < u i) → (∀ j, 0 < v j) → (∀ i, 0 < h i) → (∀ j, 0 < m j) →
    Bound b h m →
    Bound b (fun i => h i * g (A α (u i))) (fun j => m j * g (A β (v j))) →
    Bound b (fun i => h i * g (B α (u i))) (fun j => m j * g (B β (v j))) →
    ∀ x y, x ≠ 0 ∨ y ≠ 0 →
    2 * b x y < quad (fun i => h i / (u i ^ (1 - α) * secant α (u i))) x +
      quad (fun j => m j / secant β (v j)) y

end IdAmp
