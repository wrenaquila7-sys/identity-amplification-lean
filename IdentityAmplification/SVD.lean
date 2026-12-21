module

public import IdentityAmplification.TracePower
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Complete a polar isometry, including the null space. -/

@[expose] public section

noncomputable section
open Matrix InnerProductSpace
open scoped Classical ComplexOrder
namespace IdAmp

private lemma extend_equally {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (X Y : V →ₗ[ℂ] V) (eq : ∀ v, ‖X v‖ = ‖Y v‖) :
    ∃ U : V →ₗᵢ[ℂ] V, ∀ v, U (X v) = Y v := by
  obtain ⟨S,hS⟩ := X.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr X.surjective_rangeRestrict)
  have hs (w : LinearMap.range X) : X (S w) = w := congrArg Subtype.val (LinearMap.congr_fun hS w)
  let L : (LinearMap.range X) →ₗᵢ[ℂ] V :=
    { toLinearMap := Y.comp S
      norm_map' := fun w => by rw [LinearMap.comp_apply, ← eq,hs]; rfl }
  refine ⟨L.extend, fun v => ?_⟩
  change L.extend (X.rangeRestrict v : LinearMap.range X) = _
  rw [LinearIsometry.extend_apply]
  change Y (S (X.rangeRestrict v)) = Y v
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, ← eq, map_sub, hs]
  change ‖X v - X v‖ = 0
  simp

variable {n : Type} [Fintype n]

lemma toEu_mul (X Y : Mat n) :
    toEuclideanLin (X*Y) = X.toEuclideanLin.comp Y.toEuclideanLin :=
  toLpLin_mul 2 2 2 X Y

lemma gram_lift (X Y : Mat n) (eq : Xᴴ * X = Yᴴ * Y) :
    ∃ U : Mat n, Uni U ∧ U * X = Y := by
  have hg := congrArg toEuclideanLin eq
  rw [toEu_mul,toEu_mul, toEuclideanLin_conjTranspose_eq_adjoint,
    toEuclideanLin_conjTranspose_eq_adjoint] at hg
  obtain ⟨W, hw⟩ := extend_equally X.toEuclideanLin Y.toEuclideanLin (by
    intro v
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      ← LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_right Y.toEuclideanLin,
      ← LinearMap.comp_apply, hg, LinearMap.comp_apply])
  obtain ⟨U, hu⟩ := (toEuclideanLin (𝕜 := ℂ) (n := n) (m := n)).surjective W.toLinearMap
  refine ⟨U,?_,?_⟩
  · apply toEuclideanLin.injective
    rw [toEu_mul,toEuclideanLin_conjTranspose_eq_adjoint, hu]
    rw [show toEuclideanLin (1 : Mat n) = LinearMap.id from toLpLin_one 2]
    apply LinearMap.ext
    intro u
    apply ext_inner_left ℂ
    intro v
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    exact W.inner_map_map v u
  · apply toEuclideanLin.injective
    rw [toEu_mul,hu]
    exact LinearMap.ext hw

lemma D_sq (x : n → ℝ) : D x * D x = D (fun i => x i ^ 2) := by
  rw [D, diagonal_mul_diagonal, D]
  exact congrArg _ (funext fun i => by simp [sq])

lemma singular_nonneg (Z : Mat n) (i : n) : 0 ≤ singular Z i := Real.sqrt_nonneg _

theorem svd (Z : Mat n) : ∃ U V : Mat n, Uni U ∧ Uni V ∧ Z = U * D (singular Z) * Vᴴ := by
  have hp := posSemidef_conjTranspose_mul_self Z
  obtain ⟨V,hv,he⟩ := spectral hp.1
  have hs : (fun i => (singular Z i)^2) = hp.1.eigenvalues :=
    funext fun i => Real.sq_sqrt (hp.eigenvalues_nonneg i)
  have hg : (D (singular Z))ᴴ * D (singular Z) = (Z * V)ᴴ * (Z * V) := by
    rw [(herm_D _).eq, D_sq, hs, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Zᴴ Z]
    conv_rhs => rw [he, rot, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, one_mul, Matrix.mul_assoc, hv, mul_one]
  obtain ⟨U,hu,hd⟩ := gram_lift _ _ hg
  exact ⟨U,V,hu,hv, by rw [hd, Matrix.mul_assoc, hv.rev, mul_one]⟩

end IdAmp
#print axioms IdAmp.svd
