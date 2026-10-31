import RequestProject.Vasiu.PositiveDiagonalNativeKernelComponents
import RequestProject.Vasiu.NativeSplitHomKernelInvariantDescent
import RequestProject.Vasiu.NativeTwoGeneratorTranslationInvariant

/-! The actual original period map is a quotient by the literal first
period generator. Arbitrary-test descent follows from its constructed kernel
scheme decomposition and finite faithfully flat geometry. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra MonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic
local instance nativeInvariantDescentElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)

 theorem positiveDiagonalFiniteKernelLabel_nsmul (J : HodgeDomain) (d : ℕ) (k : Fin d) :
    positiveDiagonalFiniteKernelLabel J d k = k.val • uniformizationAddHom J (1/(d:ℂ)) := by
  rw [← map_nsmul]
  unfold positiveDiagonalFiniteKernelLabel
  congr 1
  simp only [nsmul_eq_mul]
  ring

 theorem positiveDiagonalFiniteKernelSection_pow (J : HodgeDomain) (d : ℕ) (k : Fin d) :
    nativeAffineSectionOverHom (model J) (positiveDiagonalFiniteKernelLabel J d k) =
      (nativeAffineSectionOverHom (model J) (uniformizationAddHom J (1/(d:ℂ))))^k.val := by
  rw [positiveDiagonalFiniteKernelLabel_nsmul]
  have h := (projectiveCommGroupScheme (model J)).toAnthropicRelativeGroupLaw_nsmul
    (𝟙 (Spec (CommRingCat.of ℂ))) k.val
    (affinePointToSection (model J) (uniformizationAddHom J (1/(d:ℂ))))
  rw [affinePointToSection_nsmul] at h
  exact h

namespace PositiveDiagonalNativePeriodMorphism
variable {J : HodgeDomain} {d : ℕ} {hd : 0 < d}
variable (M : PositiveDiagonalNativePeriodMorphism J d hd)

theorem generator_invariant_descent {Z : Scheme} (f : projectiveScheme (model J) ⟶ Z)
    (hf : (affinePointTranslationIso (model J)
      (uniformizationAddHom J (1/(d:ℂ)))).hom ≫ f = f) :
    ∃! h : projectiveScheme (model (positiveDiagonalPeriodHodge J d hd)) ⟶ Z,
      M.hom ≫ h = f := by
  let G := projectiveCommGroupScheme (model J)
  let H := projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))
  let φ : G.overObj ⟶ H.overObj := Over.homMk M.hom M.over_base
  letI : IsMonHom φ := M.group
  letI : IsFinite φ.left := M.isFinite
  letI : Flat φ.left := M.flat
  letI : Surjective φ.left := M.surjective
  let L := fun k : Fin d => affinePointToSection (model J) (positiveDiagonalFiniteKernelLabel J d k)
  apply G.splitHomKernel_invariant_descent H φ L M.kernelComponentsIso
    M.kernelComponentsIso_source f
  intro k
  change (GrpObj.mulRight (nativeAffineSectionOverHom (model J)
    (positiveDiagonalFiniteKernelLabel J d k))).hom.left ≫ f = f
  rw [positiveDiagonalFiniteKernelSection_pow]
  exact G.native_translation_pow_invariant f
    (nativeAffineSectionOverHom (model J) (uniformizationAddHom J (1/(d:ℂ)))) hf k.val
end PositiveDiagonalNativePeriodMorphism
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalFiniteKernelSection_pow
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.generator_invariant_descent
