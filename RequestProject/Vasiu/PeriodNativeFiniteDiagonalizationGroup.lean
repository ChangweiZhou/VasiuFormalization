import RequestProject.Vasiu.PeriodNativeFiniteDiagonalization
import RequestProject.Vasiu.NativeGoodReductionAbelianModel
import RequestProject.Vasiu.OriginalPointedGroupObjectIso

/-! The produced arbitrary high-marking normalization is a genuine native
GROUP isomorphism, by original pointed-morphism rigidity. No group comparison
is supplied as a new premise; both directions retain the original group laws. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass StandardModularFullLevelReduction
open StandardModularRationalHodgeStabilizer WeierstrassCubic IntegralMatrixReduction
local instance periodFiniteGroupElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

 def periodNativePointedGroupIso (J K : HodgeDomain)
    (e : projectiveScheme (model J) ≅ projectiveScheme (model K))
    (he : e.hom ≫ structureMorphism (model K)=structureMorphism (model J))
    (ho : yOriginSection (model J) ≫ e.hom=yOriginSection (model K)) :
    Grp.mk (projectiveCommGroupScheme (model J)).overObj ≅
      Grp.mk (projectiveCommGroupScheme (model K)).overObj := by
  letI : SmoothOfRelativeDimension 1 (ellipticCubicAbelianScheme (model J)).hom :=
    projectiveScheme_structure_smoothOfRelativeDimension (model J)
  letI : IsProper (structureMorphism (model K)) := structureMorphism_isProper (model K)
  letI : IsSeparated (projectiveCommGroupScheme (model K)).hom := by
    change IsSeparated (structureMorphism (model K))
    infer_instance
  exact (ellipticCubicAbelianScheme (model J)).pointedGroupObjectIso
    (projectiveCommGroupScheme (model K)) e he ho

 theorem periodNativePointedGroupIso_hom_left (J K : HodgeDomain)
    (e : projectiveScheme (model J) ≅ projectiveScheme (model K))
    (he : e.hom ≫ structureMorphism (model K)=structureMorphism (model J))
    (ho : yOriginSection (model J) ≫ e.hom=yOriginSection (model K)) :
    (periodNativePointedGroupIso J K e he ho).hom.hom.hom.left=e.hom := by
  simp [periodNativePointedGroupIso]

 theorem periodNativePointedGroupIso_inv_left (J K : HodgeDomain)
    (e : projectiveScheme (model J) ≅ projectiveScheme (model K))
    (he : e.hom ≫ structureMorphism (model K)=structureMorphism (model J))
    (ho : yOriginSection (model J) ≫ e.hom=yOriginSection (model K)) :
    (periodNativePointedGroupIso J K e he ho).inv.hom.hom.left=e.inv := by
  simp [periodNativePointedGroupIso]

 theorem exists_periodNativeFiniteDiagonalizationGroup (J : HodgeDomain)
    (N : ℕ) (hN : 0 < N) (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    ∃ E : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      let z := Matrix.SpecialLinearGroup.toGL E
      let K := rationalConjugateHodgePoint (integralMatrixPoint z⁻¹) J
      ∃ G : Grp.mk (projectiveCommGroupScheme (model J)).overObj ≅
          Grp.mk (projectiveCommGroupScheme (model K)).overObj,
        Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) z *
          diagonalUnit (Matrix.GeneralLinearGroup.det A) = A ∧
        ∀ x : ZMod N×ZMod N,
          (affinePointToSection (model J) (periodLevelMatrixPoint J N hN A x)).val ≫ G.hom.hom.hom.left =
          (affinePointToSection (model K) (periodLevelMatrixPoint K N hN
            (diagonalUnit (Matrix.GeneralLinearGroup.det A)) x)).val := by
  obtain ⟨E,e,hE,he,ho,hpoint⟩ := exists_periodNativeFiniteDiagonalization J N hN A
  refine ⟨E,periodNativePointedGroupIso J _ e he ho,hE,?_⟩
  intro x
  simpa only [periodNativePointedGroupIso_hom_left] using! hpoint x

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativePointedGroupIso
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_periodNativeFiniteDiagonalizationGroup
