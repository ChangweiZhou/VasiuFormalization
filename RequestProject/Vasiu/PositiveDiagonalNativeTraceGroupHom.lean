import RequestProject.Vasiu.PositiveDiagonalNativeTracePointedExtension
import RequestProject.Vasiu.NativeGoodReductionAbelianModel
import RequestProject.Vasiu.OriginalPointedGroupObjectIso

/-! Original native group law, derived from the produced original-origin
comparison by the existing geometric rigidity theorem. No transported law,
group-hom premise, or analytic continuity assertion is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic
local instance positiveDiagonalNativeGroupElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)
local instance positiveDiagonalNativeGroupIntegral (J : HodgeDomain) :
    IsIntegral (projectiveScheme (model J)) := projectiveScheme_isIntegral (model J)

theorem exists_positiveDiagonalNativeTraceGroupHom
    (J : HodgeDomain) (d : ℕ) (hd : 0 < d) :
    ∃ g : projectiveScheme (model J) ⟶
        projectiveScheme (model (positiveDiagonalPeriodHodge J d hd)),
    ∃ hover : g ≫ structureMorphism (model (positiveDiagonalPeriodHodge J d hd)) =
        structureMorphism (model J),
      (nativeTraceGenericPointMap (model J) ≫ g = positiveDiagonalNativeTraceGenericMap J d hd) ∧
      (yOriginSection (model J) ≫ g = yOriginSection (model (positiveDiagonalPeriodHodge J d hd))) ∧
      IsMonHom (Over.homMk g hover : (projectiveCommGroupScheme (model J)).overObj ⟶
        (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))).overObj) ∧
      ∀ n : ℕ, (projectiveCommGroupScheme (model J)).mulByN n ≫ g =
        g ≫ (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))).mulByN n := by
  let W := model J
  let V := model (positiveDiagonalPeriodHodge J d hd)
  letI : SmoothOfRelativeDimension 1 (ellipticCubicAbelianScheme W).hom :=
    projectiveScheme_structure_smoothOfRelativeDimension W
  letI : IsProper (structureMorphism V) := structureMorphism_isProper V
  letI : IsSeparated (projectiveCommGroupScheme V).hom := by
    change IsSeparated (structureMorphism V)
    infer_instance
  obtain ⟨g,hover,hgen,hpoint⟩ := exists_positiveDiagonalNativeTracePointedExtension J d hd
  refine ⟨g,hover,hgen,hpoint,?_,?_⟩
  · exact AbelianSchemeCore.pointedMorphism_isMonHom
      (ellipticCubicAbelianScheme W) (projectiveCommGroupScheme V) g hover hpoint
  · intro n
    exact AbelianSchemeCore.pointedMorphism_mulByN
      (ellipticCubicAbelianScheme W) (projectiveCommGroupScheme V) g hover hpoint n

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_positiveDiagonalNativeTraceGroupHom
