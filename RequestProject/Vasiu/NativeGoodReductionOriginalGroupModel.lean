import RequestProject.Vasiu.NativeGoodReductionGenericGroupIso
import RequestProject.Vasiu.ProjectiveVariableChangeOfCurveEq

/-! The actual good-reduction abelian model compares to the ORIGINAL native
curve by the proved variable-change scheme map, and hence by a genuine group
isomorphism. The target group law is not transported or redefined. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open WeierstrassCubic
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  (W : WeierstrassCurve K) [W.IsElliptic] (C : WeierstrassCurve.VariableChange K)
  [WeierstrassCurve.IsMinimal R (C • W)] [WeierstrassCurve.HasGoodReduction R (C • W)]

def nativeGoodReductionOriginalFibreIso :
    ((nativeGoodReductionAbelianModel R (C • W)).baseChange
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))).carrier ≅ projectiveScheme W :=
  nativeGoodReductionGenericFibreIso R (C • W) ≪≫
    projectiveVariableChangeIsoOfCurveEq W C (C • W) rfl

@[reassoc] theorem nativeGoodReductionOriginalFibreIso_over :
    (nativeGoodReductionOriginalFibreIso R W C).hom ≫ structureMorphism W =
      ((nativeGoodReductionAbelianModel R (C • W)).baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))).hom := by
  rw [nativeGoodReductionOriginalFibreIso, Iso.trans_hom, Category.assoc,
    projectiveVariableChangeIsoOfCurveEq_over, nativeGoodReductionGenericFibreIso_over]

 theorem nativeGoodReductionOriginalFibreIso_origin :
    ((nativeGoodReductionAbelianModel R (C • W)).baseChange
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))).one ≫
      (nativeGoodReductionOriginalFibreIso R W C).hom = yOriginSection W := by
  rw [nativeGoodReductionOriginalFibreIso, Iso.trans_hom, ← Category.assoc,
    nativeGoodReductionGenericFibreIso_origin, projectiveVariableChangeIsoOfCurveEq_origin]

def nativeGoodReductionOriginalGroupIso :
    Grp.mk (((nativeGoodReductionAbelianModel R (C • W)).baseChange
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))).toCommGroupSchemeOver.overObj) ≅
      Grp.mk (projectiveCommGroupScheme W).overObj := by
  letI := nativeGoodReduction_generic_smoothOfRelativeDimension R (C • W)
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  letI : IsSeparated (projectiveCommGroupScheme W).hom := by
    change IsSeparated (structureMorphism W)
    infer_instance
  exact AbelianSchemeCore.pointedGroupObjectIso
    ((nativeGoodReductionAbelianModel R (C • W)).baseChange
      (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (projectiveCommGroupScheme W) (nativeGoodReductionOriginalFibreIso R W C)
    (nativeGoodReductionOriginalFibreIso_over R W C)
    (nativeGoodReductionOriginalFibreIso_origin R W C)

@[simp] theorem nativeGoodReductionOriginalGroupIso_hom_left :
    (nativeGoodReductionOriginalGroupIso R W C).hom.hom.hom.left =
      (nativeGoodReductionGenericFibreIso R (C • W)).hom ≫
        (projectiveVariableChangeIsoOfCurveEq W C (C • W) rfl).hom := by
  simp only [nativeGoodReductionOriginalGroupIso,
    AbelianSchemeCore.pointedGroupObjectIso_hom_left,
    nativeGoodReductionOriginalFibreIso, Iso.trans_hom]

 theorem nativeGoodReductionAbelianModel_relativeOne :
    SmoothOfRelativeDimension 1 (nativeGoodReductionAbelianModel R (C • W)).hom := by
  letI := nativeGoodReduction_integralModel_isElliptic R (C • W)
  change SmoothOfRelativeDimension 1
    (structureMorphism (WeierstrassCurve.integralModel R (C • W)))
  exact projectiveScheme_structure_smoothOfRelativeDimension _

end VasiuICM
#print axioms VasiuICM.nativeGoodReductionOriginalGroupIso
#print axioms VasiuICM.nativeGoodReductionOriginalGroupIso_hom_left
#print axioms VasiuICM.nativeGoodReductionAbelianModel_relativeOne
