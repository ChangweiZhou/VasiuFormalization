import RequestProject.Vasiu.DeuringThreeGlobalKernelOpenCover
import RequestProject.Vasiu.DeuringThreePositiveKernelSection

/-! Actual inversion on the kernel of a pointed global extension. The
commutation law is deduced from native pointed-map rigidity, not supplied. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
variable (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
  (hover : g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b))
  (hpoint : yOriginSection (sourceCurve a b) ≫ g = yOriginSection (targetCurve a b))

include hover hpoint in
theorem globalExtension_negation :
    projectiveNegation (sourceCurve a b) ≫ g =
      g ≫ projectiveNegation (targetCurve a b) := by
  letI := target_isElliptic a b
  letI : SmoothOfRelativeDimension 1 (ellipticCubicAbelianScheme (sourceCurve a b)).hom :=
    projectiveScheme_structure_smoothOfRelativeDimension (sourceCurve a b)
  letI : IsProper (structureMorphism (targetCurve a b)) := structureMorphism_isProper _
  letI : IsSeparated (projectiveCommGroupScheme (targetCurve a b)).hom := by
    change IsSeparated (structureMorphism (targetCurve a b)); infer_instance
  let f : (projectiveCommGroupScheme (sourceCurve a b)).overObj ⟶
      (projectiveCommGroupScheme (targetCurve a b)).overObj := Over.homMk g hover
  letI : IsMonHom f := AbelianSchemeCore.pointedMorphism_isMonHom
    (ellipticCubicAbelianScheme (sourceCurve a b))
    (projectiveCommGroupScheme (targetCurve a b)) g hover hpoint
  exact congrArg (fun z : (projectiveCommGroupScheme (sourceCurve a b)).overObj ⟶
    (projectiveCommGroupScheme (targetCurve a b)).overObj => z.left) (GrpObj.inv_hom f)

def globalKernelNegation : GlobalKernel a b g ⟶ GlobalKernel a b g :=
  pullback.lift (pullback.fst g (yOriginSection (targetCurve a b)) ≫
      projectiveNegation (sourceCurve a b))
    (pullback.snd g (yOriginSection (targetCurve a b))) (by
      rw [Category.assoc, globalExtension_negation a b g hover hpoint,
        ← Category.assoc, pullback.condition, Category.assoc, projectiveNegation_origin])

@[reassoc] theorem globalKernelNegation_fst :
    globalKernelNegation a b g hover hpoint ≫ pullback.fst _ _ =
      pullback.fst g (yOriginSection (targetCurve a b)) ≫ projectiveNegation (sourceCurve a b) := by
  simp only [globalKernelNegation, pullback.lift_fst]

@[reassoc] theorem globalKernelNegation_snd :
    globalKernelNegation a b g hover hpoint ≫ pullback.snd _ _ =
      pullback.snd g (yOriginSection (targetCurve a b)) := by
  simp only [globalKernelNegation, pullback.lift_snd]

@[reassoc] theorem globalKernelNegation_involutive :
    globalKernelNegation a b g hover hpoint ≫ globalKernelNegation a b g hover hpoint = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, globalKernelNegation_fst,
      globalKernelNegation_fst_assoc, projectiveNegation_involutive, Category.comp_id,
      Category.id_comp]
  · simp only [Category.assoc, globalKernelNegation_snd, Category.id_comp]

def globalKernelNegationIso : GlobalKernel a b g ≅ GlobalKernel a b g where
  hom := globalKernelNegation a b g hover hpoint
  inv := globalKernelNegation a b g hover hpoint
  hom_inv_id := globalKernelNegation_involutive a b g hover hpoint
  inv_hom_id := globalKernelNegation_involutive a b g hover hpoint

instance globalKernelNegation_isIso : IsIso (globalKernelNegation a b g hover hpoint) := by
  change IsIso (globalKernelNegationIso a b g hover hpoint).hom
  infer_instance

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.globalExtension_negation
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelNegationIso
#print axioms VasiuICM.DeuringThreeCandidate.globalKernelNegation_fst
