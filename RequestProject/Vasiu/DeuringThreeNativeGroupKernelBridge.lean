import RequestProject.Vasiu.DeuringThreeGlobalKernelBasisLabels
import RequestProject.Vasiu.DeuringThreeGlobalKernelKilledThree
import RequestProject.Vasiu.DeuringThreeNormalizedFirstKernel

/-! Literal native group-map and kernel interfaces for the SAME Deuring
scheme morphism, keeping all definitional carrier changes in opaque helpers. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) := projectiveScheme_isIntegral _
local instance : (targetCurve a b).IsElliptic := target_isElliptic a b
variable (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
  (hover : g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b))
  (hpoint : yOriginSection (sourceCurve a b) ≫ g = yOriginSection (targetCurve a b))
  (hgeneric : (projectiveScheme (sourceCurve a b)).fromSpecStalk
      (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
    nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b) (canonicalLocalizedAffineMap a b))

def nativeDeuringGroupMap : (projectiveCommGroupScheme (sourceCurve a b)).overObj ⟶
    (projectiveCommGroupScheme (targetCurve a b)).overObj := Over.homMk g hover

@[simp] theorem nativeDeuringGroupMap_left : (nativeDeuringGroupMap a b g hover).left = g := rfl

def nativeDeuringGroupKernelIso : (∐ fun _ : Fin 3 => Spec (CommRingCat.of K)) ≅
    pullback (nativeDeuringGroupMap a b g hover).left
      (projectiveCommGroupScheme (targetCurve a b)).one :=
  globalKernelCyclicIso a b g hover hpoint hgeneric

include hpoint hgeneric in
theorem nativeDeuringGroupKernel_killedThree :
    pullback.fst (nativeDeuringGroupMap a b g hover).left
        (projectiveCommGroupScheme (targetCurve a b)).one ≫
        (projectiveCommGroupScheme (sourceCurve a b)).mulByN 3 =
      pullback.snd (nativeDeuringGroupMap a b g hover).left
        (projectiveCommGroupScheme (targetCurve a b)).one ≫
        (projectiveCommGroupScheme (sourceCurve a b)).one :=
  globalKernel_inclusion_mulByThree a b g hover hpoint hgeneric

theorem nativeDeuringGroupKernel_basisLabels (N : ℕ) [NeZero N]
    (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (sourceCurve a b)).hom)
    (hb : (projectiveCommGroupScheme (sourceCurve a b)).IsDrinfeldBasisOver (3*N) (𝟙 _) A B)
    (hA : ((projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) N A).val = positiveKernelSection a b) (i : Fin 3) :
    Sigma.ι (fun _ : Fin 3 => Spec (CommRingCat.of K)) i ≫
      (nativeDeuringGroupKernelIso a b g hover hpoint hgeneric).hom ≫
      pullback.fst (nativeDeuringGroupMap a b g hover).left
        (projectiveCommGroupScheme (targetCurve a b)).one =
      (projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw.basisTupleOver
        (3*N) (𝟙 _) A B
        (DrinfeldIndex.pairEquiv ((N : ZMod (3*N)) * (i.val : ZMod (3*N)), 0)) :=
  globalKernelCyclicIso_basisTuple a b g hover hpoint hgeneric N A B hb hA i

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.nativeDeuringGroupKernelIso
#print axioms VasiuICM.DeuringThreeCandidate.nativeDeuringGroupKernel_killedThree
#print axioms VasiuICM.DeuringThreeCandidate.nativeDeuringGroupKernel_basisLabels
