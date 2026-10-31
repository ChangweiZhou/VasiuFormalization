import RequestProject.Vasiu.NativeCubicTraceRegularOpen
import RequestProject.Vasiu.WeierstrassCubicProper

/-! Original structural scalar action on a genuine
common affine open, and its finite-type/actual-point readbacks. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
local instance traceOpenScalarsSourceIntegral : IsIntegral (projectiveScheme W) :=
  projectiveScheme_isIntegral W
variable {A : Type u} [CommRing A]
  (j : Spec (CommRingCat.of A) ⟶ projectiveScheme W) [IsOpenImmersion j]

def traceOpenBaseMap : K →+* A :=
  (Spec.preimage (j ≫ structureMorphism W)).hom

theorem traceOpenBaseMap_finiteType : (traceOpenBaseMap W j).FiniteType := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (Q := RingHom.FiniteType)).mp
  change LocallyOfFiniteType (Spec.map (Spec.preimage (j ≫ structureMorphism W)))
  rw [Spec.map_preimage]
  infer_instance

/-- Every algebra point is a section of the SAME projective curve over K. -/
def traceOpenAlgPointSection :
    letI : Algebra K A := (traceOpenBaseMap W j).toAlgebra
    (A →ₐ[K] K) → SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (structureMorphism W) := by
  letI : Algebra K A := (traceOpenBaseMap W j).toAlgebra
  intro a
  refine ⟨Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j, ?_⟩
  change (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j) ≫ structureMorphism W = 𝟙 _
  rw [Category.assoc, ← Spec.map_preimage (j ≫ structureMorphism W), ← Spec.map_comp]
  have hc : a.toRingHom.comp (traceOpenBaseMap W j) = RingHom.id K := by
    ext k
    exact a.commutes k
  change Spec.map (CommRingCat.ofHom (a.toRingHom.comp (traceOpenBaseMap W j))) = _
  rw [hc]
  exact Spec.map_id _

/-- No domain assumption on the chosen coordinate ring is supplied. -/
theorem traceOpen_isDomain
    (hg : _root_.genericPoint (projectiveScheme W) ∈ Set.range j) : IsDomain A := by
  letI : Nonempty (Spec (CommRingCat.of A)) := ⟨hg.choose⟩
  exact (affine_isIntegral_iff (CommRingCat.of A)).mp (isIntegral_of_isOpenImmersion j)

/-- The chosen open's original scalar action maps to the original function-field
scalar action; no independent coefficient embedding is substituted. -/
theorem traceOpenBaseMap_generic [_root_.IsReduced A]
    [Nonempty (Spec (CommRingCat.of A))] :
    (RationalExtension.genericAffineOpenEvaluation j).comp (traceOpenBaseMap W j) =
      nativeFunctionFieldConstant W := by
  have hh : CommRingCat.ofHom
      ((RationalExtension.genericAffineOpenEvaluation j).comp (traceOpenBaseMap W j)) =
      CommRingCat.ofHom (nativeFunctionFieldConstant W) := by
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (RationalExtension.genericAffineOpenEvaluation j)) ≫
      Spec.map (Spec.preimage (j ≫ structureMorphism W)) =
      Spec.map (Spec.preimage (nativeTraceGenericPointMap W ≫ structureMorphism W))
    rw [Spec.map_preimage, Spec.map_preimage,
      RationalExtension.genericAffineOpenEvaluation_spec, ← Category.assoc,
      RationalExtension.genericPointLiftToNonemptyOpen_fac]
    rfl
  exact congrArg CommRingCat.Hom.hom hh

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.traceOpenBaseMap_finiteType
#print axioms VasiuICM.WeierstrassCubic.traceOpenAlgPointSection
#print axioms VasiuICM.WeierstrassCubic.traceOpen_isDomain

#print axioms VasiuICM.WeierstrassCubic.traceOpenBaseMap_generic
