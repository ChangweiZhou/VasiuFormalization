import RequestProject.Vasiu.UniversalMarkedPullbackEqualityIso
import RequestProject.Vasiu.OriginalMarkedClassifierProjectedBasis

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Chosen classifier projections are natural under an ACTUAL marked
isomorphism on the SAME base. The coefficient equality and comparison of
chosen classifier isomorphisms are derived from their unique universal
properties. Arbitrary section readbacks use the SAME supplied geometric iso;
no differing-base assertion or extra chosen universal comparison is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

theorem classifierProjection_markedIso
    (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
    (M L : OriginalMarkedFamily T) (e : M.family.carrier ≅ L.family.carrier)
    (he : OriginalMarkedCarrierComparison M.family L.family M.first M.second L.first L.second e) :
    e.hom ≫ (classifierPullbackIso R0 L).hom ≫
      pullback.fst (universalAbelianScheme R0).hom
        (Spec.map (CommRingCat.ofHom (classifierAlgHom R0 L).toRingHom)) =
    (classifierPullbackIso R0 M).hom ≫
      pullback.fst (universalAbelianScheme R0).hom
        (Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom)) := by
  have hc : classifierAlgHom R0 M=classifierAlgHom R0 L :=
    (classifierAlgHom_eq_iff R0 M L).2 ⟨e,he⟩
  let d := universalMarkedPullbackEqIso R0 (classifierAlgHom R0 L) (classifierAlgHom R0 M) hc.symm
  have hd := universalMarkedPullbackEqIso_marked R0
    (classifierAlgHom R0 L) (classifierAlgHom R0 M) hc.symm
  have hcomp := originalMarkedCarrierComparison_trans M.family L.family
    (universalMarkedPullbackObject R0 (classifierAlgHom R0 L))
    M.first M.second L.first L.second
    (universalMarkedPullbackFirst R0 (classifierAlgHom R0 L))
    (universalMarkedPullbackSecond R0 (classifierAlgHom R0 L))
    e (classifierPullbackIso R0 L) he (classifierPullbackIso_spec R0 L)
  have hcomp' := originalMarkedCarrierComparison_trans M.family
    (universalMarkedPullbackObject R0 (classifierAlgHom R0 L))
    (universalMarkedPullbackObject R0 (classifierAlgHom R0 M))
    M.first M.second
    (universalMarkedPullbackFirst R0 (classifierAlgHom R0 L))
    (universalMarkedPullbackSecond R0 (classifierAlgHom R0 L))
    (universalMarkedPullbackFirst R0 (classifierAlgHom R0 M))
    (universalMarkedPullbackSecond R0 (classifierAlgHom R0 M))
    (e ≪≫ classifierPullbackIso R0 L) d hcomp hd
  have huniq : (e ≪≫ classifierPullbackIso R0 L) ≪≫ d = classifierPullbackIso R0 M :=
    (existsUnique_classifierPullbackIso R0 M).choose_spec.2 _ hcomp'
  have hp := congrArg (fun f => f.hom ≫
    pullback.fst (universalAbelianScheme R0).hom
      (Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom))) huniq
  simpa only [Iso.trans_hom,Category.assoc,d,universalMarkedPullbackEqIso_projection] using! hp

theorem classifierProjectedSection_val
    (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
    (M : OriginalMarkedFamily T)
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom) :
    (classifierProjectedSection R0 M U).val = U.val ≫ (classifierPullbackIso R0 M).hom ≫
      pullback.fst (universalAbelianScheme R0).hom
        (Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom)) := by
  exact Category.assoc _ _ _

theorem classifierProjectedSection_markedIso
    (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
    (M L : OriginalMarkedFamily T) (e : M.family.carrier ≅ L.family.carrier)
    (he : OriginalMarkedCarrierComparison M.family L.family M.first M.second L.first L.second e)
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (V : SchemeHomOver (𝟙 (Spec (.of T))) L.family.hom)
    (hUV : U.val ≫ e.hom = V.val) :
    (classifierProjectedSection R0 M U).val = (classifierProjectedSection R0 L V).val := by
  rw [classifierProjectedSection_val,classifierProjectedSection_val,
    ← classifierProjection_markedIso R0 M L e he]
  simp only [← Category.assoc,hUV]
end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjection_markedIso
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjectedSection_markedIso
