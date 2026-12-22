import RequestProject.Vasiu.NativeGroupObjectIsoBasisTransport
import RequestProject.Vasiu.IntrinsicDrinfeldBasisBaseChangeLift

/-! Transfer the original generic marking through an ACTUAL generic-fibre
group iso to the SAME integral model. The projection and inverse lift have
literal P/Q readbacks, not a new chosen marking. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.CommGroupSchemeOver
variable {R K : Type u} [CommRing R] [CommRing K]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  (η : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
  (H : CommGroupSchemeOver (Spec (CommRingCat.of K)))
  (E : Grp.mk (G.baseChange η).overObj ≅ Grp.mk H.overObj)

theorem baseChangeLiftSection_project
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (G.baseChange η).hom) :
    G.baseChangeLiftSection η (G.baseChangeProjectSection η P) = P := by
  apply Subtype.ext
  apply pullback.hom_ext
  · exact graphOver_fst G.hom (G.baseChangeProjectSection η P).val
      (G.baseChangeProjectSection η P).property
  · exact (graphOver_snd G.hom (G.baseChangeProjectSection η P).val
      (G.baseChangeProjectSection η P).property).trans P.property.symm

def genericIsoProjectSection
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) H.hom) : SchemeHomOver η G.hom :=
  G.baseChangeProjectSection η (H.groupObjectIsoSection (G.baseChange η) E.symm (𝟙 _) P)

theorem genericIsoProjectSection_val
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) H.hom) :
    (G.genericIsoProjectSection η H E P).val =
      (P.val ≫ ((G.baseChange η).groupObjectIsoCarrier H E).inv) ≫ pullback.fst G.hom η := rfl

theorem genericIsoProjectSection_basis [IsSeparated G.hom]
    (n : ℕ) (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) H.hom)
    (hb : H.IsDrinfeldBasisOver n (𝟙 _) P Q) :
    G.IsDrinfeldBasisOver n η (G.genericIsoProjectSection η H E P)
      (G.genericIsoProjectSection η H E Q) := by
  letI : IsSeparated (G.baseChange η).hom := by
    change IsSeparated (pullback.snd G.hom η)
    infer_instance
  have h := (H.isDrinfeldBasisOver_groupObjectIso_iff (G.baseChange η) E.symm n
    (𝟙 _) P Q).mpr hb
  exact (G.isDrinfeldBasisOver_actualBaseChange_iff η n _ _).mp h

theorem genericIsoProjectSection_lift_readback
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) H.hom) :
    (G.baseChange η).groupObjectIsoSection H E (𝟙 _)
      (G.baseChangeLiftSection η (G.genericIsoProjectSection η H E P)) = P := by
  rw [genericIsoProjectSection, baseChangeLiftSection_project]
  exact (G.baseChange η).groupObjectIsoSection_inv_hom H E (𝟙 _) P

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.baseChangeLiftSection_project
#print axioms VasiuICM.CommGroupSchemeOver.genericIsoProjectSection_basis
#print axioms VasiuICM.CommGroupSchemeOver.genericIsoProjectSection_lift_readback
