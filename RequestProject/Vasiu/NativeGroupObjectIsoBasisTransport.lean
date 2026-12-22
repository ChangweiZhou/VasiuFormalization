import RequestProject.Vasiu.IntrinsicDrinfeldBasisCarrierTransport

/-! Full intrinsic bases transport through an ACTUAL native group-object
isomorphism, with its literal carrier and section maps. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  (E : Grp.mk G.overObj ≅ Grp.mk H.overObj)

def groupObjectIsoCarrier : G.carrier ≅ H.carrier :=
  (Over.forget _).mapIso ((Grp.forget _).mapIso E)

theorem groupObjectIsoCarrier_over :
    (G.groupObjectIsoCarrier H E).hom ≫ H.hom = G.hom := E.hom.hom.hom.w

theorem groupObjectIsoCarrier_origin :
    G.one ≫ (G.groupObjectIsoCarrier H E).hom = H.one := by
  have h := IsMonHom.one_hom E.hom.hom.hom
  exact congrArg (fun z => z.left) h

def groupObjectIsoSection {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (P : SchemeHomOver t G.hom) : SchemeHomOver t H.hom :=
  DrinfeldCarrierTransport.mapSection G H E.hom.hom.hom t P

@[simp] theorem groupObjectIsoSection_val {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (P : SchemeHomOver t G.hom) :
    (G.groupObjectIsoSection H E t P).val = P.val ≫ (G.groupObjectIsoCarrier H E).hom := rfl

theorem isDrinfeldBasisOver_groupObjectIso_iff [IsSeparated H.hom]
    (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (P Q : SchemeHomOver t G.hom) :
    H.IsDrinfeldBasisOver n t (G.groupObjectIsoSection H E t P)
      (G.groupObjectIsoSection H E t Q) ↔ G.IsDrinfeldBasisOver n t P Q :=
  DrinfeldCarrierTransport.isDrinfeldBasisOver_carrierMap_iff G H
    (G.groupObjectIsoCarrier H E) (G.groupObjectIsoCarrier_over H E)
    (G.groupObjectIsoCarrier_origin H E) E.hom.hom.hom rfl n t P Q

theorem groupObjectIsoSection_inv_hom {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (P : SchemeHomOver t H.hom) :
    G.groupObjectIsoSection H E t (H.groupObjectIsoSection G E.symm t P) = P := by
  apply Subtype.ext
  change (P.val ≫ (G.groupObjectIsoCarrier H E).inv) ≫
    (G.groupObjectIsoCarrier H E).hom = P.val
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.groupObjectIsoCarrier_origin
#print axioms VasiuICM.CommGroupSchemeOver.isDrinfeldBasisOver_groupObjectIso_iff
#print axioms VasiuICM.CommGroupSchemeOver.groupObjectIsoSection_inv_hom
