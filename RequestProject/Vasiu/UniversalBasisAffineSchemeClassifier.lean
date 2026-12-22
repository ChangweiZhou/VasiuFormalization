import RequestProject.Vasiu.UniversalThreePowerBasisAlgebraChoice
import RequestProject.Vasiu.IntrinsicDrinfeldBasisTestNaturality
import RequestProject.Vasiu.SpecOverNativeAlgebraMap

/-! Extend the ACTUAL chosen coefficient-algebra classifier to an arbitrary
affine scheme test, using its own global functions and canonical isoSpec.
The two original sections and the original coefficient morphism are retained. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve.ThreePowerBasisAlgebra
open StandardModularIntegralLevelThree
variable {R : Type} [CommRing R] {r : ℕ} (C : ThreePowerBasisAlgebra R r)
variable {T : Scheme} [IsAffine T]
variable (t : T ⟶ Spec (CommRingCat.of (CoordinateRing R)))
variable (P Q : SchemeHomOver t (universalAbelianScheme R).hom)
variable (hb : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver
  (3^(r+1)) t P Q)

include hb in
theorem existsUnique_affineSchemeClassify :
    ∃! v : T ⟶ Spec (CommRingCat.of C.carrier),
      v ≫ Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.carrier)) = t ∧
      v ≫ C.first.val = P.val ∧ v ≫ C.second.val = Q.val := by
  let B : Type := Γ(T, ⊤)
  let ρ : CoordinateRing R →+* B := (Spec.preimage (T.isoSpec.inv ≫ t)).hom
  letI : Algebra (CoordinateRing R) B := ρ.toAlgebra
  let g := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) B))
  have hg : T.isoSpec.inv ≫ t = g := by
    change T.isoSpec.inv ≫ t = Spec.map (Spec.preimage (T.isoSpec.inv ≫ t))
    rw [Spec.map_preimage]
  let P' := schemeHomOverComp T.isoSpec.inv hg P
  let Q' := schemeHomOverComp T.isoSpec.inv hg Q
  have hb' : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver
      (3^(r+1)) g P' Q' :=
    hb.test_natural (universalAbelianScheme R).toCommGroupSchemeOver t g
      T.isoSpec.inv hg (3^(r+1)) P Q
  let ψ := C.classify P' Q' hb'
  let z := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  have hz : z ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (CoordinateRing R) C.carrier)) = g := by
    change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.carrier)) =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) B))
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact ψ.commutes a
  let v := T.isoSpec.hom ≫ z
  have hv : v ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (CoordinateRing R) C.carrier)) = t ∧
      v ≫ C.first.val = P.val ∧ v ≫ C.second.val = Q.val := by
    refine ⟨?_,?_,?_⟩
    · change (T.isoSpec.hom ≫ z) ≫ _ = _
      rw [Category.assoc,hz,← hg,Iso.hom_inv_id_assoc]
    · change (T.isoSpec.hom ≫ z) ≫ C.first.val = _
      rw [Category.assoc,(C.classify_spec P' Q' hb').1]
      change T.isoSpec.hom ≫ T.isoSpec.inv ≫ P.val = _
      rw [Iso.hom_inv_id_assoc]
    · change (T.isoSpec.hom ≫ z) ≫ C.second.val = _
      rw [Category.assoc,(C.classify_spec P' Q' hb').2]
      change T.isoSpec.hom ≫ T.isoSpec.inv ≫ Q.val = _
      rw [Iso.hom_inv_id_assoc]
  refine ⟨v,hv,?_⟩
  intro w hw
  have hwg : (T.isoSpec.inv ≫ w) ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (CoordinateRing R) C.carrier)) = g := by
    rw [Category.assoc,hw.1,hg]
  let θ := specOverNativeAlgHom (T.isoSpec.inv ≫ w) hwg
  have hθ : Spec.map (CommRingCat.ofHom θ.toRingHom) = T.isoSpec.inv ≫ w :=
    specOverNativeAlgHom_spec _ hwg
  have hθeq : θ = ψ := C.classify_unique P' Q' hb' θ (by
    constructor
    · rw [hθ,Category.assoc,hw.2.1]
      rfl
    · rw [hθ,Category.assoc,hw.2.2]
      rfl)
  apply (cancel_epi T.isoSpec.inv).mp
  calc T.isoSpec.inv ≫ w = z := by rw [← hθ,hθeq]
       _ = T.isoSpec.inv ≫ v := by
         change z = T.isoSpec.inv ≫ T.isoSpec.hom ≫ z
         rw [Iso.inv_hom_id_assoc]

def affineSchemeClassify : T ⟶ Spec (CommRingCat.of C.carrier) :=
  Classical.choose (C.existsUnique_affineSchemeClassify t P Q hb)

theorem affineSchemeClassify_spec :
    C.affineSchemeClassify t P Q hb ≫
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.carrier)) = t ∧
    C.affineSchemeClassify t P Q hb ≫ C.first.val = P.val ∧
    C.affineSchemeClassify t P Q hb ≫ C.second.val = Q.val :=
  (Classical.choose_spec (C.existsUnique_affineSchemeClassify t P Q hb)).1

theorem affineSchemeClassify_unique (v : T ⟶ Spec (CommRingCat.of C.carrier))
    (hv : v ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (CoordinateRing R) C.carrier)) = t ∧
      v ≫ C.first.val = P.val ∧ v ≫ C.second.val = Q.val) :
    v = C.affineSchemeClassify t P Q hb :=
  (Classical.choose_spec (C.existsUnique_affineSchemeClassify t P Q hb)).2 v hv

end VasiuICM.StandardModularUniversalProjectiveCurve.ThreePowerBasisAlgebra
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.ThreePowerBasisAlgebra.existsUnique_affineSchemeClassify
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.ThreePowerBasisAlgebra.affineSchemeClassify_spec
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.ThreePowerBasisAlgebra.affineSchemeClassify_unique
