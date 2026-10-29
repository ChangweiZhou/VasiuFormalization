import RequestProject.Vasiu.UniversalPrescribedThreePowerAlgebraChoice
import RequestProject.Vasiu.ThreePowerSectionTransitionArithmetic

/-! The actual closed refinement classifies a supplied genuine higher basis
with its exact prescribed lower marking. This returns both generator readbacks,
needed to compare adjacent lifts with the original point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (T : Type) [CommRing T] [Algebra (CoordinateRing R) T]

theorem exists_prescribedThreePower_point_of_basis (r : ℕ)
    (P Q : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)))
      (universalAbelianScheme R).hom)
    (hb : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver (3^(r+1))
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T))) P Q)
    (hP : ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ (3^r) P).val = Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)) ≫
        (universalIntrinsicFirst R).val)
    (hQ : ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ (3^r) Q).val = Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)) ≫
        (universalIntrinsicSecond R).val) :
    ∃ l : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (prescribedThreePowerAlgebra R r).carrier),
      l ≫ (prescribedThreePowerAlgebra R r).baseMap =
        Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)) ∧
      l ≫ (prescribedThreePowerAlgebra R r).first.val = P.val ∧
      l ≫ (prescribedThreePowerAlgebra R r).second.val = Q.val := by
  let C := threePowerBasisAlgebra R r
  let D := prescribedThreePowerAlgebra R r
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let g := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T))
  let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.carrier))
  let ψ := C.classify P Q hb
  let u := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  have hu : u ≫ t = g := by
    change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.carrier)) = _
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact ψ.commutes a
  have hspec : u ≫ C.first.val = P.val ∧ u ≫ C.second.val = Q.val :=
    C.classify_spec P Q hb
  have hp : u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t (3^r) C.first).val =
      (u ≫ t) ≫ (universalIntrinsicFirst R).val := by
    rw [G.native_nsmul_val,← Category.assoc,hspec.1,← G.native_nsmul_val g (3^r) P,hP,hu]
  have hq : u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t (3^r) C.second).val =
      (u ≫ t) ≫ (universalIntrinsicSecond R).val := by
    rw [G.native_nsmul_val,← Category.assoc,hspec.2,← G.native_nsmul_val g (3^r) Q,hQ,hu]
  obtain ⟨l,hl,_⟩ := (D.lifting_iff (Spec (CommRingCat.of T)) u).mp ⟨hp,hq⟩
  refine ⟨l,?_,?_,?_⟩
  · change l ≫ (D.cutMap ≫ t) = g
    rw [← Category.assoc,hl,hu]
  · change l ≫ (D.cutMap ≫ C.first.val) = _
    rw [← Category.assoc,hl,hspec.1]
  · change l ≫ (D.cutMap ≫ C.second.val) = _
    rw [← Category.assoc,hl,hspec.2]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.exists_prescribedThreePower_point_of_basis
