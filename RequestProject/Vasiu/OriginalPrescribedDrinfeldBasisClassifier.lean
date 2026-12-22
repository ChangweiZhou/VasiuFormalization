import RequestProject.Vasiu.OriginalPrescribedDrinfeldAlgebraChoice
import RequestProject.Vasiu.ThreePowerSectionTransitionArithmetic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual closed refinement classifies a supplied genuine higher basis
with its exact prescribed lower marking. This returns both generator readbacks,
needed to compare adjacent lifts with the original point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (T : Type) [CommRing T] [Algebra (CoordinateRing R) T]

theorem exists_originalPrescribedDrinfeld_point_of_basis
    {i : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R i)
    (P Q : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)))
      (universalAbelianScheme R).hom)
    (hb : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver i.val
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T))) P Q)
    (hP : ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ (i.val/3) P).val = Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)) ≫
        (universalIntrinsicFirst R).val)
    (hQ : ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      _ (i.val/3) Q).val = Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)) ≫
        (universalIntrinsicSecond R).val) :
    ∃ l : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of D.carrier),
      l ≫ D.baseMap =
        Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)) ∧
      l ≫ D.first.val = P.val ∧
      l ≫ D.second.val = Q.val := by
  let C := universalDrinfeldPackage R i
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let g := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T))
  let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.B₀))
  let x : (universalDrinfeldLevelModuliDatum R i.val).Pt T := ⟨(P,Q),hb⟩
  let ψ := C.classify x
  let u := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  have hu : u ≫ t = g := by
    change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.B₀)) = _
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact ψ.commutes a
  have hspec : u ≫ C.univ.1.1.val = P.val ∧ u ≫ C.univ.1.2.val = Q.val :=
    ⟨congrArg (fun y : (universalDrinfeldLevelModuliDatum R i.val).Pt T => y.1.1.val)
      (C.map_classify x),
     congrArg (fun y : (universalDrinfeldLevelModuliDatum R i.val).Pt T => y.1.2.val)
      (C.map_classify x)⟩
  have hp : u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t (i.val/3) C.univ.1.1).val =
      (u ≫ t) ≫ (universalIntrinsicFirst R).val := by
    rw [G.native_nsmul_val,← Category.assoc,hspec.1,← G.native_nsmul_val g (i.val/3) P,hP,hu]
  have hq : u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t (i.val/3) C.univ.1.2).val =
      (u ≫ t) ≫ (universalIntrinsicSecond R).val := by
    rw [G.native_nsmul_val,← Category.assoc,hspec.2,← G.native_nsmul_val g (i.val/3) Q,hQ,hu]
  obtain ⟨l,hl,_⟩ := (D.lifting_iff (Spec (CommRingCat.of T)) u).mp ⟨hp,hq⟩
  refine ⟨l,?_,?_,?_⟩
  · change l ≫ (D.cutMap ≫ t) = g
    rw [← Category.assoc,hl,hu]
  · change l ≫ (D.cutMap ≫ C.univ.1.1.val) = _
    rw [← Category.assoc,hl,hspec.1]
  · change l ≫ (D.cutMap ≫ C.univ.1.2.val) = _
    rw [← Category.assoc,hl,hspec.2]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.exists_originalPrescribedDrinfeld_point_of_basis
