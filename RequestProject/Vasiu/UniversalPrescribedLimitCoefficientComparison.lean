import RequestProject.Vasiu.UniversalPrescribedLimitFieldFamily
import RequestProject.Vasiu.UniversalMarkedPullbackObject
import RequestProject.Vasiu.PointedIteratedPullbackComparison
import RequestProject.Vasiu.SpecOverNativeAlgebraMap

/-! The actual field family classified by an over-ground limit point agrees
with the independently defined universal marked pullback at its native
coefficient algebra map. Ground compatibility is explicit; no scalar structure
is replaced. The comparison is the genuine iterated-pullback isomorphism. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable {K : Type} [Field K] [Algebra R K]
variable (h : Spec (CommRingCat.of K) ⟶ prescribedThreePowerLimitScheme R)
variable (hground : (h ≫ prescribedThreePowerLimitBase R) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R K)))

def prescribedLimitPointCoefficient : CoordinateRing R →ₐ[R] K :=
  specOverNativeAlgHom (h ≫ prescribedThreePowerLimitBase R) hground

theorem prescribedLimitPointCoefficient_spec :
    Spec.map (CommRingCat.ofHom (prescribedLimitPointCoefficient R h hground).toRingHom) =
      h ≫ prescribedThreePowerLimitBase R :=
  specOverNativeAlgHom_spec _ _

def prescribedLimitFieldCoefficientIso : (prescribedLimitFieldFamily R h).carrier ≅
    (universalMarkedPullbackObject R (prescribedLimitPointCoefficient R h hground)).carrier :=
  iteratedPullbackComparison (universalAbelianScheme R).hom (prescribedThreePowerLimitBase R) h
    (Spec.map (CommRingCat.ofHom (prescribedLimitPointCoefficient R h hground).toRingHom))
    (prescribedLimitPointCoefficient_spec R h hground).symm

theorem prescribedLimitFieldCoefficientIso_over :
    (prescribedLimitFieldCoefficientIso R h hground).hom ≫
      (universalMarkedPullbackObject R (prescribedLimitPointCoefficient R h hground)).hom =
        (prescribedLimitFieldFamily R h).hom :=
  iteratedPullbackComparison_hom_snd _ _ _ _ _

theorem prescribedLimitFieldCoefficientIso_origin :
    (prescribedLimitFieldFamily R h).one ≫ (prescribedLimitFieldCoefficientIso R h hground).hom =
      (universalMarkedPullbackObject R (prescribedLimitPointCoefficient R h hground)).one := by
  let A := universalAbelianScheme R
  let t := prescribedThreePowerLimitBase R
  let k := Spec.map (CommRingCat.ofHom (prescribedLimitPointCoefficient R h hground).toRingHom)
  apply pullback.hom_ext
  · rw [Category.assoc]
    change ((A.baseChange t).baseChange h).one ≫
      (iteratedPullbackComparison A.hom t h k (prescribedLimitPointCoefficient_spec R h hground).symm).hom ≫
        pullback.fst A.hom k = (A.baseChange k).one ≫ pullback.fst A.hom k
    rw [iteratedPullbackComparison_hom_fst,← Category.assoc]
    change (((A.baseChange t).baseChange h).one ≫ pullback.fst (A.baseChange t).hom h) ≫
      pullback.fst A.hom t = (A.baseChange k).one ≫ pullback.fst A.hom k
    rw [(A.baseChange t).baseChange_one_comp_fst,Category.assoc,A.baseChange_one_comp_fst,
      A.baseChange_one_comp_fst,← Category.assoc]
    exact congrArg (fun f => f ≫ A.one) (prescribedLimitPointCoefficient_spec R h hground).symm
  · rw [Category.assoc]
    change ((A.baseChange t).baseChange h).one ≫
      (iteratedPullbackComparison A.hom t h k (prescribedLimitPointCoefficient_spec R h hground).symm).hom ≫
        pullback.snd A.hom k = (A.baseChange k).one ≫ pullback.snd A.hom k
    rw [iteratedPullbackComparison_hom_snd]
    change ((A.baseChange t).baseChange h).one ≫ pullback.snd (A.baseChange t).hom h =
      (A.baseChange k).one ≫ pullback.snd A.hom k
    rw [(A.baseChange t).baseChange_one_comp_snd,A.baseChange_one_comp_snd]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitPointCoefficient_spec
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitFieldCoefficientIso_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitFieldCoefficientIso_origin
