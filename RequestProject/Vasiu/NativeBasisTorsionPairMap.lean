import RequestProject.Vasiu.NativeTorsionPairLabels

/-! A full native basis determines a unique literal point of the native
n-torsion pair scheme. No representer, étale locus, or chosen coordinates
are substituted for the original two sections. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))

def torsionSectionLift (n : ℕ) (P : SchemeHomOver t G.hom)
    (hP : (schemeHomOverToOverHom P)^n = 1) : T ⟶ (G.torsion n).carrier :=
  pullback.lift P.val t ((G.section_pow_eq_one_iff t P n).mp hP)

#check VasiuICM.CommGroupSchemeOver.torsionSectionLift

 @[reassoc] theorem torsionSectionLift_incl (n : ℕ) (P : SchemeHomOver t G.hom)
    (hP : (schemeHomOverToOverHom P)^n = 1) :
    G.torsionSectionLift t n P hP ≫ G.torsionIncl n = P.val :=
  pullback.lift_fst _ _ _

 @[reassoc] theorem torsionSectionLift_over (n : ℕ) (P : SchemeHomOver t G.hom)
    (hP : (schemeHomOverToOverHom P)^n = 1) :
    G.torsionSectionLift t n P hP ≫ (G.torsion n).hom = t :=
  pullback.lift_snd _ _ _

variable [IsSeparated G.hom] {n : ℕ} (hn : 2 ≤ n)
variable (P Q : SchemeHomOver t G.hom) (hb : G.IsDrinfeldBasisOver n t P Q)

def basisTorsionPairMap : T ⟶ G.torsionPair n :=
  pullback.lift
    (G.torsionSectionLift t n P (hb.generators_pow_eq_one G t hn).1)
    (G.torsionSectionLift t n Q (hb.generators_pow_eq_one G t hn).2)
    (by rw [G.torsionSectionLift_over, G.torsionSectionLift_over])

 @[reassoc] theorem basisTorsionPairMap_first :
    G.basisTorsionPairMap t hn P Q hb ≫ (G.torsionPairFirst n).val = P.val := by
  change G.basisTorsionPairMap t hn P Q hb ≫ pullback.fst _ _ ≫ G.torsionIncl n = _
  rw [basisTorsionPairMap, pullback.lift_fst_assoc, torsionSectionLift_incl]

 @[reassoc] theorem basisTorsionPairMap_second :
    G.basisTorsionPairMap t hn P Q hb ≫ (G.torsionPairSecond n).val = Q.val := by
  change G.basisTorsionPairMap t hn P Q hb ≫ pullback.snd _ _ ≫ G.torsionIncl n = _
  rw [basisTorsionPairMap, pullback.lift_snd_assoc, torsionSectionLift_incl]

 @[reassoc] theorem basisTorsionPairMap_over :
    G.basisTorsionPairMap t hn P Q hb ≫ G.torsionPairBase n = t := by
  change G.basisTorsionPairMap t hn P Q hb ≫ pullback.fst _ _ ≫ (G.torsion n).hom = _
  rw [basisTorsionPairMap, pullback.lift_fst_assoc, torsionSectionLift_over]

 theorem basisTorsionPairMap_unique (v : T ⟶ G.torsionPair n)
    (hP : v ≫ (G.torsionPairFirst n).val = P.val)
    (hQ : v ≫ (G.torsionPairSecond n).val = Q.val) :
    v = G.basisTorsionPairMap t hn P Q hb := by
  apply pullback.hom_ext
  · apply (cancel_mono (G.torsionIncl n)).mp
    simpa only [Category.assoc] using! hP.trans
      (G.basisTorsionPairMap_first t hn P Q hb).symm
  · apply (cancel_mono (G.torsionIncl n)).mp
    simpa only [Category.assoc] using! hQ.trans
      (G.basisTorsionPairMap_second t hn P Q hb).symm

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.basisTorsionPairMap_first
#print axioms VasiuICM.CommGroupSchemeOver.basisTorsionPairMap_second
#print axioms VasiuICM.CommGroupSchemeOver.basisTorsionPairMap_over
#print axioms VasiuICM.CommGroupSchemeOver.basisTorsionPairMap_unique
