import RequestProject.Vasiu.OriginalUniversalCoefficientCartesian
import RequestProject.Vasiu.OriginalPrescribedCoefficientStageMap
import RequestProject.Vasiu.OriginalPrescribedStageFamilySectionProjections
import RequestProject.Vasiu.DirectIteratedCartesianSectionComparison
import RequestProject.Vasiu.OriginalMarkedComparisonMatrixBaseChangeEquality

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original stage-family comparison across a ground-ring change.
No classifier equation is assumed, and neither native family is replaced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
variable {i : UnitDrinfeldLevel R} {j : UnitDrinfeldLevel S}
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra S j)
  (hn : i.val = j.val)

def originalPrescribedCoefficientStageRingHom : D.carrier →+* E.carrier :=
  (Spec.preimage (originalPrescribedCoefficientStageMap R S D E hn)).hom

@[simp] theorem originalPrescribedCoefficientStageRingHom_spec :
    Spec.map (CommRingCat.ofHom (originalPrescribedCoefficientStageRingHom R S D E hn)) =
      originalPrescribedCoefficientStageMap R S D E hn :=
  Spec.map_preimage _

local notation "a" => originalStageCoefficientMap R D
local notation "c" => originalStageCoefficientMap S E ≫ Spec.map (CommRingCat.ofHom (coordMap R S))
local notation "b" => Spec.map (CommRingCat.ofHom (originalPrescribedCoefficientStageRingHom R S D E hn))
local notation "MD" => originalStageMarkedFamily R D
local notation "ME" => originalStageMarkedFamily S E

theorem originalCoefficientFamily_base : c = b ≫ a := by
  change Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing S) E.carrier)) ≫
    Spec.map (CommRingCat.ofHom (coordMap R S)) =
    Spec.map (CommRingCat.ofHom (originalPrescribedCoefficientStageRingHom R S D E hn)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier))
  rw [originalPrescribedCoefficientStageRingHom_spec]
  rw [← D.baseMap_eq_spec, ← E.baseMap_eq_spec]
  exact (originalPrescribedCoefficientStageMap_spec R S D E hn).1.symm

theorem originalCoefficientFamily_cartesian :
    IsPullback
      (pullback.fst (universalAbelianScheme S).hom (originalStageCoefficientMap S E) ≫
        originalUniversalCoefficientMap R S)
      (ME).family.hom (universalAbelianScheme R).hom c :=
  (IsPullback.of_hasPullback (universalAbelianScheme S).hom
    (originalStageCoefficientMap S E)).paste_horiz
      (originalUniversalCoefficientMap_cartesian R S)

def originalCoefficientFamilyIso :
    (ME).family.carrier ≅
      ((MD).baseChange (originalPrescribedCoefficientStageRingHom R S D E hn)).family.carrier :=
  (originalCoefficientFamily_cartesian R S E).isoPullback ≪≫
    directIteratedCartesianIso (universalAbelianScheme R).hom a b c
      (originalCoefficientFamily_base R S D E hn)

@[reassoc] theorem originalCoefficientFamilyIso_over :
    (originalCoefficientFamilyIso R S D E hn).hom ≫
      ((MD).baseChange (originalPrescribedCoefficientStageRingHom R S D E hn)).family.hom =
      (ME).family.hom := by
  change ((originalCoefficientFamily_cartesian R S E).isoPullback.hom ≫
    (directIteratedCartesianIso (universalAbelianScheme R).hom a b c
      (originalCoefficientFamily_base R S D E hn)).hom) ≫
      pullback.snd (pullback.snd (universalAbelianScheme R).hom a) b =
    pullback.snd (universalAbelianScheme S).hom (originalStageCoefficientMap S E)
  rw [Category.assoc, directIteratedCartesianIso_snd,
    IsPullback.isoPullback_hom_snd]
  rfl

@[reassoc] theorem originalCoefficientFamilyIso_projection :
    (originalCoefficientFamilyIso R S D E hn).hom ≫
      pullback.fst (MD).family.hom b ≫
      pullback.fst (universalAbelianScheme R).hom a =
    pullback.fst (universalAbelianScheme S).hom (originalStageCoefficientMap S E) ≫
      originalUniversalCoefficientMap R S := by
  change ((originalCoefficientFamily_cartesian R S E).isoPullback.hom ≫
    (directIteratedCartesianIso (universalAbelianScheme R).hom a b c
      (originalCoefficientFamily_base R S D E hn)).hom) ≫
      pullback.fst (pullback.snd (universalAbelianScheme R).hom a) b ≫
        pullback.fst (universalAbelianScheme R).hom a = _
  rw [Category.assoc, directIteratedCartesianIso_fst_fst,
    IsPullback.isoPullback_hom_fst]

theorem originalCoefficientFamilyIso_section
    (P : SchemeHomOver (𝟙 (Spec (.of D.carrier))) (MD).family.hom)
    (Q : SchemeHomOver (𝟙 (Spec (.of E.carrier))) (ME).family.hom)
    (hPQ : Q.val ≫ pullback.fst (universalAbelianScheme S).hom
        (originalStageCoefficientMap S E) ≫ originalUniversalCoefficientMap R S =
      b ≫ P.val ≫ pullback.fst (universalAbelianScheme R).hom a) :
    Q.val ≫ (originalCoefficientFamilyIso R S D E hn).hom =
      ((MD).family.localMarkedLiftSection b P).val := by
  rw [localMarkedLiftSection_eq_sectionBaseChangeLift]
  let ec := (originalCoefficientFamily_cartesian R S E).isoPullback
  have hs : (Q.val ≫ ec.hom) ≫ pullback.snd (universalAbelianScheme R).hom c = 𝟙 _ := by
    rw [Category.assoc]
    change Q.val ≫ (originalCoefficientFamily_cartesian R S E).isoPullback.hom ≫
      pullback.snd (universalAbelianScheme R).hom c = 𝟙 _
    rw [IsPullback.isoPullback_hom_snd]
    exact Q.property
  have hst : (Q.val ≫ ec.hom) ≫ pullback.fst (universalAbelianScheme R).hom c =
      b ≫ P.val ≫ pullback.fst (universalAbelianScheme R).hom a := by
    rw [Category.assoc]
    change Q.val ≫ (originalCoefficientFamily_cartesian R S E).isoPullback.hom ≫
      pullback.fst (universalAbelianScheme R).hom c = _
    rw [IsPullback.isoPullback_hom_fst]
    exact hPQ
  have ht : P.val ≫ pullback.snd (universalAbelianScheme R).hom a = 𝟙 _ := P.property
  have hh := directIteratedCartesianIso_section (universalAbelianScheme R).hom a b c
    (originalCoefficientFamily_base R S D E hn) (Q.val ≫ ec.hom) hs P.val ht hst
  change Q.val ≫ (ec.hom ≫ (directIteratedCartesianIso
    (universalAbelianScheme R).hom a b c (originalCoefficientFamily_base R S D E hn)).hom) = _
  exact (Category.assoc _ _ _).symm.trans hh

theorem originalCoefficientFamilyIso_origin :
    (ME).family.one ≫ (originalCoefficientFamilyIso R S D E hn).hom =
      ((MD).baseChange (originalPrescribedCoefficientStageRingHom R S D E hn)).family.one := by
  have h := originalCoefficientFamilyIso_section R S D E hn
    ⟨(MD).family.one, (MD).family.one_hom⟩
    ⟨(ME).family.one, (ME).family.one_hom⟩
  have hp : (ME).family.one ≫ pullback.fst (universalAbelianScheme S).hom
      (originalStageCoefficientMap S E) ≫ originalUniversalCoefficientMap R S =
      b ≫ (MD).family.one ≫ pullback.fst (universalAbelianScheme R).hom a := by
    change ((universalAbelianScheme S).baseChange (originalStageCoefficientMap S E)).one ≫
      pullback.fst (universalAbelianScheme S).hom (originalStageCoefficientMap S E) ≫
        originalUniversalCoefficientMap R S =
      b ≫ ((universalAbelianScheme R).baseChange a).one ≫
        pullback.fst (universalAbelianScheme R).hom a
    rw [← Category.assoc, baseChange_one_comp_fst, Category.assoc,
      originalUniversalCoefficientMap_origin, baseChange_one_comp_fst]
    rw [← Category.assoc, originalCoefficientFamily_base R S D E hn, Category.assoc]
  exact (h hp).trans (by
    rw [localMarkedLiftSection_eq_sectionBaseChangeLift]
    exact sectionBaseChangeLift_originalOne (MD).family b)

theorem originalCoefficientFamilyIso_first :
    (ME).first.val ≫ (originalCoefficientFamilyIso R S D E hn).hom =
      ((MD).baseChange (originalPrescribedCoefficientStageRingHom R S D E hn)).first.val := by
  apply originalCoefficientFamilyIso_section R S D E hn (MD).first (ME).first
  rw [← Category.assoc, originalStageMarkedFamily_first_projection,
    Category.assoc, originalUniversalCoefficientMap_first,
    originalStageMarkedFamily_first_projection]
  rw [← Category.assoc, originalCoefficientFamily_base R S D E hn, Category.assoc]

theorem originalCoefficientFamilyIso_intrinsicFirst :
    (originalStageIntrinsicFirst S E).val ≫
      (originalCoefficientFamilyIso R S D E hn).hom =
    ((MD).family.localMarkedLiftSection b (originalStageIntrinsicFirst R D)).val := by
  apply originalCoefficientFamilyIso_section R S D E hn
  rw [← Category.assoc, originalStageIntrinsicSection_projection,
    originalStageIntrinsicSection_projection, originalPrescribedCoefficientStageRingHom_spec]
  exact (originalPrescribedCoefficientStageMap_spec R S D E hn).2.1.symm

theorem originalCoefficientFamilyIso_second :
    (ME).second.val ≫ (originalCoefficientFamilyIso R S D E hn).hom =
      ((MD).baseChange (originalPrescribedCoefficientStageRingHom R S D E hn)).second.val := by
  apply originalCoefficientFamilyIso_section R S D E hn (MD).second (ME).second
  rw [← Category.assoc, originalStageMarkedFamily_second_projection,
    Category.assoc, originalUniversalCoefficientMap_second,
    originalStageMarkedFamily_second_projection]
  rw [← Category.assoc, originalCoefficientFamily_base R S D E hn, Category.assoc]

theorem originalCoefficientFamilyIso_intrinsicSecond :
    (originalStageIntrinsicSecond S E).val ≫
      (originalCoefficientFamilyIso R S D E hn).hom =
    ((MD).family.localMarkedLiftSection b (originalStageIntrinsicSecond R D)).val := by
  apply originalCoefficientFamilyIso_section R S D E hn
  rw [← Category.assoc, originalStageIntrinsicSection_projection,
    originalStageIntrinsicSection_projection, originalPrescribedCoefficientStageRingHom_spec]
  exact (originalPrescribedCoefficientStageMap_spec R S D E hn).2.2.symm

theorem originalCoefficientFamilyIso_marked :
    OriginalMarkedCarrierComparison (ME).family
      ((MD).baseChange (originalPrescribedCoefficientStageRingHom R S D E hn)).family
      (ME).first (ME).second
      ((MD).baseChange (originalPrescribedCoefficientStageRingHom R S D E hn)).first
      ((MD).baseChange (originalPrescribedCoefficientStageRingHom R S D E hn)).second
      (originalCoefficientFamilyIso R S D E hn) :=
  ⟨originalCoefficientFamilyIso_over R S D E hn,
    originalCoefficientFamilyIso_origin R S D E hn,
    originalCoefficientFamilyIso_first R S D E hn,
    originalCoefficientFamilyIso_second R S D E hn⟩

/-- Matrix alignment uses equal reduced matrices, not coefficient-linearity
of either of the re-marked classifier maps. -/
theorem originalCoefficientFamilyIso_matrix_marked
    (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (hBA : B = A) :
    OriginalMarkedCarrierComparison ((ME).matrix B).family
      (((MD).matrix A).baseChange (originalPrescribedCoefficientStageRingHom R S D E hn)).family
      ((ME).matrix B).first ((ME).matrix B).second
      (((MD).matrix A).baseChange (originalPrescribedCoefficientStageRingHom R S D E hn)).first
      (((MD).matrix A).baseChange (originalPrescribedCoefficientStageRingHom R S D E hn)).second
      (OriginalMarkedFamily.matrixBaseChangeIsoOfEq (MD) (ME)
        (originalPrescribedCoefficientStageRingHom R S D E hn)
        (originalCoefficientFamilyIso R S D E hn) A B) :=
  OriginalMarkedFamily.markedComparison_matrixBaseChange_of_eq
    (MD) (ME) (originalPrescribedCoefficientStageRingHom R S D E hn)
    (originalCoefficientFamilyIso R S D E hn)
    (originalCoefficientFamilyIso_marked R S D E hn) A B hBA

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCoefficientFamilyIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCoefficientFamilyIso_marked
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCoefficientFamilyIso_intrinsicFirst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCoefficientFamilyIso_intrinsicSecond
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalCoefficientFamilyIso_matrix_marked
