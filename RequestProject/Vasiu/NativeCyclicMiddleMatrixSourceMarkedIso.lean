import RequestProject.Vasiu.NativeCyclicHigherSourceIsoLabels
import RequestProject.Vasiu.ClassifierNativeSourceIsoSection
import RequestProject.Vasiu.NativeCyclicMiddleMatrixNormalizedInput

/-! Actual source-group-isomorphism naturality through the first quotient,
its arbitrary middle re-marking, and its classifier-native model. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W V : WeierstrassCurve R) [W.IsElliptic] [V.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2≤e)
variable (hu : IsUnit ((e*(3*(d*N)):ℕ):R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (A' B' : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme V).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (hb' : (projectiveCommGroupScheme V).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A' B')
variable (E : Grp.mk (projectiveCommGroupScheme W).overObj ≅ Grp.mk (projectiveCommGroupScheme V).overObj)
variable (hA : schemeHomOverToOverHom A ≫ E.hom.hom.hom=schemeHomOverToOverHom A')
variable (hB : schemeHomOverToOverHom B ≫ E.hom.hom.hom=schemeHomOverToOverHom B')
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
local notation "MW" => cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C
local notation "MV" => cyclicMiddleMatrixMarkedSource V e d N he hu A' B' hb' C
local notation "UW" => cyclicMiddleMatrixFirst W e d N he hu A B hb C
local notation "VW" => cyclicMiddleMatrixSecond W e d N he hu A B hb C
local notation "UV" => cyclicMiddleMatrixFirst V e d N he hu A' B' hb' C
local notation "VV" => cyclicMiddleMatrixSecond V e d N he hu A' B' hb' C
def cyclicMiddleMatrixSourceMarkedIso :
    Grp.mk (AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family MW)).overObj ≅
      Grp.mk (AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family MV)).overObj :=
  nativeCyclicHigherSourceGroupIso W V e (d*N) he hu A B A' B' hb hb' E hA
local notation "E1" => cyclicMiddleMatrixSourceMarkedIso W V e d N he hu A B A' B' hb hb' E hA C

theorem cyclicMiddleMatrixSourceMarkedIso_hom_left :
    (E1).hom.hom.hom.left =
      (nativeCyclicHigherSourceIso W V e (d*N) he hu A B A' B' hb hb' E hA).hom := rfl

include hA in
theorem cyclicMiddleMatrixSourceIso_firstQuotient_first :
    schemeHomOverToOverHom (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb) ≫ (E1).hom.hom.hom =
      schemeHomOverToOverHom (nativeCyclicHigherMarkedFirst V e (d*N) he hu A' B' hb') := by
  apply Over.OverMorphism.ext
  change _ ≫ (E1).hom.hom.hom.left = _
  rw [cyclicMiddleMatrixSourceMarkedIso_hom_left]
  exact nativeCyclicHigherSourceIso_higher_first W V e (d*N) he hu A B A' B' hb hb' E hA

include hA hB in
theorem cyclicMiddleMatrixSourceIso_firstQuotient_second :
    schemeHomOverToOverHom (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb) ≫ (E1).hom.hom.hom =
      schemeHomOverToOverHom (nativeCyclicHigherMarkedSecond V e (d*N) he hu A' B' hb') := by
  apply Over.OverMorphism.ext
  change _ ≫ (E1).hom.hom.hom.left = _
  rw [cyclicMiddleMatrixSourceMarkedIso_hom_left]
  exact nativeCyclicHigherSourceIso_higher_second W V e (d*N) he hu A B A' B' hb hb' E hA hB

/-- Dec 2 Mathlib: the two matrix-section statements below follow from this general one, whose
proof the kernel checks once over an arbitrary group isomorphism (checking the same `simp`
proof on the concrete families timed out). -/
theorem matrixSection_comp_grpIso {R' : Type} [CommRing R']
    (G H : CommGroupSchemeOver (Spec (CommRingCat.of R')))
    (Φ : Grp.mk G.overObj ≅ Grp.mk H.overObj) {n : ℕ} [NeZero n]
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R'))) G.hom)
    (P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R'))) H.hom)
    (hP : schemeHomOverToOverHom P ≫ Φ.hom.hom.hom = schemeHomOverToOverHom P')
    (hQ : schemeHomOverToOverHom Q ≫ Φ.hom.hom.hom = schemeHomOverToOverHom Q')
    (M : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    (schemeHomOverToOverHom (G.matrixFirstSection (𝟙 _) P Q M) ≫ Φ.hom.hom.hom =
        schemeHomOverToOverHom (H.matrixFirstSection (𝟙 _) P' Q' M)) ∧
      (schemeHomOverToOverHom (G.matrixSecondSection (𝟙 _) P Q M) ≫ Φ.hom.hom.hom =
        schemeHomOverToOverHom (H.matrixSecondSection (𝟙 _) P' Q' M)) := by
  constructor <;>
  simp only [CommGroupSchemeOver.matrixFirstSection, CommGroupSchemeOver.matrixSecondSection,
    CommGroupSchemeOver.toAnthropicRelativeGroupLaw_linComb, MonObj.mul_comp, MonObj.pow_comp, hP, hQ]

include hA in
private theorem cyclicMiddleMatrixSourceIso_firstQuotient_first' :
    schemeHomOverToOverHom (f := (MW).family.hom) (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb) ≫
        (E1).hom.hom.hom =
      schemeHomOverToOverHom (f := (MV).family.hom) (nativeCyclicHigherMarkedFirst V e (d*N) he hu A' B' hb') := by
  apply Over.OverMorphism.ext
  change _ ≫ (E1).hom.hom.hom.left = _
  rw [cyclicMiddleMatrixSourceMarkedIso_hom_left]
  exact nativeCyclicHigherSourceIso_higher_first W V e (d*N) he hu A B A' B' hb hb' E hA

include hA hB in
private theorem cyclicMiddleMatrixSourceIso_firstQuotient_second' :
    schemeHomOverToOverHom (f := (MW).family.hom) (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb) ≫
        (E1).hom.hom.hom =
      schemeHomOverToOverHom (f := (MV).family.hom) (nativeCyclicHigherMarkedSecond V e (d*N) he hu A' B' hb') := by
  apply Over.OverMorphism.ext
  change _ ≫ (E1).hom.hom.hom.left = _
  rw [cyclicMiddleMatrixSourceMarkedIso_hom_left]
  exact nativeCyclicHigherSourceIso_higher_second W V e (d*N) he hu A B A' B' hb hb' E hA hB

include hA hB in
theorem cyclicMiddleMatrixSourceIso_middle_first :
    schemeHomOverToOverHom UW ≫ (E1).hom.hom.hom=schemeHomOverToOverHom UV := by
  have h := matrixSection_comp_grpIso (n := 3*(d*N)) (MW).family.toCommGroupSchemeOver
    (MV).family.toCommGroupSchemeOver (E1) (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb) (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb) (nativeCyclicHigherMarkedFirst V e (d*N) he hu A' B' hb') (nativeCyclicHigherMarkedSecond V e (d*N) he hu A' B' hb')
    (cyclicMiddleMatrixSourceIso_firstQuotient_first' W V e d N he hu A B A' B' hb hb' E hA C)
    (cyclicMiddleMatrixSourceIso_firstQuotient_second' W V e d N he hu A B A' B' hb hb' E hA hB C) C.val
  have hW : schemeHomOverToOverHom UW = schemeHomOverToOverHom
      ((MW).family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb) (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb) C.val) := rfl
  have hV : schemeHomOverToOverHom UV = schemeHomOverToOverHom
      ((MV).family.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) (nativeCyclicHigherMarkedFirst V e (d*N) he hu A' B' hb') (nativeCyclicHigherMarkedSecond V e (d*N) he hu A' B' hb') C.val) := rfl
  rw [hW, hV]
  exact h.1

include hA hB in
theorem cyclicMiddleMatrixSourceIso_middle_second :
    schemeHomOverToOverHom VW ≫ (E1).hom.hom.hom=schemeHomOverToOverHom VV := by
  have h := matrixSection_comp_grpIso (n := 3*(d*N)) (MW).family.toCommGroupSchemeOver
    (MV).family.toCommGroupSchemeOver (E1) (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb) (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb) (nativeCyclicHigherMarkedFirst V e (d*N) he hu A' B' hb') (nativeCyclicHigherMarkedSecond V e (d*N) he hu A' B' hb')
    (cyclicMiddleMatrixSourceIso_firstQuotient_first' W V e d N he hu A B A' B' hb hb' E hA C)
    (cyclicMiddleMatrixSourceIso_firstQuotient_second' W V e d N he hu A B A' B' hb hb' E hA hB C) C.val
  have hW : schemeHomOverToOverHom VW = schemeHomOverToOverHom
      ((MW).family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb) (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb) C.val) := rfl
  have hV : schemeHomOverToOverHom VV = schemeHomOverToOverHom
      ((MV).family.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) (nativeCyclicHigherMarkedFirst V e (d*N) he hu A' B' hb') (nativeCyclicHigherMarkedSecond V e (d*N) he hu A' B' hb') C.val) := rfl
  rw [hW, hV]
  exact h.2

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceIso_middle_first
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceIso_middle_second
