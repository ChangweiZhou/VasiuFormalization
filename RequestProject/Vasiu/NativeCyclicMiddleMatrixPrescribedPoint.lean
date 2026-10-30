import RequestProject.Vasiu.NativeCyclicMiddleMatrixHigherSections
import RequestProject.Vasiu.OriginalMarkedClassifierPrescribedPoint

/-! The actual second quotient gives a point of the original prescribed
finite-level moduli at its NEW coefficient classifier. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
local notation "H" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family
  (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C))
local notation "q" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C

local notation "M" => cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C
local notation "U" => cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu A B hb C
local notation "V" => cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu A B hb C
variable {i : UnitDrinfeldLevel R0} (hi : i.val = 3*N)
variable (D : OriginalPrescribedDrinfeldAlgebra R0 i)

include hi in
theorem cyclicMiddleMatrix_exists_prescribedPoint :
    ∃ l : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of D.carrier),
      l ≫ D.baseMap = Spec.map (CommRingCat.ofHom
        (OriginalMarkedFamily.classifierAlgHom R0 M).toRingHom) ∧
      l ≫ D.first.val = (OriginalMarkedFamily.classifierProjectedSection R0 M U).val ∧
      l ≫ D.second.val = (OriginalMarkedFamily.classifierProjectedSection R0 M V).val := by
  apply OriginalMarkedFamily.exists_classifierPrescribedPoint
  · rw [hi]
    exact cyclicMiddleMatrixHigher_basis R0 W e d N he hd hu A B hb C
  · have hN : i.val/3=N := by omega
    rw [hN]
    exact cyclicMiddleMatrixHigher_lower_first R0 W e d N he hd hu A B hb C
  · have hN : i.val/3=N := by omega
    rw [hN]
    exact cyclicMiddleMatrixHigher_lower_second R0 W e d N he hd hu A B hb C

def cyclicMiddleMatrixPrescribedPoint :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of D.carrier) :=
  Classical.choose (cyclicMiddleMatrix_exists_prescribedPoint R0 W e d N he hd hu A B hb C hi D)

theorem cyclicMiddleMatrixPrescribedPoint_spec :
    let l := cyclicMiddleMatrixPrescribedPoint R0 W e d N he hd hu A B hb C hi D
    l ≫ D.baseMap = Spec.map (CommRingCat.ofHom
      (OriginalMarkedFamily.classifierAlgHom R0 M).toRingHom) ∧
    l ≫ D.first.val = (OriginalMarkedFamily.classifierProjectedSection R0 M U).val ∧
    l ≫ D.second.val = (OriginalMarkedFamily.classifierProjectedSection R0 M V).val :=
  Classical.choose_spec (cyclicMiddleMatrix_exists_prescribedPoint R0 W e d N he hd hu A B hb C hi D)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrix_exists_prescribedPoint
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixPrescribedPoint_spec
