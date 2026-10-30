import RequestProject.Vasiu.NativeCyclicHigherMarkedFamilyData
import RequestProject.Vasiu.OriginalMarkedClassifierPrescribedPoint

/-! One original upper basis produces an outgoing prescribed-level point via
its actual cyclic quotient and the SAME full-three classifier. The output
coefficient point is the produced classifier map, not the original point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hunit : IsUnit ((d*(3*N) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) A B)

theorem nativeCyclicHigher_exists_prescribedPoint
    {i : UnitDrinfeldLevel R0} (hi : i.val = 3*N)
    (D : OriginalPrescribedDrinfeldAlgebra R0 i) :
    let M := nativeCyclicHigherMarkedFamily W d N hd hunit A B hupper
    let U := nativeCyclicHigherMarkedFirst W d N hd hunit A B hupper
    let V := nativeCyclicHigherMarkedSecond W d N hd hunit A B hupper
    ∃ l : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of D.carrier),
      l ≫ D.baseMap = Spec.map (CommRingCat.ofHom
        (OriginalMarkedFamily.classifierAlgHom R0 M).toRingHom) ∧
      l ≫ D.first.val = (OriginalMarkedFamily.classifierProjectedSection R0 M U).val ∧
      l ≫ D.second.val = (OriginalMarkedFamily.classifierProjectedSection R0 M V).val := by
  dsimp only
  apply OriginalMarkedFamily.exists_classifierPrescribedPoint
  · rw [hi]
    exact nativeCyclicHigherMarked_basis W d N hd hunit A B hupper
  · have he : i.val/3 = N := by omega
    rw [he]
    exact nativeCyclicHigherMarked_lower_first W d N hd hunit A B hupper
  · have he : i.val/3 = N := by omega
    rw [he]
    exact nativeCyclicHigherMarked_lower_second W d N hd hunit A B hupper

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigher_exists_prescribedPoint
