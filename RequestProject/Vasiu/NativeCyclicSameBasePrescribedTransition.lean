import RequestProject.Vasiu.NativeCyclicHigherMarkedLabelsDivisibility
import RequestProject.Vasiu.NativeCyclicHigherPrescribedPoint
import RequestProject.Vasiu.OriginalMarkedClassifierFamilyTransition

/-! Actual compatible outgoing prescribed points on one SAME base. Both
points and all six coefficient/generator readbacks are produced from the
original upper basis. This is not a cross-ring/source-tower transition or
a full adelic-action assertion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

def classifierPointSpec (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
    (F : OriginalMarkedFamily T) {i : UnitDrinfeldLevel R0}
    (D : OriginalPrescribedDrinfeldAlgebra R0 i)
    (U V : SchemeHomOver (𝟙 (Spec (.of T))) F.family.hom)
    (l : Spec (.of T) ⟶ Spec (.of D.carrier)) : Prop :=
  l ≫ D.baseMap = Spec.map (CommRingCat.ofHom (classifierAlgHom R0 F).toRingHom) ∧
  l ≫ D.first.val = (classifierProjectedSection R0 F U).val ∧
  l ≫ D.second.val = (classifierProjectedSection R0 F V).val
end VasiuICM.OriginalMarkedFamily
namespace VasiuICM.WeierstrassCubic
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve

theorem nativeCyclicOutputLevel_le (R0 : Type) [CommRing R0]
    {i j : UnitDrinfeldLevel R0} {N M : ℕ} (hi : i.val=3*N) (hj : j.val=3*M)
    (hNM : N ∣ M) : i ≤ j := by
  change i.val ∣ j.val
  rw [hi,hj]
  exact Nat.mul_dvd_mul_left 3 hNM

theorem nativeCyclicSameBase_exists_compatiblePrescribedPoints
    (R0 : Type) [CommRing R0] {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
    (W : WeierstrassCurve R) [W.IsElliptic]
    (d N M : ℕ) [NeZero d] [NeZero N] [NeZero M] (hNM : N ∣ M) (hd : 2 ≤ d)
    (hunit : IsUnit ((d*(3*M) : ℕ) : R))
    (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
    (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*M)) (𝟙 _) A B)
    {i j : UnitDrinfeldLevel R0} (hi : i.val=3*N) (hj : j.val=3*M)
    (D : OriginalPrescribedDrinfeldAlgebra R0 i) (E : OriginalPrescribedDrinfeldAlgebra R0 j) :
    let hunit₀ := nativeCyclicHigherSource_lowerUnit d N M hNM hunit
    let A₀ := (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) A
    let B₀ := (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) B
    let hb₀ := nativeCyclicHigherSource_lowerBasis W d N M hNM hd hunit A B hupper
    ∃ (l : Spec (.of R) ⟶ Spec (.of D.carrier)) (u : Spec (.of R) ⟶ Spec (.of E.carrier)),
      OriginalMarkedFamily.classifierPointSpec R0
        (nativeCyclicHigherMarkedFamily W d N hd hunit₀ A₀ B₀ hb₀) D
        (nativeCyclicHigherMarkedFirst W d N hd hunit₀ A₀ B₀ hb₀)
        (nativeCyclicHigherMarkedSecond W d N hd hunit₀ A₀ B₀ hb₀) l ∧
      OriginalMarkedFamily.classifierPointSpec R0
        (nativeCyclicHigherMarkedFamily W d M hd hunit A B hupper) E
        (nativeCyclicHigherMarkedFirst W d M hd hunit A B hupper)
        (nativeCyclicHigherMarkedSecond W d M hd hunit A B hupper) u ∧
      u ≫ originalPrescribedDrinfeldTransitionMap R0
        (nativeCyclicOutputLevel_le R0 hi hj hNM) (hi.symm ▸ dvd_mul_right 3 N) D E = l := by
  dsimp only
  let hunit₀ := nativeCyclicHigherSource_lowerUnit d N M hNM hunit
  let A₀ := (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) A
  let B₀ := (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) B
  let hb₀ := nativeCyclicHigherSource_lowerBasis W d N M hNM hd hunit A B hupper
  obtain ⟨l,hl,hlP,hlQ⟩ := nativeCyclicHigher_exists_prescribedPoint R0 W d N hd hunit₀ A₀ B₀ hb₀ hi D
  obtain ⟨u,hu,huP,huQ⟩ := nativeCyclicHigher_exists_prescribedPoint R0 W d M hd hunit A B hupper hj E
  refine ⟨l,u,⟨hl,hlP,hlQ⟩,⟨hu,huP,huQ⟩,?_⟩
  have hratio : j.val/i.val=M/N := by
    rw [hi,hj]
    exact Nat.mul_div_mul_left M N (by decide : 0 < 3)
  apply OriginalMarkedFamily.classifierPrescribedPoint_transition_of_family_eq R0
    _ _ (nativeCyclicHigherMarkedFamily_divisibility W d N M hNM hd hunit A B hupper)
    (nativeCyclicOutputLevel_le R0 hi hj hNM) (hi.symm ▸ dvd_mul_right 3 N)
    D E _ _ _ _ ?_ ?_ l u hl hu hlP hlQ huP huQ
  · rw [hratio]
    exact nativeCyclicHigherMarkedFirst_divisibility W d N M hNM hd hunit A B hupper
  · rw [hratio]
    exact nativeCyclicHigherMarkedSecond_divisibility W d N M hNM hd hunit A B hupper
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicSameBase_exists_compatiblePrescribedPoints
