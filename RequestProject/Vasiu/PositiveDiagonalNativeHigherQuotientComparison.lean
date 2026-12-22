import RequestProject.Vasiu.PositiveDiagonalNativeHigherKernelLowering
import RequestProject.Vasiu.NativeEtaleQuotientComparisonGroupIso

/-! Identity-marked higher native quotient compared to the SAME original
period target, not a replacement cyclic quotient. Generator lowering is
produced from the actual high period sections. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic
local instance nativeHigherComparisonElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)
namespace PositiveDiagonalNativePeriodMorphism
variable {J : HodgeDomain} {d : ℕ} {hd : 0 < d}
variable (M : PositiveDiagonalNativePeriodMorphism J d hd)
variable [NeZero d] (N : ℕ) [NeZero N] (hN : 0 < N) (hd2 : 2 ≤ d)
  (hu : IsUnit ((d*(3*N):ℕ):ℂ))

abbrev identityHigherFirst := periodNativeFirstSection J (d*(3*N))
  (Nat.mul_pos hd (Nat.mul_pos (by decide) hN))
abbrev identityHigherSecond := periodNativeSecondSection J (d*(3*N))
  (Nat.mul_pos hd (Nat.mul_pos (by decide) hN))

def identityHigherBasis := periodNativeFirstSecond_isDrinfeldBasis J (d*(3*N))
  (Nat.mul_pos hd (Nat.mul_pos (by decide) hN))

abbrev identityHigherFamily := nativeCyclicHigherMarkedFamily (model J) d N hd2 hu
  (identityHigherFirst (J:=J) (d:=d) (hd:=hd) N hN)
  (identityHigherSecond (J:=J) (d:=d) (hd:=hd) N hN)
  (identityHigherBasis (J:=J) (d:=d) (hd:=hd) N hN)

abbrev identityHigherHom := nativeCyclicHigherMarkedHom (model J) d N hd2 hu
  (identityHigherFirst (J:=J) (d:=d) (hd:=hd) N hN)
  (identityHigherSecond (J:=J) (d:=d) (hd:=hd) N hN)
  (identityHigherBasis (J:=J) (d:=d) (hd:=hd) N hN)

theorem identityHigherQuotient_comparison :
    ∃ E : (identityHigherFamily (J:=J) (d:=d) (hd:=hd) N hN hd2 hu).family.carrier ≅
      projectiveScheme (model (positiveDiagonalPeriodHodge J d hd)),
      (identityHigherHom (J:=J) (d:=d) (hd:=hd) N hN hd2 hu).left ≫ E.hom = M.hom := by
  let W := model J
  let A := identityHigherFirst (J:=J) (d:=d) (hd:=hd) N hN
  let B := identityHigherSecond (J:=J) (d:=d) (hd:=hd) N hN
  let hb := identityHigherBasis (J:=J) (d:=d) (hd:=hd) N hN
  let H := (nativeCyclicHigherMarkedFamily W d N hd2 hu A B hb).family.toCommGroupSchemeOver
  let q := nativeCyclicHigherMarkedHom W d N hd2 hu A B hb
  let P := nativeCyclicHigherKernelFirst W N A
  have hP : P = affinePointToSection W (uniformizationAddHom J (1/(d:ℂ))) :=
    (periodNativeHigherKernelFirst_lower J d N hd hN).trans (periodNativeFirstSection_readback J d hd)
  let a : Unit → (projectiveScheme W ⟶ projectiveScheme W) :=
    fun _ => ((projectiveCommGroupScheme W).sectionTranslationIso P).hom
  have ha : a () = (affinePointTranslationIso W (uniformizationAddHom J (1/(d:ℂ)))).hom := by
    dsimp only [a]
    rw [hP]
    rfl
  have hq : a () ≫ q.left = q.left :=
    (projectiveCommGroupScheme W).sectionTranslation_comp_of_killed H q P
      (nativeCyclicHigherMarkedHom_first_killed W d N hd2 hu A B hb)
  letI := M.group
  have hk : (affinePointToSection W (uniformizationAddHom J (1/(d:ℂ)))).val ≫ M.hom =
      yOriginSection (model (positiveDiagonalPeriodHodge J d hd)) := by
    rw [M.point, (positiveDiagonalPeriodCurvePointHom_kernel J d hd _).mpr ⟨1,by simp⟩,
      affinePointToSection_zero]
  have hM : a () ≫ M.hom = M.hom := by
    rw [ha]
    exact affinePointTranslation_comp_of_killed W (model (positiveDiagonalPeriodHodge J d hd))
      M.hom M.over_base _ hk
  have dq : ∀ {Z : Scheme} (f : projectiveScheme W ⟶ Z),
      (∀ i : Unit, a i ≫ f = f) → ∃! h, q.left ≫ h = f := by
    intro Z f hf
    exact nativeCyclicHigherMarkedHom_generator_descent W d N hd2 hu A B hb f (hf ())
  have dM : ∀ {Z : Scheme} (f : projectiveScheme W ⟶ Z),
      (∀ i : Unit, a i ≫ f = f) → ∃! h, M.hom ≫ h = f := by
    intro Z f hf
    apply M.generator_invariant_descent f
    rw [← ha]
    exact hf ()
  obtain ⟨E,hE,_⟩ := uniqueInvariantDescentComparison_exists_iso (Iso.refl (projectiveScheme W))
    q.left M.hom a a (fun _ => hq) (fun _ => hM) (fun _ => by simp) dq dM
  exact ⟨E,by simpa using! hE⟩
end PositiveDiagonalNativePeriodMorphism
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.identityHigherQuotient_comparison
