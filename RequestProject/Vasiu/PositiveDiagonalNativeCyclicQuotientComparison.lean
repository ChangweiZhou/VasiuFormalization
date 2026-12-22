import RequestProject.Vasiu.PositiveDiagonalNativeInvariantDescent
import RequestProject.Vasiu.PeriodArbitraryNativeDrinfeldBasis
import RequestProject.Vasiu.NativeCyclicGeneratorComparisonFactor
import RequestProject.Vasiu.UniqueInvariantDescentComparison

/-! The literal native cyclic quotient of the original period cubic is the
original dτ cubic, with its projection equal to the constructed trace map.
The native first/second sections are the actual ordered period basis. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic
local instance nativeCyclicPeriodComparisonElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)

def periodNativeFirstSection (J : HodgeDomain) (d : ℕ) (hd : 0 < d) :=
  geometricBasisSection (model J) (periodLevelTorsionEquiv J d hd) (1,0)
def periodNativeSecondSection (J : HodgeDomain) (d : ℕ) (hd : 0 < d) :=
  geometricBasisSection (model J) (periodLevelTorsionEquiv J d hd) (0,1)

theorem periodNativeFirstSection_readback (J : HodgeDomain) (d : ℕ) (hd : 0 < d) :
    periodNativeFirstSection J d hd =
      affinePointToSection (model J) (uniformizationAddHom J (1/(d:ℂ))) := by
  apply congrArg (affinePointToSection (model J))
  change (periodLevelTorsionMap J d hd (1,0)).val = _
  simpa only [periodLevelPoint,Int.cast_one,Int.cast_zero,zero_mul,add_zero] using!
    periodLevelTorsionMap_intCast J d hd (1:ℤ) (0:ℤ)

theorem periodNativeSecondSection_readback (J : HodgeDomain) (d : ℕ) (hd : 0 < d) :
    periodNativeSecondSection J d hd =
      affinePointToSection (model J) (uniformizationAddHom J
        (StandardModularHodgePeriod.period J/(d:ℂ))) := by
  apply congrArg (affinePointToSection (model J))
  change (periodLevelTorsionMap J d hd (0,1)).val = _
  simpa only [periodLevelPoint,Int.cast_one,Int.cast_zero,one_mul,zero_add] using!
    periodLevelTorsionMap_intCast J d hd (0:ℤ) (1:ℤ)

theorem periodNativeFirstSecond_isDrinfeldBasis (J : HodgeDomain) (d : ℕ) (hd : 0 < d) :
    (projectiveCommGroupScheme (model J)).IsDrinfeldBasisOver d (𝟙 _)
      (periodNativeFirstSection J d hd) (periodNativeSecondSection J d hd) :=
  native_geometricTorsionBasis_isDrinfeldBasis (model J) d hd (periodLevelTorsionEquiv J d hd)

namespace PositiveDiagonalNativePeriodMorphism
variable {J : HodgeDomain} {d : ℕ} {hd : 0 < d}
variable (M : PositiveDiagonalNativePeriodMorphism J d hd)

/-- No kernel splitting, geometric comparison, or Drinfeld premise remains. -/
theorem nativeCyclicQuotient_comparison [NeZero d] (hd2 : 2 ≤ d)
    (hu : IsUnit (d:ℂ)) :
    ∃ E : nativeCyclicGluedQuotient (model J) d hu
        (periodNativeFirstSection J d hd) (periodNativeSecondSection J d hd) hd2
        (periodNativeFirstSecond_isDrinfeldBasis J d hd) ≅
      projectiveScheme (model (positiveDiagonalPeriodHodge J d hd)),
      nativeCyclicGluedQuotientProjection (model J) d hu
        (periodNativeFirstSection J d hd) (periodNativeSecondSection J d hd) hd2
        (periodNativeFirstSecond_isDrinfeldBasis J d hd) ≫ E.hom = M.hom ∧
      M.hom ≫ E.inv = nativeCyclicGluedQuotientProjection (model J) d hu
        (periodNativeFirstSection J d hd) (periodNativeSecondSection J d hd) hd2
        (periodNativeFirstSecond_isDrinfeldBasis J d hd) := by
  let W := model J
  let P := periodNativeFirstSection J d hd
  let Q := periodNativeSecondSection J d hd
  let hb := periodNativeFirstSecond_isDrinfeldBasis J d hd
  let q := nativeCyclicGluedQuotientProjection W d hu P Q hd2 hb
  let a : Unit → (projectiveScheme W ⟶ projectiveScheme W) :=
    fun _ => ((projectiveCommGroupScheme W).sectionTranslationIso P).hom
  have ha : a () = (affinePointTranslationIso W (uniformizationAddHom J (1/(d:ℂ)))).hom := by
    dsimp only [a,P]
    rw [periodNativeFirstSection_readback]
    rfl
  have hq : a () ≫ q = q :=
    nativeCyclic_generator_power_projection_invariant W d hu P P Q hd2 hb 1 (pow_one _).symm
  have hk : (affinePointToSection W (uniformizationAddHom J (1/(d:ℂ)))).val ≫ M.hom =
      yOriginSection (model (positiveDiagonalPeriodHodge J d hd)) := by
    rw [M.point, (positiveDiagonalPeriodCurvePointHom_kernel J d hd _).mpr ⟨1,by simp⟩,
      affinePointToSection_zero]
  letI := M.group
  have hM : a () ≫ M.hom = M.hom := by
    rw [ha]
    exact affinePointTranslation_comp_of_killed W (model (positiveDiagonalPeriodHodge J d hd))
      M.hom M.over_base _ hk
  have dq : ∀ {Z : Scheme} (f : projectiveScheme W ⟶ Z),
      (∀ i : Unit, a i ≫ f = f) → ∃! h, q ≫ h = f := by
    intro Z f hf
    exact nativeCyclic_generator_invariant_descent W d hu P Q hd2 hb f (hf ())
  have dM : ∀ {Z : Scheme} (f : projectiveScheme W ⟶ Z),
      (∀ i : Unit, a i ≫ f = f) → ∃! h, M.hom ≫ h = f := by
    intro Z f hf
    apply M.generator_invariant_descent f
    rw [← ha]
    exact hf ()
  obtain ⟨E,hE,hEi⟩ := uniqueInvariantDescentComparison_exists_iso (Iso.refl (projectiveScheme W))
    q M.hom a a (fun _ => hq) (fun _ => hM) (fun _ => by simp) dq dM
  exact ⟨E,by simpa using! hE,by simpa using! hEi⟩
end PositiveDiagonalNativePeriodMorphism
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativeFirstSecond_isDrinfeldBasis
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.nativeCyclicQuotient_comparison
