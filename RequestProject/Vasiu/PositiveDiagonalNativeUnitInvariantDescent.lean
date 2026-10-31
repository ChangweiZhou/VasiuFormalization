import RequestProject.Vasiu.PositiveDiagonalNativeInvariantDescent
import RequestProject.Vasiu.NativeUnitPowerGeneratorInvariant

/-! Unit-reindexed generator descent for the SAME original positive-period
map. The modulus may be ANY positive multiple d*r (in particular d*3N).
No kernel equality or quotient comparison is a supplied premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra MonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass WeierstrassCubic
local instance nativeUnitDescentElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

 theorem positiveDiagonalPeriodGenerator_multiple_torsion
    (J : HodgeDomain) (d r : ℕ) (hd : 0 < d) :
    (d*r) • uniformizationAddHom J (1/(d:ℂ)) = 0 := by
  rw [← map_nsmul,uniformizationAddHom_eq_zero_iff]
  apply (periodLattice_mem_iff J _).mpr
  refine ⟨r,0,?_⟩
  simp only [nsmul_eq_mul,Nat.cast_mul,Int.cast_natCast,Int.cast_zero,zero_mul,add_zero]
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)]
  <;> ring

 theorem positiveDiagonalPeriodGenerator_over_pow
    (J : HodgeDomain) (d r : ℕ) (hd : 0 < d) :
    (nativeAffineSectionOverHom (model J) (uniformizationAddHom J (1/(d:ℂ))))^(d*r) = 1 := by
  have h := (projectiveCommGroupScheme (model J)).toAnthropicRelativeGroupLaw_nsmul
    (𝟙 (Spec (CommRingCat.of ℂ))) (d*r)
    (affinePointToSection (model J) (uniformizationAddHom J (1/(d:ℂ))))
  rw [affinePointToSection_nsmul,positiveDiagonalPeriodGenerator_multiple_torsion J d r hd] at h
  have hz : nativeAffineSectionOverHom (model J) 0 = 1 := by
    apply Over.OverMorphism.ext
    exact affinePointToSection_zero (model J)
  exact h.symm.trans hz

 theorem positiveDiagonalPeriodUnitGenerator_over_pow
    (J : HodgeDomain) (d n : ℕ) :
    nativeAffineSectionOverHom (model J) (uniformizationAddHom J ((n:ℂ)/(d:ℂ))) =
      (nativeAffineSectionOverHom (model J) (uniformizationAddHom J (1/(d:ℂ))))^n := by
  have hp : uniformizationAddHom J ((n:ℂ)/(d:ℂ)) = n • uniformizationAddHom J (1/(d:ℂ)) := by
    rw [← map_nsmul]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  rw [hp]
  have h := (projectiveCommGroupScheme (model J)).toAnthropicRelativeGroupLaw_nsmul
    (𝟙 (Spec (CommRingCat.of ℂ))) n
    (affinePointToSection (model J) (uniformizationAddHom J (1/(d:ℂ))))
  rw [affinePointToSection_nsmul] at h
  exact h

namespace PositiveDiagonalNativePeriodMorphism
variable {J : HodgeDomain} {d : ℕ} {hd : 0 < d}
variable (M : PositiveDiagonalNativePeriodMorphism J d hd)

theorem unit_generator_invariant_descent (r : ℕ) [NeZero (d*r)] (u : (ZMod (d*r))ˣ)
    {Z : Scheme} (f : projectiveScheme (model J) ⟶ Z)
    (hf : (affinePointTranslationIso (model J)
      (uniformizationAddHom J ((u.val.val:ℂ)/(d:ℂ)))).hom ≫ f = f) :
    ∃! h : projectiveScheme (model (positiveDiagonalPeriodHodge J d hd)) ⟶ Z,
      M.hom ≫ h = f := by
  apply M.generator_invariant_descent f
  change (GrpObj.mulRight (nativeAffineSectionOverHom (model J)
    (uniformizationAddHom J (1/(d:ℂ))))).hom.left ≫ f = f
  apply ((projectiveCommGroupScheme (model J)).native_translation_unit_power_invariant_iff
    f (d*r) (nativeAffineSectionOverHom (model J) (uniformizationAddHom J (1/(d:ℂ))))
    (positiveDiagonalPeriodGenerator_over_pow J d r hd) u).mp
  change (GrpObj.mulRight (nativeAffineSectionOverHom (model J)
    (uniformizationAddHom J ((u.val.val:ℂ)/(d:ℂ))))).hom.left ≫ f = f at hf
  rwa [positiveDiagonalPeriodUnitGenerator_over_pow] at hf
end PositiveDiagonalNativePeriodMorphism
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.unit_generator_invariant_descent
