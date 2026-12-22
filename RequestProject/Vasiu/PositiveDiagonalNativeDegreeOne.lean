import RequestProject.Vasiu.PositiveDiagonalNativeInvariantDescent
import RequestProject.Vasiu.NativeCubicTraceZeroTranslation

/-! The degree-one boundary is genuinely an isomorphism of the original
models; it does not invoke the native cyclic quotient's d≥2 interface. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic
local instance nativeDegreeOneElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)
namespace PositiveDiagonalNativePeriodMorphism
variable {J : HodgeDomain} {hd : 0 < (1:ℕ)}
variable (M : PositiveDiagonalNativePeriodMorphism J 1 hd)

theorem degreeOne_isIso : IsIso M.hom := by
  have hp : uniformizationAddHom J (1/(1:ℂ)) = 0 := by
    rw [uniformizationAddHom_eq_zero_iff]
    exact (StandardModularEllipticLattice.periodLattice_mem_iff J _).mpr ⟨1,0,by simp⟩
  have hi : (affinePointTranslationIso (model J) (uniformizationAddHom J (1/(1:ℂ)))).hom ≫
      𝟙 (projectiveScheme (model J)) = 𝟙 _ := by
    rw [hp,affinePointTranslationIso_zero_hom,Category.id_comp]
  obtain ⟨r,hr,_⟩ := M.generator_invariant_descent (𝟙 _) (by simpa only [Nat.cast_one] using! hi)
  letI := M.flat
  letI := M.surjective
  letI : Epi M.hom := Flat.epi_of_flat_of_surjective M.hom
  have hr' : r ≫ M.hom = 𝟙 _ := by
    apply (cancel_epi M.hom).mp
    rw [← Category.assoc,hr,Category.id_comp,Category.comp_id]
  exact ⟨⟨r,hr,hr'⟩⟩
end PositiveDiagonalNativePeriodMorphism
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.degreeOne_isIso
