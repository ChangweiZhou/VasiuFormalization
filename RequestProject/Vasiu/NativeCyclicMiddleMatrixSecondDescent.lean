import RequestProject.Vasiu.NativeCyclicMiddleMatrixQuotientData
import RequestProject.Vasiu.NativeCyclicHigherMarkedDescent

/-! The actual second quotient after a middle GL re-marking retains its
produced finite étale surjectivity and generator-only descent property. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
local notation "V" => cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C
local notation "P" => cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C
local notation "q" => cyclicMiddleMatrixSecondHom R0 W e d N he hd hu A B hb C

theorem cyclicMiddleMatrixSecondHom_finiteEtale_surjective :
    IsFinite (q).left ∧ Etale (q).left ∧ Surjective (q).left :=
  nativeCyclicHigherMarkedHom_finiteEtale_surjective V d N hd (cyclicNestedDegreeNative_level_unit e d N hu) P
    (cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNative_basis R0 W e d N he hu A B hb C)

theorem cyclicMiddleMatrixSecondHom_epi : Epi (q).left := by
  have hq := cyclicMiddleMatrixSecondHom_finiteEtale_surjective R0 W e d N he hd hu A B hb C
  letI : Etale (q).left := hq.2.1
  letI : Surjective (q).left := hq.2.2
  exact Flat.epi_of_flat_of_surjective _

theorem cyclicMiddleMatrixSecondHom_generator_descent {Z : Scheme}
    (f : projectiveScheme V ⟶ Z)
    (hf : ((projectiveCommGroupScheme V).sectionTranslationIso (nativeCyclicHigherKernelFirst V N P)).hom ≫ f = f) :
    ∃! g : (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.carrier ⟶ Z,
      (q).left ≫ g = f :=
  nativeCyclicHigherMarkedHom_generator_descent V d N hd (cyclicNestedDegreeNative_level_unit e d N hu) P
    (cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C)
    (cyclicMiddleMatrixNative_basis R0 W e d N he hu A B hb C) f hf

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSecondHom_generator_descent
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSecondHom_epi
