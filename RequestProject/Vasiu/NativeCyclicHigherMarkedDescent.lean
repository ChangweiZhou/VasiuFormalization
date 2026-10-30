import RequestProject.Vasiu.NativeCyclicHigherMarkedKernel
import RequestProject.Vasiu.NativeCyclicGeneratorInvariantDescent

/-! Geometry and generator-only descent for the literal higher-marked map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*N) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) A B)

theorem nativeCyclicHigherMarkedHom_finiteEtale_surjective :
    IsFinite (nativeCyclicHigherMarkedHom W d N hd hu A B hb).left ∧
    Etale (nativeCyclicHigherMarkedHom W d N hd hu A B hb).left ∧
    Surjective (nativeCyclicHigherMarkedHom W d N hd hu A B hb).left :=
  nativeCyclicGluedQuotientProjection_finiteEtale_surjective W d
    (nativeCyclicUpperDegreeUnit d 3 (nativeCyclicUpperThreeDegreeUnit d N hu))
    (nativeCyclicHigherKernelFirst W N A) (nativeCyclicHigherKernelSecond W N B) hd
    (nativeCyclicHigherKernel_basis W d N hd hu A B hb)

theorem nativeCyclicHigherMarkedHom_generator_descent {Z : Scheme}
    (f : projectiveScheme W ⟶ Z)
    (hf : ((projectiveCommGroupScheme W).sectionTranslationIso
      (nativeCyclicHigherKernelFirst W N A)).hom ≫ f = f) :
    ∃! h : (nativeCyclicHigherMarkedFamily W d N hd hu A B hb).family.carrier ⟶ Z,
      (nativeCyclicHigherMarkedHom W d N hd hu A B hb).left ≫ h = f :=
  nativeCyclic_generator_invariant_descent W d
    (nativeCyclicUpperDegreeUnit d 3 (nativeCyclicUpperThreeDegreeUnit d N hu))
    (nativeCyclicHigherKernelFirst W N A) (nativeCyclicHigherKernelSecond W N B) hd
    (nativeCyclicHigherKernel_basis W d N hd hu A B hb) f hf

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherMarkedHom_finiteEtale_surjective
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherMarkedHom_generator_descent
