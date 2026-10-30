import RequestProject.Vasiu.NativeCyclicMiddleMatrixFirstHom
import RequestProject.Vasiu.NativeCyclicHigherMarkedDescent
import RequestProject.Vasiu.GeneratorDescentPostIso

/-! Generator-only arbitrary-target descent along the actual normalized first
quotient. The original generator is [3]([d*N]A), not a newly supplied kernel. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))

theorem cyclicMiddleMatrixFirstHom_generator_descent {Z : Scheme}
    (f : projectiveScheme W ⟶ Z)
    (hf : ((projectiveCommGroupScheme W).sectionTranslationIso
      (nativeCyclicHigherKernelFirst W (d*N) A)).hom ≫ f = f) :
    ∃! g : projectiveScheme (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C) ⟶ Z,
      (cyclicMiddleMatrixFirstHom R0 W e d N he hu A B hb C).left ≫ g = f := by
  have hq := nativeCyclicHigherMarkedHom_finiteEtale_surjective W e (d*N) he hu A B hb
  letI : Etale (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb).left := hq.2.1
  letI : Surjective (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb).left := hq.2.2
  letI := Flat.epi_of_flat_of_surjective (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb).left
  rw [cyclicMiddleMatrixFirstHom_left]
  exact generatorDescent_postIso
    (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb).left
    (classifierNativeIso R0 (cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C))
    ((projectiveCommGroupScheme W).sectionTranslationIso (nativeCyclicHigherKernelFirst W (d*N) A)).hom
    (fun f hf => nativeCyclicHigherMarkedHom_generator_descent W e (d*N) he hu A B hb f hf) f hf

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixFirstHom_generator_descent
