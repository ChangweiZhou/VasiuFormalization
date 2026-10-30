import RequestProject.Vasiu.NativeCyclicMiddleMatrixFirstHom
import RequestProject.Vasiu.NativeCyclicHigherMarkedDescent

/-! The actual normalized first quotient retains finite étale surjectivity. -/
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

theorem cyclicMiddleMatrixFirstHom_finiteEtale_surjective :
    IsFinite (cyclicMiddleMatrixFirstHom R0 W e d N he hu A B hb C).left ∧
    Etale (cyclicMiddleMatrixFirstHom R0 W e d N he hu A B hb C).left ∧
    Surjective (cyclicMiddleMatrixFirstHom R0 W e d N he hu A B hb C).left := by
  have hq := nativeCyclicHigherMarkedHom_finiteEtale_surjective W e (d*N) he hu A B hb
  letI : IsFinite (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb).left := hq.1
  letI : Etale (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb).left := hq.2.1
  letI : Surjective (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb).left := hq.2.2
  rw [cyclicMiddleMatrixFirstHom_left]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

theorem cyclicMiddleMatrixFirstHom_epi :
    Epi (cyclicMiddleMatrixFirstHom R0 W e d N he hu A B hb C).left := by
  have hq := cyclicMiddleMatrixFirstHom_finiteEtale_surjective R0 W e d N he hu A B hb C
  letI : Etale (cyclicMiddleMatrixFirstHom R0 W e d N he hu A B hb C).left := hq.2.1
  letI : Surjective (cyclicMiddleMatrixFirstHom R0 W e d N he hu A B hb C).left := hq.2.2
  exact Flat.epi_of_flat_of_surjective _

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixFirstHom_finiteEtale_surjective
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixFirstHom_epi
