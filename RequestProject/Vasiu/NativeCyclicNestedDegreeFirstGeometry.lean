import RequestProject.Vasiu.NativeCyclicNestedDegreeFirstHom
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

theorem cyclicNestedDegreeFirstHom_finiteEtale_surjective :
    IsFinite (cyclicNestedDegreeFirstHom R0 W e d N he hu A B hb).left ∧
    Etale (cyclicNestedDegreeFirstHom R0 W e d N he hu A B hb).left ∧
    Surjective (cyclicNestedDegreeFirstHom R0 W e d N he hu A B hb).left := by
  have hq := nativeCyclicHigherMarkedHom_finiteEtale_surjective W e (d*N) he hu A B hb
  letI : IsFinite (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb).left := hq.1
  letI : Etale (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb).left := hq.2.1
  letI : Surjective (nativeCyclicHigherMarkedHom W e (d*N) he hu A B hb).left := hq.2.2
  rw [cyclicNestedDegreeFirstHom_left]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

theorem cyclicNestedDegreeFirstHom_epi :
    Epi (cyclicNestedDegreeFirstHom R0 W e d N he hu A B hb).left := by
  have hq := cyclicNestedDegreeFirstHom_finiteEtale_surjective R0 W e d N he hu A B hb
  letI : Etale (cyclicNestedDegreeFirstHom R0 W e d N he hu A B hb).left := hq.2.1
  letI : Surjective (cyclicNestedDegreeFirstHom R0 W e d N he hu A B hb).left := hq.2.2
  exact Flat.epi_of_flat_of_surjective _

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeFirstHom_finiteEtale_surjective
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeFirstHom_epi
