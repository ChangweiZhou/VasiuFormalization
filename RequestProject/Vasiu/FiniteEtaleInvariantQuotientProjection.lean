import RequestProject.Concrete.AffineFiniteGroupQuotient
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Geometric properties of the literal invariant inclusion. Integrality and
lying over give surjectivity; étaleness follows from the two actual structure
maps. No freeness package is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.FiniteGroupQuotient
variable (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
  (H : Type) [Group H] [Finite H] [MulSemiringAction H A] [SMulCommClass H R A]

 theorem invariantQuotientProjection_surjective : Surjective (quotientProj R A H) := by
  constructor
  change Function.Surjective (PrimeSpectrum.comap (algebraMap (invariantSubalgebra R A H) A))
  have hi : (algebraMap (invariantSubalgebra R A H) A).IsIntegral :=
    Algebra.isIntegral_def.mp (isIntegral_over_invariantSubalgebra R A H)
  exact hi.comap_surjective (algebraMap_invariantSubalgebra_injective R A H)

theorem invariantQuotientProjection_finiteEtale_surjective
    [Module.Finite R A] [Algebra.Etale R A]
    [Algebra.Etale R (invariantSubalgebra R A H)] :
    IsFinite (quotientProj R A H) ∧ Etale (quotientProj R A H) ∧
      Surjective (quotientProj R A H) := by
  letI : Etale (affineStructMap R A) := by
    change Etale (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  letI : Etale (quotientStructMap R A H) := by
    change Etale (Spec.map (CommRingCat.ofHom (algebraMap R (invariantSubalgebra R A H))))
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  letI : Etale (quotientProj R A H ≫ quotientStructMap R A H) := by
    rw [quotientProj_structMap]
    infer_instance
  exact ⟨inferInstance, Etale.of_comp (quotientProj R A H) (quotientStructMap R A H),
    invariantQuotientProjection_surjective R A H⟩

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.invariantQuotientProjection_surjective
#print axioms VasiuICM.FiniteGroupQuotient.invariantQuotientProjection_finiteEtale_surjective
