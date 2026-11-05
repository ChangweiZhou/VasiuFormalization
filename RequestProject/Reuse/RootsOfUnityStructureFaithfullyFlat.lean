import RequestProject.Reuse.RootsOfUnityCoordinateBasisAnyBase
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! Positive root-power coordinates make the original structure morphism faithfully flat over every base. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable (R : Type u) [CommRing R] (n : ℕ) [NeZero n]

/-- The literal coordinate algebra is faithfully flat over its original base, including the zero ring. -/
theorem rootsUnityAlgebra_faithfullyFlat :
    Module.FaithfullyFlat R (rootsUnityAlgebra R n) := by
  letI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  exact Module.FaithfullyFlat.of_linearEquiv R (Fin n →₀ R)
    (rootsUnityCoordinateBasisAnyBase R n).repr

/-- Surjectivity belongs to the original structure map, not only to relative power morphisms. -/
theorem rootsUnityStructure_flat_surjective :
    Flat (rootsUnityStructure R n) ∧ Surjective (rootsUnityStructure R n) := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap R (rootsUnityAlgebra R n)))) ∧
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap R (rootsUnityAlgebra R n))))
  apply (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (algebraMap R (rootsUnityAlgebra R n)))).mpr
  exact (RingHom.faithfullyFlat_algebraMap_iff).mpr (rootsUnityAlgebra_faithfullyFlat R n)

/-- The same finite free structure map is a finite flat surjective morphism locally of finite presentation. -/
theorem rootsUnityStructure_finite_flat_surjective_lfp :
    IsFinite (rootsUnityStructure R n) ∧ Flat (rootsUnityStructure R n) ∧
      Surjective (rootsUnityStructure R n) ∧ LocallyOfFinitePresentation (rootsUnityStructure R n) := by
  have h := rootsUnityStructure_finite_flat_lfp R n (NeZero.ne n)
  have hs := rootsUnityStructure_flat_surjective R n
  exact ⟨h.2.2.1, hs.1, hs.2, h.2.2.2.2⟩
end VasiuICM
