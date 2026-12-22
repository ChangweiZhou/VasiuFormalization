import RequestProject.Vasiu.OriginalIntersectionTensorFamily
import RequestProject.Vasiu.OriginalIntersectionTensorAmbientBijective
import RequestProject.Vasiu.OriginalIntersectionFlattenedPushout
import RequestProject.Vasiu.FiniteFamilyMapEventuallyBijective

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! ONE finite coefficient enlargement makes ALL actual intersection squares
of the SAME original restriction functor pushouts. The original comparisons,
identity and composition equations are retained through F.extend. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {R0 : Subalgebra ℤ R} {M : A.FiniteAffineFamilyPolynomialModelData U R0}
  {D : Subalgebra R0 R} (F : A.FiniteAffineRestrictionFunctorData M D)

theorem intersection_family_eventually_bijective
    (T : Subalgebra D R) (hT : T.FG) :
    ∃ E : Subalgebra D R, T ≤ E ∧ E.FG ∧
      ∀ a : A.AffineFamilyIntersectionIndex U,
        Function.Bijective (Algebra.TensorProduct.map (AlgHom.id E E) (F.intersectionMap a)) := by
  apply finite_family_maps_eventually_bijective
    F.intersectionDomain (fun a => M.stageRing D a.1.2.2.2) F.intersectionMap T hT
  intro a
  exact F.intersectionTensorMap_ambient_bijective
    a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2
    a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2

theorem intersection_squares_common_stage
    (T : Subalgebra D R) (hT : T.FG) :
    ∃ E : Subalgebra D R, T ≤ E ∧ E.FG ∧
      ∀ a : A.AffineFamilyIntersectionIndex U,
        IsPushout
          (CommRingCat.ofHom ((F.extend (le_flattenCoefficientStage D E)).stageRestriction
            ⟨(a.1.1,a.1.2.1),a.2.1⟩).toRingHom)
          (CommRingCat.ofHom ((F.extend (le_flattenCoefficientStage D E)).stageRestriction
            ⟨(a.1.1,a.1.2.2.1),a.2.2.1⟩).toRingHom)
          (CommRingCat.ofHom ((F.extend (le_flattenCoefficientStage D E)).stageRestriction
            ⟨(a.1.2.1,a.1.2.2.2),a.2.2.2.1⟩).toRingHom)
          (CommRingCat.ofHom ((F.extend (le_flattenCoefficientStage D E)).stageRestriction
            ⟨(a.1.2.2.1,a.1.2.2.2),a.2.2.2.2.1⟩).toRingHom) := by
  obtain ⟨E,hTE,hE,hbij⟩ := F.intersection_family_eventually_bijective T hT
  refine ⟨E,hTE,hE,?_⟩
  intro a
  exact F.intersection_flattened_isPushout E
    a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2
    a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (hbij a)

end VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.intersection_family_eventually_bijective
#print axioms VasiuICM.AbelianSchemeCore.FiniteAffineRestrictionFunctorData.intersection_squares_common_stage
