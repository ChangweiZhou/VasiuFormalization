import RequestProject.Reuse.IdealNormalCoordinates
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (l t : Type*)

def idealNormalQuotientProjection : ((l → A) × (t → A)) →ₗ[A] (t → A ⧸ I) where
  toFun v := fun j => Ideal.Quotient.mk I (v.2 j)
  map_add' v w := by funext j; exact map_add _ _ _
  map_smul' a v := by funext j; exact map_mul _ _ _

theorem idealNormalQuotientProjection_surjective :
    Function.Surjective (idealNormalQuotientProjection A I l t) := by
  intro v
  choose w hw using fun j => Ideal.Quotient.mk_surjective (v j)
  exact ⟨(0,w),funext hw⟩

theorem idealNormalQuotientProjection_kernel :
    LinearMap.ker (idealNormalQuotientProjection A I l t) = LinearMap.range (idealNormalInclusion A I l t) := by
  ext v
  constructor
  · intro hv
    have hi : ∀ j, v.2 j ∈ I := fun j => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hv j)
    exact ⟨(v.1,fun j => ⟨v.2 j,hi j⟩),rfl⟩
  · rintro ⟨z,rfl⟩
    funext j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (z.2 j).property

def idealNormalQuotientEquiv :
    (((l → A) × (t → A)) ⧸ LinearMap.range (idealNormalInclusion A I l t)) ≃ₗ[A] (t → A ⧸ I) :=
  (Submodule.quotEquivOfEq _ _ (idealNormalQuotientProjection_kernel A I l t).symm).trans
    ((idealNormalQuotientProjection A I l t).quotKerEquivOfSurjective (idealNormalQuotientProjection_surjective A I l t))

theorem idealNormalQuotientEquiv_mk (v : (l → A) × (t → A)) :
    idealNormalQuotientEquiv A I l t (Submodule.Quotient.mk v) = fun j => Ideal.Quotient.mk I (v.2 j) := rfl

end VasiuICM
