import RequestProject.Reuse.IdealNormalIdealEnlargement
import RequestProject.Reuse.IdealNormalReductionLift

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (H : Ideal A) (l t : Type*)

def idealNormalHodgeLeft : Submodule (A ⧸ H) ((l → A ⧸ H) × (t → A ⧸ H)) :=
  LinearMap.range (LinearMap.inl (A ⧸ H) (l → A ⧸ H) (t → A ⧸ H))

theorem idealNormalHodgeLeft_complement :
    IsCompl (idealNormalHodgeLeft A H l t)
      (LinearMap.range (LinearMap.inr (A ⧸ H) (l → A ⧸ H) (t → A ⧸ H))) :=
  LinearMap.isCompl_range_inl_inr

theorem idealNormalHodgeLeft_preimage :
    (idealNormalHodgeLeft A H l t).comap (finiteCoordinateReduction A (A ⧸ H) (Ideal.Quotient.mk H) l t) =
      LinearMap.range (idealNormalInclusion A H l t) := by
  unfold idealNormalHodgeLeft
  rw [LinearMap.range_inl]
  ext v
  change (fun j => Ideal.Quotient.mk H (v.2 j)) = 0 ↔ v ∈ LinearMap.range (idealNormalInclusion A H l t)
  rw [idealNormalInclusion_mem_iff]
  constructor
  · intro h j
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h j)
  · intro h
    funext j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h j)

theorem idealNormalHodgeLeft_image :
    (LinearMap.range (idealNormalInclusion A H l t)).map
      (finiteCoordinateReduction A (A ⧸ H) (Ideal.Quotient.mk H) l t) = idealNormalHodgeLeft A H l t := by
  rw [← idealNormalHodgeLeft_preimage A H l t]
  exact Submodule.map_comap_eq_of_surjective
    (finiteCoordinateReduction_surjective A (A ⧸ H) (Ideal.Quotient.mk H) Ideal.Quotient.mk_surjective l t) _

theorem idealNormalHodgeReduction_kernel [Fintype l] [Fintype t] :
    LinearMap.ker (finiteCoordinateReduction A (A ⧸ H) (Ideal.Quotient.mk H) l t) =
      H • (⊤ : Submodule A ((l → A) × (t → A))) := by
  have hh := finiteCoordinateReduction_kernel A (A ⧸ H) (Ideal.Quotient.mk H) l t
  rw [Ideal.mk_ker] at hh
  exact hh

end VasiuICM
