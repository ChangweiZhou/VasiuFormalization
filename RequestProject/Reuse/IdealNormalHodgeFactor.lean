import RequestProject.Reuse.IdealNormalStandardHodge

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (H I : Ideal A) (hHI : H ≤ I) (l t : Type*)

theorem idealNormalHodgeLeft_factor_image :
    Set.image (finiteCoordinateReduction (A ⧸ H) (A ⧸ I) (Ideal.Quotient.factor hHI) l t)
      (idealNormalHodgeLeft A H l t : Set ((l → A ⧸ H) × (t → A ⧸ H))) =
      (idealNormalHodgeLeft A I l t : Set ((l → A ⧸ I) × (t → A ⧸ I))) := by
  ext v
  constructor
  · rintro ⟨z,⟨x,rfl⟩,rfl⟩
    refine ⟨(fun j => Ideal.Quotient.factor hHI (x j)), ?_⟩
    apply Prod.ext
    · rfl
    · funext j
      exact (map_zero (Ideal.Quotient.factor hHI)).symm
  · rintro ⟨x,rfl⟩
    choose y hy using fun j => Ideal.Quotient.factor_surjective hHI (x j)
    refine ⟨(y,0),⟨y,rfl⟩,?_⟩
    apply Prod.ext
    · exact funext hy
    · funext j
      exact map_zero (Ideal.Quotient.factor hHI)

end VasiuICM
