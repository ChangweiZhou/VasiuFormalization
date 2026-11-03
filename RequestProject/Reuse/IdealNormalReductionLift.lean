import RequestProject.Reuse.BasisSemilinearReductionLift

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Surjective f)
  (I : Ideal A) (J : Ideal B) (l t l2 t2 : Type*)

include hf

theorem finiteCoordinateReduction_surjective : Function.Surjective (finiteCoordinateReduction A B f l t) := by
  intro v
  choose u hu using fun i => hf (v.1 i)
  choose w hw using fun j => hf (v.2 j)
  refine ⟨(u,w),?_⟩
  apply Prod.ext <;> funext i
  · exact hu i
  · exact hw i

theorem idealNormalReduction_exists_lift [Fintype l] [Fintype t]
    (hIJ : Ideal.comap f J = I)
    (g : ((l → B) × (t → B)) →ₗ[B] ((l2 → B) × (t2 → B)))
    (hg : ∀ v ∈ LinearMap.range (idealNormalInclusion B J l t),
      g v ∈ LinearMap.range (idealNormalInclusion B J l2 t2)) :
    ∃ h : ((l → A) × (t → A)) →ₗ[A] ((l2 → A) × (t2 → A)),
      (finiteCoordinateReduction A B f l2 t2).comp h = g.comp (finiteCoordinateReduction A B f l t) ∧
      ∀ v ∈ LinearMap.range (idealNormalInclusion A I l t),
        h v ∈ LinearMap.range (idealNormalInclusion A I l2 t2) := by
  obtain ⟨h,hh⟩ := exists_linear_lift_of_basis A B f _ _ _ _
    ((Pi.basisFun A l).prod (Pi.basisFun A t))
    (finiteCoordinateReduction A B f l t) (finiteCoordinateReduction A B f l2 t2)
    (finiteCoordinateReduction_surjective A B f hf l2 t2) g
  refine ⟨h,hh,?_⟩
  intro v hv
  rw [← idealNormalCoordinate_preimage A B f I J l2 t2 hIJ]
  change finiteCoordinateReduction A B f l2 t2 (h v) ∈ LinearMap.range (idealNormalInclusion B J l2 t2)
  have he := congrArg (fun m => m v) hh
  change finiteCoordinateReduction A B f l2 t2 (h v) = g (finiteCoordinateReduction A B f l t v) at he
  rw [he]
  apply hg
  change v ∈ (LinearMap.range (idealNormalInclusion B J l t)).comap (finiteCoordinateReduction A B f l t)
  rw [idealNormalCoordinate_preimage A B f I J l t hIJ]
  exact hv

end VasiuICM
