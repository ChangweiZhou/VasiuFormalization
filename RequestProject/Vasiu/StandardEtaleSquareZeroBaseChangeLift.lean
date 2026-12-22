import RequestProject.Vasiu.StandardEtalePresentationQuotientLift

/-! The produced standard-étale lift has the literal tensor reduction,
not merely an abstract comparison of presentations. The construction works
for every ideal, in particular the square-zero ideals of formal smoothness. -/
noncomputable section
open Polynomial
open scoped TensorProduct
namespace VasiuICM.EtaleDeformation
variable (R : Type*) [CommRing R] (I : Ideal R)

private def literalStandardEtalePresentation (Q : StandardEtalePair R) :
    StandardEtalePresentation R Q.Ring where
  P := Q
  x := Q.X
  hasMap := Q.hasMap_X
  lift_bijective := by
    simpa only [StandardEtalePair.lift_X_left] using!
      (Function.bijective_id : Function.Bijective (id : Q.Ring → Q.Ring))

theorem exists_standardEtale_tensor_quotient_lift (P : StandardEtalePair (R ⧸ I)) :
    ∃ Q : StandardEtalePair R,
      ∃ e : (R ⧸ I) ⊗[R] Q.Ring ≃ₐ[R ⧸ I] P.Ring,
        e (1 ⊗ₜ[R] Q.X) = P.X := by
  obtain ⟨Q,e,he⟩ := exists_standardEtale_quotient_lift R I P
  let e₀ : (R ⧸ I) ⊗[R] Q.Ring ≃ₐ[R ⧸ I]
      (Q.map (Ideal.Quotient.mk I)).Ring :=
    ((literalStandardEtalePresentation R Q).baseChange (T := R ⧸ I)).equivRing
  refine ⟨Q,e₀.trans e,?_⟩
  change e (e₀ (1 ⊗ₜ[R] Q.X)) = P.X
  have hX : e₀ (1 ⊗ₜ[R] Q.X) = (Q.map (Ideal.Quotient.mk I)).X :=
    ((literalStandardEtalePresentation R Q).baseChange (T := R ⧸ I)).equivRing_x
  rw [hX,he]

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.exists_standardEtale_tensor_quotient_lift
