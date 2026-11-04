import RequestProject.Reuse.IdealNormalSubmoduleReductionSquare
import RequestProject.Reuse.FiniteCoordinateAutomorphismReduction

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B)
  (I : Ideal A) (J : Ideal B) (σ : A →+* A) (τ : B →+* B)
  (D : I →ₛₗ[σ] A) (G : J →ₛₗ[τ] B) (l t : Type*) [Fintype l] [Fintype t]

/-- Canonical basis reduction supplies the normal matrix square, rather than assuming it. -/
theorem idealNormalCanonicalReduction_divided
    (hIJ : Ideal.comap r J = I) (iMap : I → J)
    (hi : ∀ a : I, (iMap a : B) = r (a : A))
    (hσ : ∀ a, r (σ a) = τ (r a)) (hD : ∀ a : I, r (D a) = G (iMap a))
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
    (q : LinearMap.range (idealNormalInclusion A I l t)) :
    finiteCoordinateReduction A B r l t (idealNormalSubmoduleDivided A I σ D l t U q) =
      idealNormalSubmoduleDivided B J τ G l t
        (finiteCoordinateAutomorphismReduction A B r l t U)
        (idealNormalSubmoduleReduction A B r I J l t hIJ q) :=
  idealNormalSubmoduleDivided_reduction_all A B r I J σ τ D G l t hIJ iMap hi hσ hD
    U (finiteCoordinateAutomorphismReduction A B r l t U)
    (finiteCoordinateAutomorphismReduction_readback A B r l t U) q

theorem idealNormalCanonicalReduction_frobenius
    (θ : A) (η : B) (hσ : ∀ a, r (σ a) = τ (r a)) (hθ : r θ = η)
    (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A))) (v : (l → A) × (t → A)) :
    finiteCoordinateReduction A B r l t (idealNormalFrobenius A σ θ l t U v) =
      idealNormalFrobenius B τ η l t (finiteCoordinateAutomorphismReduction A B r l t U)
        (finiteCoordinateReduction A B r l t v) :=
  idealNormalFrobenius_reduction A B r σ τ l t θ η hσ hθ U
    (finiteCoordinateAutomorphismReduction A B r l t U)
    (finiteCoordinateAutomorphismReduction_readback A B r l t U) v
end VasiuICM
