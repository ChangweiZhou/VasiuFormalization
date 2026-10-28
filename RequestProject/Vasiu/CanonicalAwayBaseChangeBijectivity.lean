import RequestProject.Vasiu.CoefficientBaseChangeAwayNaturality

/-! Convert the exact left-tensor map produced by finite coefficient descent
into bijectivity of the SAME canonical Away map of the right-oriented
base-changed chart morphism. No abstract isomorphism is substituted. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {R S B C : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
variable [Algebra R S] [Algebra R B] [Algebra R C]

theorem tensorMap_left_bijective_iff_right (ψ : B →ₐ[R] C) :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id R S) ψ) ↔
      Function.Bijective (Algebra.TensorProduct.map ψ (AlgHom.id R S)) := by
  let L := Algebra.TensorProduct.map (AlgHom.id R S) ψ
  let T := Algebra.TensorProduct.map ψ (AlgHom.id R S)
  let EB := Algebra.TensorProduct.comm R S B
  let EC := Algebra.TensorProduct.comm R S C
  have he : (EC : _ → _) ∘ L = T ∘ (EB : _ → _) := by
    funext z
    exact Algebra.TensorProduct.comm_comp_map_apply (AlgHom.id R S) ψ z
  calc
    Function.Bijective L ↔ Function.Bijective ((EC : _ → _) ∘ L) :=
      (Function.Bijective.of_comp_iff' EC.bijective L).symm
    _ ↔ Function.Bijective (T ∘ (EB : _ → _)) := by rw [he]
    _ ↔ Function.Bijective T := Function.Bijective.of_comp_iff T EB.bijective

/-- The right-tensor localization comparison uses the actual canonical map. -/
theorem canonicalAwayMap_rightBaseChange_bijective_iff (ψ : B →ₐ[R] C) (b : B) :
    Function.Bijective
        (Algebra.TensorProduct.map (Localization.awayMapₐ ψ b) (AlgHom.id R S)) ↔
      Function.Bijective
        (Localization.awayMap (Algebra.TensorProduct.map ψ (AlgHom.id R S)).toRingHom
          (b ⊗ₜ[R] (1 : S))) := by
  obtain ⟨EB,EC,hE⟩ := exists_coefficientBaseChangeAway_naturality (S := S) ψ b
  let L := Algebra.TensorProduct.map (Localization.awayMapₐ ψ b) (AlgHom.id R S)
  let T := Localization.awayMap (Algebra.TensorProduct.map ψ (AlgHom.id R S)).toRingHom
    (b ⊗ₜ[R] (1 : S))
  have he : (EC : _ → _) ∘ L = T ∘ (EB : _ → _) := funext hE
  calc
    Function.Bijective L ↔ Function.Bijective ((EC : _ → _) ∘ L) :=
      (Function.Bijective.of_comp_iff' EC.bijective L).symm
    _ ↔ Function.Bijective (T ∘ (EB : _ → _)) := by rw [he]
    _ ↔ Function.Bijective T := Function.Bijective.of_comp_iff T EB.bijective

/-- Direct interface to the checked eventual-bijectivity theorem, whose
input/output tensor maps put coefficients on the LEFT. -/
theorem canonicalAwayMap_baseChange_bijective_iff (ψ : B →ₐ[R] C) (b : B) :
    Function.Bijective
        (Algebra.TensorProduct.map (AlgHom.id R S) (Localization.awayMapₐ ψ b)) ↔
      Function.Bijective
        (Localization.awayMap (Algebra.TensorProduct.map ψ (AlgHom.id R S)).toRingHom
          (b ⊗ₜ[R] (1 : S))) :=
  (tensorMap_left_bijective_iff_right (S := S) (Localization.awayMapₐ ψ b)).trans
    (canonicalAwayMap_rightBaseChange_bijective_iff (S := S) ψ b)

end VasiuICM
#print axioms VasiuICM.canonicalAwayMap_baseChange_bijective_iff
