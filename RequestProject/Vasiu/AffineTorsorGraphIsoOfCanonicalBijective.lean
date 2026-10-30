import RequestProject.Vasiu.AffineTorsorGraphAlgebra

/-! The reverse direction of the checked Spec/tensor graph comparison:
actual canonical bijectivity produces the actual graph coproduct isomorphism.
No geometric-point substitute or supplied graph-cover condition is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
namespace VasiuICM.FiniteGroupQuotient
variable (R A Γ : Type) [CommRing R] [CommRing A] [Algebra R A]
  [Group Γ] [Finite Γ] [MulSemiringAction Γ A] [SMulCommClass Γ R A]
variable (l : Γ → (Spec (CommRingCat.of A) ⟶
    pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))))
  (hlfst : ∀ γ, l γ ≫ pullback.fst _ _ = 𝟙 _)
  (hlsnd : ∀ γ, l γ ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom (MulSemiringAction.toAlgHom R A γ).toRingHom))

include hlfst hlsnd in
theorem torsorMap_graphs_isIso_of_bijective
    (hb : Function.Bijective (torsorMap R A Γ)) : IsIso (Sigma.desc l) := by
  let e : (A ⊗[R] A) ≃+* (Γ → A) :=
    RingEquiv.ofBijective (torsorMap R A Γ).toRingHom hb
  letI : IsIso (Spec.map (CommRingCat.ofHom (torsorMap R A Γ).toRingHom)) :=
    (specRingEquivIso e).isIso_hom
  rw [← torsorMap_spec_graphs R A Γ l hlfst hlsnd]
  infer_instance

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.torsorMap_graphs_isIso_of_bijective
