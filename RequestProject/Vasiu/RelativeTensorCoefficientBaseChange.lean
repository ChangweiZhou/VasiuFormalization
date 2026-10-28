import RequestProject.Vasiu.TensorCoefficientPushoutPasting

/-! Actual coefficient base change of a relative tensor product, with the
induced middle-ring actions installed from their literal tensor ring maps.
The equivalent right-coefficient orientation avoids swapping scalar actions. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits TensorProduct
namespace VasiuICM
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable (R S A B C : Type u)
  [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra R C]
  [Algebra A B] [Algebra A C] [IsScalarTower R A B] [IsScalarTower R A C]

/-- The actual scalar-extension/relative-tensor comparison. Both leg readbacks
hold for arbitrary pure coefficient tensors, hence retain the full original
structure maps. No desired pushout or comparison is assumed. -/
theorem exists_relativeTensorCoefficientBaseChangeEquiv :
    letI : Algebra (A ⊗[R] S) (B ⊗[R] S) :=
      (tensorCoefficientRingMap R S (IsScalarTower.toAlgHom R A B)).hom.toAlgebra
    letI : Algebra (A ⊗[R] S) (C ⊗[R] S) :=
      (tensorCoefficientRingMap R S (IsScalarTower.toAlgHom R A C)).hom.toAlgebra
    ∃ E : ((B ⊗[R] S) ⊗[A ⊗[R] S] (C ⊗[R] S)) ≃ₐ[S] ((B ⊗[A] C) ⊗[R] S),
      (∀ (b : B) (s : S), E ((b ⊗ₜ[R] s) ⊗ₜ[A ⊗[R] S] 1) =
        (b ⊗ₜ[A] (1 : C)) ⊗ₜ[R] s) ∧
      (∀ (c : C) (s : S), E (1 ⊗ₜ[A ⊗[R] S] (c ⊗ₜ[R] s)) =
        ((1 : B) ⊗ₜ[A] c) ⊗ₜ[R] s) := by
  let f : A →ₐ[R] B := IsScalarTower.toAlgHom R A B
  let g : A →ₐ[R] C := IsScalarTower.toAlgHom R A C
  let l : B →ₐ[R] B ⊗[A] C := Algebra.TensorProduct.includeLeft
  let r : C →ₐ[R] B ⊗[A] C :=
    (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C).restrictScalars R
  letI : Algebra (A ⊗[R] S) (B ⊗[R] S) :=
    (tensorCoefficientRingMap R S f).hom.toAlgebra
  letI : Algebra (A ⊗[R] S) (C ⊗[R] S) :=
    (tensorCoefficientRingMap R S g).hom.toAlgebra
  have H : IsPushout (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)
      (CommRingCat.ofHom l.toRingHom) (CommRingCat.ofHom r.toRingHom) :=
    CommRingCat.isPushout_tensorProduct A B C
  have H' := tensorCoefficientRingMap_preserves_pushout R S f g l r H
  let H₀ := CommRingCat.isPushout_tensorProduct (A ⊗[R] S) (B ⊗[R] S) (C ⊗[R] S)
  let e := (H₀.isoIsPushout _ _ H').commRingCatIsoToRingEquiv
  have hleft (z : B ⊗[R] S) :
      e (z ⊗ₜ[A ⊗[R] S] (1 : C ⊗[R] S)) = (tensorCoefficientRingMap R S l).hom z := by
    exact congrArg (fun k : CommRingCat.of (B ⊗[R] S) ⟶
      CommRingCat.of ((B ⊗[A] C) ⊗[R] S) => k.hom z)
      (H₀.inl_isoIsPushout_hom _ _ H')
  have hright (z : C ⊗[R] S) :
      e ((1 : B ⊗[R] S) ⊗ₜ[A ⊗[R] S] z) = (tensorCoefficientRingMap R S r).hom z := by
    exact congrArg (fun k : CommRingCat.of (C ⊗[R] S) ⟶
      CommRingCat.of ((B ⊗[A] C) ⊗[R] S) => k.hom z)
      (H₀.inr_isoIsPushout_hom _ _ H')
  let E : ((B ⊗[R] S) ⊗[A ⊗[R] S] (C ⊗[R] S)) ≃ₐ[S] ((B ⊗[A] C) ⊗[R] S) :=
    { e with
      commutes' := fun s => by
        change e (((1 : B) ⊗ₜ[R] s) ⊗ₜ[A ⊗[R] S] 1) =
          (1 : B ⊗[A] C) ⊗ₜ[R] s
        rw [hleft]
        rfl }
  refine ⟨E,?_,?_⟩
  · intro b s
    exact hleft (b ⊗ₜ[R] s)
  · intro c s
    exact hright (c ⊗ₜ[R] s)

end VasiuICM
#print axioms VasiuICM.exists_relativeTensorCoefficientBaseChangeEquiv
