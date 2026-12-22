import RequestProject.Vasiu.ActualFieldCoefficientInjection
import RequestProject.Vasiu.AffineCoefficientTensorFinrank

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM

/-- Surjective base change kills the actual tensor cokernel, by native right
exactness. This uses no flatness of the coefficient algebra. -/
theorem subsingleton_tensor_cokernel_of_baseChange_surjective
    {R D P Q : Type u} [CommRing R] [CommRing D] [Algebra R D]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (f : P →ₗ[R] Q) (hf : Function.Surjective (f.baseChange D)) :
    Subsingleton (D ⊗[R] (Q ⧸ LinearMap.range f)) := by
  let π := (LinearMap.range f).mkQ
  have hsurj : Function.Surjective (π.lTensor D) :=
    LinearMap.lTensor_surjective D (Submodule.mkQ_surjective _)
  have hex : Function.Exact (f.lTensor D) (π.lTensor D) :=
    lTensor_exact D (LinearMap.exact_map_mkQ_range f) (Submodule.mkQ_surjective _)
  have hz : ∀ z : D ⊗[R] (Q ⧸ LinearMap.range f), z = 0 := by
    intro z
    obtain ⟨y,rfl⟩ := hsurj z
    obtain ⟨x,hx⟩ := hf y
    exact (hex y).mpr ⟨x,hx⟩
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- A finite flat actual cokernel with zero geometric field fibres vanishes.
The passage from Γ(Spec k,top) to native rank uses the checked coefficient
bridge, not a definitional identification. -/
theorem surjective_of_actual_field_baseChange_surjective
    (S : Scheme.{u}) [IsAffine S]
    {P Q : Type u} [AddCommGroup P] [Module Γ(S,⊤) P]
    [AddCommGroup Q] [Module Γ(S,⊤) Q]
    (f : P →ₗ[Γ(S,⊤)] Q)
    [Module.Finite Γ(S,⊤) (Q ⧸ LinearMap.range f)]
    [Module.Flat Γ(S,⊤) (Q ⧸ LinearMap.range f)]
    (hf : ∀ (K : Type u) [Field K] (g : Spec (.of K) ⟶ S),
      letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
        (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
      Function.Surjective (f.baseChange Γ(Spec (.of K),⊤))) :
    Function.Surjective f := by
  let C := Q ⧸ LinearMap.range f
  have hr : Module.rankAtStalk (R := Γ(S,⊤)) C = 0 := by
    funext p
    let g := affineCoefficientSpecMap S (CommRingCat.ofHom (algebraMap Γ(S,⊤) p.asIdeal.ResidueField))
    letI : Algebra Γ(S,⊤) Γ(Spec (.of p.asIdeal.ResidueField),⊤) :=
      (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    letI : Subsingleton (Γ(Spec (.of p.asIdeal.ResidueField),⊤) ⊗[Γ(S,⊤)] C) :=
      subsingleton_tensor_cokernel_of_baseChange_surjective f (hf p.asIdeal.ResidueField g)
    letI : Nontrivial Γ(Spec (.of p.asIdeal.ResidueField),⊤) := by
      refine ⟨⟨0,1,?_⟩⟩
      intro he
      have hh := congrArg (Scheme.ΓSpecIso (.of p.asIdeal.ResidueField)).hom he
      exact zero_ne_one (by simpa using! hh : (0 : p.asIdeal.ResidueField) = 1)
    exact (rankAtStalk_eq_actual_spec_tensor_finrank S C p).trans
      (Module.finrank_zero_of_subsingleton)
  have hsub : Subsingleton C :=
    (Module.rankAtStalk_eq_zero_iff_subsingleton (R := Γ(S,⊤)) (M := C)).mp hr
  exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hsub)

end VasiuICM
#print axioms VasiuICM.surjective_of_actual_field_baseChange_surjective
