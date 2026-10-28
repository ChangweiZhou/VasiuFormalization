import RequestProject.Vasiu.NoetherianIrreducibleComponentStructure
import RequestProject.Vasiu.VanishingIdealSubschemeReduced
import RequestProject.Vasiu.IrreducibleProperProjectiveChowModification

/-! A finite jointly-surjective family of actual projective Chow covers of
all irreducible components of an arbitrary proper scheme. The ambient scheme
need not be reduced or irreducible. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) [IsProper p]

theorem proper_component_projective_chow_cover
    (Z : IrreducibleClosedComponentIndex X) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsProper π ∧ Set.range π = Z.1 ∧
      ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ)
        (c : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule κ R)),
        IsClosedImmersion c ∧
        c ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec κ R = π ≫ p := by
  let pc := irreducibleClosedComponentι X Z ≫ p
  letI : LocallyOfFinitePresentation pc :=
    (irreducibleClosedComponent_structure_properties p Z).1
  obtain ⟨Y,P,π,k,pP,κ,hκ,hκne,cP,hπ,hπsurj,hk,hcP,hpP,hover,hcbase⟩ :=
    irreducible_proper_exists_projective_chow_modification pc
  letI : Fintype κ := hκ
  letI : Nonempty κ := hκne
  letI : IsProper π := hπ
  letI : Surjective π := hπsurj
  letI : IsClosedImmersion k := hk
  letI : IsClosedImmersion cP := hcP
  refine ⟨Y,π ≫ irreducibleClosedComponentι X Z,inferInstance,?_,
    κ,hκ,hκne,k ≫ cP,inferInstance,?_⟩
  · calc
      Set.range (π ≫ irreducibleClosedComponentι X Z) =
          Set.range (irreducibleClosedComponentι X Z) := by
        ext x
        constructor
        · rintro ⟨y,rfl⟩
          exact ⟨π y,rfl⟩
        · rintro ⟨z,rfl⟩
          obtain ⟨y,rfl⟩ := π.surjective z
          exact ⟨y,rfl⟩
      _ = Z.1 := irreducibleClosedComponentι_range X Z
  · rw [Category.assoc,hcbase,← hover,Category.assoc]

theorem proper_exists_finite_jointlySurjective_projective_chow_family :
    ∃ (ι : Type u) (_ : Fintype ι) (Y : ι → Scheme.{u}) (π : ∀ i, Y i ⟶ X),
      (∀ x : X, ∃ i, ∃ y : Y i, π i y = x) ∧
      ∀ i, IsProper (π i) ∧
        ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ)
          (c : Y i ⟶ Proj (MvPolynomial.homogeneousSubmodule κ R)),
          IsClosedImmersion c ∧
          c ≫ FiniteCoordinate.polynomialProjectiveSpaceToSpec κ R = π i ≫ p := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  letI : IsNoetherian X := ⟨⟩
  choose Y π hπ hrange hproj using proper_component_projective_chow_cover p
  refine ⟨IrreducibleClosedComponentIndex X,inferInstance,Y,π,?_,fun i => ⟨hπ i,hproj i⟩⟩
  intro x
  have hx : x ∈ ⋃ Z : IrreducibleClosedComponentIndex X,
      Set.range (irreducibleClosedComponentι X Z) := by
    rw [irreducibleClosedComponents_cover]
    trivial
  obtain ⟨Z,hZ⟩ := Set.mem_iUnion.mp hx
  rw [irreducibleClosedComponentι_range, ← hrange Z] at hZ
  obtain ⟨y,hy⟩ := hZ
  exact ⟨Z,y,hy⟩
end VasiuICM
#print axioms VasiuICM.proper_component_projective_chow_cover
#print axioms VasiuICM.proper_exists_finite_jointlySurjective_projective_chow_family
