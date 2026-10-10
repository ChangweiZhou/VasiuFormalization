import RequestProject.Conditional.GenericLevelLimit

/-!
# Comparison with an independently supplied generic inverse limit

An independent scheme `V` over the generic base, with compatible projections
to the actual finite generic fibres and their inverse-limit universal
property, is canonically isomorphic to the full model's actual generic fibre.
The construction does not define `V` as that generic fibre or as one quotient.
-/

noncomputable section

namespace VasiuICM.FiniteLevel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open VasiuICM.ICMGeometry

universe u

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  {O : Type u} [CommRing O] {M : Scheme.{u}} {f : M ⟶ baseScheme O}
  {ρ : HeckeAction Γ f} {D : FiniteLevelSystem ρ}
  {V : Scheme.{u}} {v : V ⟶ genericBase O}
  {p : ∀ H : CompactOpenSubgroup Γ, V ⟶ genericFibre (D H).structMor}

/-- The finite generic projections jointly distinguish morphisms over the
generic base whenever they exhibit their source as the inverse limit. -/
theorem IsLimitOfGenericLevels.hom_ext (hlim : IsLimitOfGenericLevels D v p)
    (hp : ∀ H, p H ≫ genericFibreStruct (D H).structMor = v)
    (hptrans : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄
      (h : H₁.toSubgroup ≤ H₂.toSubgroup), p H₁ ≫ D.genericTransition h = p H₂)
    {Z : Scheme.{u}} {z : Z ⟶ genericBase O} {a b : Z ⟶ V}
    (ha : a ≫ v = z) (hb : b ≫ v = z)
    (hab : ∀ H, a ≫ p H = b ≫ p H) : a = b := by
  obtain ⟨k, _, huniq⟩ := hlim z (fun H => b ≫ p H)
    (fun H => by rw [Category.assoc, hp H, hb])
    (fun H₁ H₂ h => by rw [Category.assoc, hptrans h])
  have ha' : (⟨a, ha⟩ : {w : Z ⟶ V // w ≫ v = z}) = k := huniq _ hab
  have hb' : (⟨b, hb⟩ : {w : Z ⟶ V // w ≫ v = z}) = k :=
    huniq _ (fun _ => rfl)
  exact congrArg Subtype.val (ha'.trans hb'.symm)

/-- The generic fibre and an independently supplied limit of the finite
generic fibres are uniquely isomorphic over the generic base, compatibly
with every actual finite generic projection. -/
theorem existsUnique_genericLevelIso (H₀ : CompactOpenSubgroup Γ)
    (hlim : IsLimitOfLevels D)
    (hp : ∀ H, p H ≫ genericFibreStruct (D H).structMor = v)
    (hptrans : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄
      (h : H₁.toSubgroup ≤ H₂.toSubgroup), p H₁ ≫ D.genericTransition h = p H₂)
    (hV : IsLimitOfGenericLevels D v p) :
    ∃! e : {e : genericFibre f ≅ V // e.hom ≫ v = genericFibreStruct f},
      ∀ H, e.val.hom ≫ p H = D.genericProj H := by
  have hM := isLimitOfGenericLevels D H₀ hlim
  obtain ⟨a, ha, _⟩ := hV (genericFibreStruct f) D.genericProj
    D.genericProj_struct (fun _ _ h => D.genericProj_transition h)
  obtain ⟨b, hb, _⟩ := hM v p hp hptrans
  have hab : a.val ≫ b.val = 𝟙 (genericFibre f) := by
    apply hM.hom_ext D.genericProj_struct (fun _ _ h => D.genericProj_transition h)
      (by rw [Category.assoc, b.property, a.property])
      (Category.id_comp (genericFibreStruct f))
    intro H
    rw [Category.assoc, hb H, ha H, Category.id_comp]
  have hba : b.val ≫ a.val = 𝟙 V := by
    apply hV.hom_ext hp hptrans
      (by rw [Category.assoc, a.property, b.property]) (Category.id_comp v)
    intro H
    rw [Category.assoc, ha H, hb H, Category.id_comp]
  refine ⟨⟨⟨a.val, b.val, hab, hba⟩, a.property⟩, ha, ?_⟩
  rintro ⟨e, he⟩ heproj
  apply Subtype.ext
  apply Iso.ext
  exact hV.hom_ext hp hptrans he a.property
    (fun H => (heproj H).trans (ha H).symm)

/-- The comparison isomorphism to the independently supplied generic limit. -/
def genericLevelIso (H₀ : CompactOpenSubgroup Γ) (hlim : IsLimitOfLevels D)
    (hp : ∀ H, p H ≫ genericFibreStruct (D H).structMor = v)
    (hptrans : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄
      (h : H₁.toSubgroup ≤ H₂.toSubgroup), p H₁ ≫ D.genericTransition h = p H₂)
    (hV : IsLimitOfGenericLevels D v p) : genericFibre f ≅ V :=
  (Classical.choose (existsUnique_genericLevelIso H₀ hlim hp hptrans hV)).val

@[reassoc]
theorem genericLevelIso_over (H₀ : CompactOpenSubgroup Γ) (hlim : IsLimitOfLevels D)
    (hp : ∀ H, p H ≫ genericFibreStruct (D H).structMor = v)
    (hptrans : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄
      (h : H₁.toSubgroup ≤ H₂.toSubgroup), p H₁ ≫ D.genericTransition h = p H₂)
    (hV : IsLimitOfGenericLevels D v p) :
    (genericLevelIso H₀ hlim hp hptrans hV).hom ≫ v = genericFibreStruct f :=
  (Classical.choose (existsUnique_genericLevelIso H₀ hlim hp hptrans hV)).property

@[reassoc]
theorem genericLevelIso_proj (H₀ : CompactOpenSubgroup Γ) (hlim : IsLimitOfLevels D)
    (hp : ∀ H, p H ≫ genericFibreStruct (D H).structMor = v)
    (hptrans : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄
      (h : H₁.toSubgroup ≤ H₂.toSubgroup), p H₁ ≫ D.genericTransition h = p H₂)
    (hV : IsLimitOfGenericLevels D v p) (H : CompactOpenSubgroup Γ) :
    (genericLevelIso H₀ hlim hp hptrans hV).hom ≫ p H = D.genericProj H :=
  (Classical.choose_spec (existsUnique_genericLevelIso H₀ hlim hp hptrans hV)).1 H

end VasiuICM.FiniteLevel
