import RequestProject.Conditional.LevelProjectionProEtale

/-!
# The actual generic fibre is the limit of the actual finite generic fibres

The scheme-level universal property of the full quotient tower implies its
universal property over the generic base after base change. The projections
and transitions below are the actual generic-fibre maps. No smoothness or
extension property is used. A chosen compact-open level witnesses that the
indexing family is nonempty; the full prime-to-p model supplies its base level.
-/

noncomputable section

namespace VasiuICM.FiniteLevel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open VasiuICM.ICMGeometry

universe u

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  {O : Type u} [CommRing O] {M : Scheme.{u}} {f : M ⟶ baseScheme O}
  {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ)

namespace FiniteLevelSystem

/-- The actual generic fibre of the quotient projection at a compact-open level. -/
def genericProj (H : CompactOpenSubgroup Γ) :
    genericFibre f ⟶ genericFibre (D H).structMor :=
  genericFibreMap (D H).proj (D H).proj_structMor

/-- The actual generic fibre of a transition in the quotient tower. -/
def genericTransition {H₁ H₂ : CompactOpenSubgroup Γ}
    (h : H₁.toSubgroup ≤ H₂.toSubgroup) :
    genericFibre (D H₁).structMor ⟶ genericFibre (D H₂).structMor :=
  genericFibreMap (D.transition h) (D.transition_structMor h)

@[reassoc (attr := simp)]
theorem genericProj_struct (H : CompactOpenSubgroup Γ) :
    D.genericProj H ≫ genericFibreStruct (D H).structMor = genericFibreStruct f :=
  genericFibreMap_struct _ _

@[reassoc (attr := simp)]
theorem genericTransition_struct {H₁ H₂ : CompactOpenSubgroup Γ}
    (h : H₁.toSubgroup ≤ H₂.toSubgroup) :
    D.genericTransition h ≫ genericFibreStruct (D H₂).structMor =
      genericFibreStruct (D H₁).structMor :=
  genericFibreMap_struct _ _

@[reassoc (attr := simp)]
theorem genericProj_transition {H₁ H₂ : CompactOpenSubgroup Γ}
    (h : H₁.toSubgroup ≤ H₂.toSubgroup) :
    D.genericProj H₁ ≫ D.genericTransition h = D.genericProj H₂ := by
  unfold genericProj genericTransition
  rw [← genericFibreMap_comp]
  exact genericFibreMap_congr _ _ (D.proj_transition h)

end FiniteLevelSystem

/-- The inverse-limit universal property in schemes over `genericBase O`.
Both the test cone and its unique lift are required to be over that base.
This uses the actual finite generic fibres and actual transition maps of `D`. -/
def IsLimitOfGenericLevels {V : Scheme.{u}} (v : V ⟶ genericBase O)
    (p : ∀ H : CompactOpenSubgroup Γ, V ⟶ genericFibre (D H).structMor) : Prop :=
  ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ genericBase O)
    (g : ∀ H : CompactOpenSubgroup Γ, Z ⟶ genericFibre (D H).structMor),
    (∀ H, g H ≫ genericFibreStruct (D H).structMor = z) →
    (∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      g H₁ ≫ D.genericTransition h = g H₂) →
    ∃! w : {w : Z ⟶ V // w ≫ v = z}, ∀ H, w.val ≫ p H = g H

/-- Base change of the actual full quotient-limit universal property to the
generic base. The chosen level is used only to check the structure morphism. -/
theorem isLimitOfGenericLevels (H₀ : CompactOpenSubgroup Γ)
    (hlim : IsLimitOfLevels D) :
    IsLimitOfGenericLevels D (genericFibreStruct f) D.genericProj := by
  intro Z z g hg hgtrans
  obtain ⟨m, hm, huniq⟩ := hlim
    (fun H => g H ≫ genericFibreProj (D H).structMor) (by
      intro H₁ H₂ h
      have hcompat := congrArg
        (fun k => k ≫ genericFibreProj (D H₂).structMor) (hgtrans h)
      simpa only [Category.assoc, FiniteLevelSystem.genericTransition,
        genericFibreMap_proj] using hcompat)
  have hmover : m ≫ f = z ≫ genericInclusion O := by
    calc
      m ≫ f = (m ≫ (D H₀).proj) ≫ (D H₀).structMor := by
        rw [Category.assoc, FiniteLevelQuotient.proj_structMor]
      _ = (g H₀ ≫ genericFibreProj (D H₀).structMor) ≫ (D H₀).structMor := by
        rw [hm H₀]
      _ = z ≫ genericInclusion O := by
        rw [Category.assoc, genericFibre_condition, ← Category.assoc, hg H₀]
  let l : Z ⟶ genericFibre f := pullback.lift m z hmover
  have hlproj : l ≫ genericFibreProj f = m := pullback.lift_fst _ _ _
  have hlover : l ≫ genericFibreStruct f = z := pullback.lift_snd _ _ _
  refine ⟨⟨l, hlover⟩, ?_, ?_⟩
  · intro H
    apply genericFibre_hom_ext
    · rw [Category.assoc, FiniteLevelSystem.genericProj, genericFibreMap_proj,
        ← Category.assoc, hlproj, hm H]
    · rw [Category.assoc, FiniteLevelSystem.genericProj_struct, hlover]
      exact (hg H).symm
  · rintro ⟨w, hw⟩ hwproj
    apply Subtype.ext
    apply genericFibre_hom_ext
    · rw [hlproj]
      apply huniq
      intro H
      have hcompat := congrArg
        (fun k => k ≫ genericFibreProj (D H).structMor) (hwproj H)
      simpa only [Category.assoc, FiniteLevelSystem.genericProj,
        genericFibreMap_proj] using hcompat
    · exact hw.trans hlover.symm

end VasiuICM.FiniteLevel
