import RequestProject.Va3.GeometricFlatBaseChange
import RequestProject.Conditional.ICMBaseChangeHecke

/-!
# Level quotients commute with flat base change of the arithmetic base

For a flat map of arithmetic bases `Spec O' → Spec O`, the base change of a geometric level quotient
`𝓜 → 𝓜/H` (`IsGeometric`) is a geometric level quotient of `𝓜_{O'}` by the base-changed action
(`IsGeometric.baseChange`), hence a finite-level quotient. This is the fact
`isIso_quotientBaseChangeComparison` takes as hypothesis (OPEN-10).
-/

noncomputable section

namespace VasiuICM.LevelQuotientBaseChange

open AlgebraicGeometry CategoryTheory Limits VasiuICM.ICMBaseChange VasiuICM.FiniteLevel VasiuICM.ICMGeometry
  VasiuICM.HeckeICM
  VasiuICM.GeometricLevelQuotient

universe u v

variable {O O' : Type u} [CommRing O] [CommRing O'] (B : ArithmeticBaseMap O O') (hflat : Flat B.baseMap)
  {M Q : Scheme.{u}} {Γ : Type v} [Group Γ] {f : M ⟶ baseScheme O} (ρ : HeckeAction Γ f)
  (H : Subgroup Γ) [TopologicalSpace H] [CompactSpace H] [TotallyDisconnectedSpace H]
  [IsTopologicalGroup H] {fQ : Q ⟶ baseScheme O} (π : M ⟶ Q) (hπ : π ≫ fQ = f)

include hflat in
/-- **Flat base change of a geometric level quotient is a geometric level quotient.** -/
theorem IsGeometric.baseChange (h : IsGeometric ρ H π) :
    IsGeometric (heckeBaseChangeOver B ρ) H (baseChangeMap B π hπ) := by
  obtain ⟨hqinv, haff, huc, hsurj, hinj, hcont, hinv⟩ := h
  have hP := isPullback_baseChangeMap B π hπ
  haveI := haff
  haveI := huc
  haveI : Flat (baseChangeProj B fQ) := flat_baseChangeProj hflat fQ
  haveI : IsAffineHom (baseChangeMap B π hπ) := MorphismProperty.of_isPullback hP haff
  haveI : UniversallyClosed (baseChangeMap B π hπ) := MorphismProperty.of_isPullback hP huc
  have hsurj' : Surjective (baseChangeMap B π hπ) :=
    MorphismProperty.of_isPullback (P := @Surjective) hP ⟨hsurj⟩
  have hqinv' := baseChangeMap_invariant B ρ H π hπ hqinv
  have hc := VasiuICM.GeometricFlatBaseChange.conditions_baseChange hP (τ ρ H)
    (τ (heckeBaseChangeOver B ρ) H) (fun k => hqinv k.1 k.2) (fun k => hqinv' k.1 k.2) (τ_one ρ H)
    (τ_mul ρ H) (τ_one _ H) (τ_mul _ H) (fun k => heckeBaseChangeOver_toHom_proj B ρ k.1)
    hinj hcont hinv
  exact ⟨hqinv', inferInstance, inferInstance, hsurj'.surj, hc.1, hc.2.1, hc.2.2⟩

include hflat in
/-- **The base change of a geometric level quotient is a finite-level quotient.** -/
theorem isFiniteLevelQuotient_baseChange (h : IsGeometric ρ H π) :
    IsFiniteLevelQuotient (heckeBaseChangeOver B ρ) H (baseChangeMap B π hπ) :=
  (IsGeometric.baseChange B hflat ρ H π hπ h).isFiniteLevelQuotient

end VasiuICM.LevelQuotientBaseChange
