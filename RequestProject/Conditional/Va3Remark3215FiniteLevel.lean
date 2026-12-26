import RequestProject.Conditional.Va3Remark3215FromExtensionProperty
import RequestProject.Conditional.Va3QuotientClopen

/-!
# Va3 Remark 3.2.15 at finite level, from the all-level models

Source: Va3, Remark 3.2.15 (`Va2.tex` l. 2012–2016): if `𝓜 → 𝓜₁` comes from an injective map
of quadruples with `G^der = G₁^der`, then `𝓜` is an open closed subscheme of `𝓜₁` and, for every
compact open `H₀`, `𝓜/H₀` is an open closed subscheme of `𝓜₁/H₀`.

`finiteLevel_isOpenImmersion_isClosedImmersion` derives the finite-level statement from data at
the **all-level** objects: both have the extension property and lie in the test class, the
generic map is open and closed, and the map is equivariant. No extension property of a finite
quotient is used (Va3 does not have one: the finite quotients of `𝓜` do not have EP in general).
That the all-level objects lie in the test class is Va3 3.2.2 4) A) for Vasiu's healthy regular
class; it is a hypothesis here because the repository's test classes are only required to contain
the smooth schemes.
-/

noncomputable section

namespace VasiuICM.ICMGeometry.Remark3215

open AlgebraicGeometry CategoryTheory VasiuICM.FiniteLevel

universe v

variable {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
  {Mc Ma : Scheme.{0}} {fc : Mc ⟶ baseScheme O} {fa : Ma ⟶ baseScheme O}
  (φ : Mc ⟶ Ma) (hφ : φ ≫ fa = fc)
  [IsOpenImmersion (genericFibreMap φ hφ)] [IsClosedImmersion (genericFibreMap φ hφ)]
  (N : NormalFlatGenericClopenExtensionTheorem T) (haH : T.IsHealthyRegular fa)
  (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme O),
    T.IsHealthyRegular fY → DenseRange (genericFibreProj fY).base)
  (hcH : T.IsHealthyRegular fc)

include hφ N haH genericDense hcH in
/-- **Va3 Remark 3.2.15 at finite level.** -/
theorem finiteLevel_isOpenImmersion_isClosedImmersion
    (hc : HasExtensionProperty T fc) (ha : HasExtensionProperty T fa)
    {Γ Γ₁ : Type v} [Group Γ] [Group Γ₁] (ρ : HeckeAction Γ fc) (ρ₁ : HeckeAction Γ₁ fa)
    {H : Subgroup Γ} {H₁ : Subgroup Γ₁} {ϕ : Γ → Γ₁}
    (hequiv : ∀ γ ∈ H, (ρ γ).toHom ≫ φ = φ ≫ (ρ₁ (ϕ γ)).toHom)
    (hϕ : ∀ δ ∈ H₁, ∃ γ ∈ H, ϕ γ = δ)
    {Qc Qa : Scheme.{0}} {πc : Mc ⟶ Qc} {πa : Ma ⟶ Qa}
    (hπc : IsFiniteLevelQuotient ρ H πc) (hπa : IsFiniteLevelQuotient ρ₁ H₁ πa)
    (φbar : Qc ⟶ Qa) (hbar : πc ≫ φbar = φ ≫ πa) :
    IsOpenImmersion φbar ∧ IsClosedImmersion φbar := by
  have := isOpenImmersion_of_generic_clopen φ hφ N haH genericDense hcH hc ha
  have := isClosedImmersion_of_generic_clopen φ hφ N haH genericDense hcH hc ha
  exact ⟨quotientMap_isOpenImmersion hπc hπa φ hequiv hϕ φbar hbar,
    quotientMap_isClosedImmersion hπc hπa φ hequiv hϕ φbar hbar⟩

end VasiuICM.ICMGeometry.Remark3215

#print axioms VasiuICM.ICMGeometry.Remark3215.finiteLevel_isOpenImmersion_isClosedImmersion
