import RequestProject.Concrete.FiniteGroupQuotientTransition

/-!
# Adapters: the actual affine quotient as an actual Scheme-4 finite-level quotient

This file connects the actual affine finite-group quotient built in
`RequestProject/Concrete/AffineFiniteGroupQuotient.lean` and
`RequestProject/Concrete/FiniteGroupQuotientTransition.lean` with the finite-level interface of
`RequestProject/Conditional/FiniteLevelIntegralModels.lean`
(`VasiuICM.FiniteLevel.IsFiniteLevelQuotient`, `VasiuICM.FiniteLevel.FiniteLevelQuotient`),
without modifying that file.

## What changed for the Scheme-4 boundary

Before this layer, `FiniteLevelQuotient` was a *pure* external datum: the quotient scheme, the
projection and the universal property all had to be supplied.  Now, in the affine case:

* the quotient scheme is **constructed** (`quotientScheme` = `Spec` of the actual invariant
  algebra);
* the projection is **constructed** (`quotientProj`);
* the universal property against **affine** targets is **proved**
  (`isAffineTargetQuotient_quotientProj`);
* integrality is **proved**, finiteness is **proved** under module finiteness;
* the transition morphisms `𝓜/H₂ ⟶ 𝓜/H₁` are **constructed** and **proved** to be quotients by
  the actual finite deck group.

What remains are exactly two named statements, both isolated here or in
`AffineFiniteGroupQuotient.lean`:

1. `AffineQuotientIsCategoricalInSchemes` — passing from affine test objects to arbitrary
   scheme test objects;
2. `StableAffineCoverQuotientGluingTheorem` — gluing the affine quotients of a `Γ`-stable
   affine cover into a global quotient.

Neither is the *existence* of the quotient any more.  In one nondegenerate case
(`Examples.isFiniteLevelQuotient_trivial_swapGroup`) the full Scheme-4 universal property is
proved outright with no boundary at all.
-/

universe u v

namespace VasiuICM.FiniteGroupQuotient

open AlgebraicGeometry CategoryTheory VasiuICM.FiniteLevel

noncomputable section

/-! ## 1. The affine quotient as a Scheme-4 `FiniteLevelQuotient` -/

section Affine

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type v) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

/-- **The actual affine quotient, packaged as an actual Scheme-4 `FiniteLevelQuotient`.**

The scheme and the projection are the actual constructed ones; only the passage from affine
test objects to arbitrary scheme test objects is imported, through the single named statement
`AffineQuotientIsCategoricalInSchemes`. -/
def affineFiniteLevelQuotient (hb : AffineQuotientIsCategoricalInSchemes.{u, v}) :
    FiniteLevelQuotient (specAction O A Γ) ⊤ where
  Q := quotientScheme O A Γ
  proj := quotientProj O A Γ
  isQuotient := hb _ _ _ (isAffineTargetQuotient_quotientProj O A Γ)

@[simp]
theorem affineFiniteLevelQuotient_proj (hb : AffineQuotientIsCategoricalInSchemes.{u, v}) :
    (affineFiniteLevelQuotient O A Γ hb).proj = quotientProj O A Γ := rfl

/-- The actual structure morphism of the actual packaged quotient is compatible with the
actual constructed one over `Spec O`. -/
theorem affineFiniteLevelQuotient_structMor (hb : AffineQuotientIsCategoricalInSchemes.{u, v}) :
    (affineFiniteLevelQuotient O A Γ hb).structMor = quotientStructMap O A Γ := by
  refine (affineFiniteLevelQuotient O A Γ hb).isQuotient.hom_ext ?_
  rw [FiniteLevelQuotient.proj_structMor]
  exact (quotientProj_structMap O A Γ).symm

end Affine

/-! ## 2. The finite-level transition as a Scheme-4 quotient -/

section Transition

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type v) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]
variable (N : Subgroup Γ) [N.Normal]

/-- **The actual transition `𝓜/H₂ ⟶ 𝓜/H₁`, packaged as an actual Scheme-4
`FiniteLevelQuotient` for the actual finite deck group.** -/
def transitionFiniteLevelQuotient (hb : AffineQuotientIsCategoricalInSchemes.{u, v}) :
    FiniteLevelQuotient (specAction O (subgroupInvariants O A Γ N) (Γ ⧸ N)) ⊤ where
  Q := quotientScheme O A Γ
  proj := transitionMap O A Γ N
  isQuotient := hb _ _ _ (isAffineTargetQuotient_transitionMap O A Γ N)

@[simp]
theorem transitionFiniteLevelQuotient_proj (hb : AffineQuotientIsCategoricalInSchemes.{u, v}) :
    (transitionFiniteLevelQuotient O A Γ N hb).proj = transitionMap O A Γ N := rfl

end Transition

/-! ## 3. The one remaining global boundary: gluing over a `Γ`-stable affine cover -/

section Gluing

/-- **The single remaining global statement of the finite-level quotient layer.**

Every ingredient of the affine case is a theorem of this layer.  What is *not* proved here is
that the affine quotients of a `Γ`-stable affine cover glue to a global quotient carrying the
global universal property.  It is isolated as this one statement, whose hypothesis is exactly
the existence of an actual `H`-stable actual affine cover — the situation of [Va3, 3.2.3 2)],
where the quotients are formed locally on affine charts and glued.

Note that the affine case is the special case of the trivial cover by the whole space, so this
statement also subsumes `AffineQuotientIsCategoricalInSchemes` there.

**NARROWED.**  The universal-property half of this statement is no longer part of the gap: by
`VasiuICM.FiniteGroupQuotient.isFiniteLevelQuotient_of_isGlobalFpqcTorsor`
(`RequestProject/Concrete/GlobalFpqcTorsorQuotient.lean`), as soon as a candidate global
projection is an actual fpqc torsor — affine, flat, surjective, invariant, with jointly
epimorphic graph sections — it automatically carries the actual full universal property, for
an actual arbitrary (nonaffine) scheme `M`.  What remains open is only the actual
*construction*: gluing the actual affine chart quotients into an actual scheme.  See
`FINITE_ETALE_TORSOR_QUOTIENT_COMPLETION_REPORT.md`. -/
def StableAffineCoverQuotientGluingTheorem : Prop :=
  ∀ {Γ : Type v} [Group Γ] [Finite Γ] {S M : Scheme.{u}} {f : M ⟶ S} (ρ : HeckeAction Γ f)
    (H : Subgroup Γ),
    (∀ x : M, ∃ U : M.Opens, x ∈ U ∧ IsAffineOpen U ∧
      ∀ γ ∈ H, (ρ γ).toHom ⁻¹ᵁ U = U) →
    ∃ (Q : Scheme.{u}) (π : M ⟶ Q), IsFiniteLevelQuotient ρ H π

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type v) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

/-- An actual affine model actually carries an actual `Γ`-stable actual affine cover: the
whole space.  So the gluing statement above actually applies to the affine case. -/
theorem stableAffineCover_of_affine (H : Subgroup Γ) :
    ∀ x : affineModel A, ∃ U : (affineModel A).Opens, x ∈ U ∧ IsAffineOpen U ∧
      ∀ γ ∈ H, ((specAction O A Γ) γ).toHom ⁻¹ᵁ U = U := by
  intro x
  exact ⟨⊤, trivial, isAffineOpen_top _, fun γ _ => rfl⟩

/-- Given the actual gluing statement, the actual affine model actually has an actual
finite-level quotient in the actual Scheme-4 sense. -/
theorem exists_finiteLevelQuotient_of_gluing [Finite Γ]
    (hb : StableAffineCoverQuotientGluingTheorem.{u, v}) (H : Subgroup Γ) :
    ∃ (Q : Scheme.{u}) (π : affineModel A ⟶ Q),
      IsFiniteLevelQuotient (specAction O A Γ) H π :=
  hb (specAction O A Γ) H (stableAffineCover_of_affine O A Γ H)

end Gluing

end

end VasiuICM.FiniteGroupQuotient
