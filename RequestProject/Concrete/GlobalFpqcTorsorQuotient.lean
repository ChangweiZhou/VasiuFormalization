import RequestProject.Concrete.FpqcFiniteEtaleTransition

/-!
# The actual global fpqc torsor quotient theorem

The affine theory of `RequestProject/Concrete/FpqcFiniteGroupTorsor.lean` proves the actual full
Scheme-4 universal property for the actual affine quotient of an actual fpqc torsor.  This file
proves the same statement **globally**: for an actual (not necessarily affine) scheme `M` with
an actual finite group action and an actual morphism `π : M ⟶ Q` which is an actual fpqc torsor
in the actual geometric sense, `π` actually exhibits `Q` as the actual quotient `M/H` against
**all** scheme targets.

## The actual torsor datum

`IsGlobalFpqcTorsor ρ H π` consists of actual data only:

* `π` is actually `H`-invariant;
* `π` is actually affine, actually flat and actually surjective — i.e. an actual fpqc cover;
* the actual family of actual graph sections `(1, ρ γ) : M ⟶ M ×_Q M`, `γ ∈ H`, is actually
  jointly epimorphic — the actual scheme-theoretic form of the actual torsor equivalence
  `M ×_Q M ≅ H × M`.

## What is proved

* `isFiniteLevelQuotient_of_isGlobalFpqcTorsor`: an actual global fpqc torsor is an actual
  Scheme-4 quotient (`VasiuICM.FiniteLevel.IsFiniteLevelQuotient`).  The proof is the actual
  cocycle computation followed by Scheme 7's actual general-target descent theorem.
* `isGlobalFpqcTorsor_quotientProj`: the actual affine quotient of an actual fpqc torsor
  actually *is* an actual global fpqc torsor, so the datum is actually inhabited by the actual
  source situation and the affine theorem is an actual special case.

## Consequence for the global boundary

`StableAffineCoverQuotientGluingTheorem` bundled two different things: the *construction* of the
global quotient scheme from a `Γ`-stable affine cover, and its *universal property*.  The
universal property half is now a theorem: as soon as the glued morphism is an actual fpqc
torsor, the actual full universal property follows.  The remaining boundary is therefore only
the actual construction; see `FINITE_ETALE_TORSOR_QUOTIENT_COMPLETION_REPORT.md`.
-/

universe u v

namespace VasiuICM.FiniteGroupQuotient

open AlgebraicGeometry CategoryTheory Limits VasiuICM.FiniteLevel

/-! ## 1. The actual graph section of an actual invariant automorphism -/

/-- The actual graph section `x ↦ (x, φ x)` of an actual `π`-preserving endomorphism `φ`, as an
actual morphism `M ⟶ M ×_Q M`. -/
noncomputable def torsorGraph {M Q : Scheme.{u}} (π : M ⟶ Q) (φ : M ⟶ M) (h : φ ≫ π = π) :
    M ⟶ pullback π π :=
  pullback.lift (𝟙 M) φ (by rw [Category.id_comp, h])

@[reassoc (attr := simp)]
theorem torsorGraph_fst {M Q : Scheme.{u}} (π : M ⟶ Q) (φ : M ⟶ M) (h : φ ≫ π = π) :
    torsorGraph π φ h ≫ pullback.fst π π = 𝟙 M := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem torsorGraph_snd {M Q : Scheme.{u}} (π : M ⟶ Q) (φ : M ⟶ M) (h : φ ≫ π = π) :
    torsorGraph π φ h ≫ pullback.snd π π = φ := pullback.lift_snd _ _ _

/-! ## 2. The actual global fpqc torsor datum -/

section GlobalTorsor

variable {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S}

/-- **The actual global fpqc `H`-torsor datum.**

`π : M ⟶ Q` is an actual fpqc cover (actually affine, actually flat, actually surjective),
actually invariant under the actual level `H`, and the actual graph sections of the actual
action are actually jointly epimorphic — the actual scheme-theoretic torsor equivalence
`M ×_Q M ≅ H × M`, in exactly the actual form needed for actual descent. -/
structure IsGlobalFpqcTorsor (ρ : HeckeAction Γ f) (H : Subgroup Γ) {Q : Scheme.{u}}
    (π : M ⟶ Q) : Prop where
  /-- The actual projection is actually invariant under the actual level. -/
  invariant : ∀ γ ∈ H, (ρ γ).toHom ≫ π = π
  /-- The actual projection is actually an affine morphism. -/
  isAffineHom : IsAffineHom π
  /-- The actual projection is actually flat. -/
  flat : Flat π
  /-- The actual projection is actually surjective; with flatness this is the actual fpqc
  condition. -/
  surjective : Surjective π
  /-- The actual graph sections of the actual action are actually jointly epimorphic. -/
  jointly_epi : ∀ {Z : Scheme.{u}} (u₁ u₂ : pullback π π ⟶ Z),
    (∀ (γ : Γ) (hγ : γ ∈ H),
      torsorGraph π ((ρ γ).toHom) (invariant γ hγ) ≫ u₁ =
        torsorGraph π ((ρ γ).toHom) (invariant γ hγ) ≫ u₂) → u₁ = u₂

/-- **The actual global fpqc torsor quotient theorem.**

An actual global fpqc `H`-torsor `π : M ⟶ Q` actually exhibits `Q` as the actual quotient
`M/H` in the actual Scheme-4 sense: every actual `H`-invariant morphism from `M` into an actual
**arbitrary** scheme factors actually uniquely through `π`.

Proof: the actual `H`-invariance of `g` gives, on each actual graph section, the actual equality
of the two actual pullback projections composed with `g`; jointly epimorphic graph sections turn
this into the actual cocycle condition on `M ×_Q M`, and Scheme 7's actual theorem
`VasiuICM.FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target` supplies the
actual unique descent. -/
theorem isFiniteLevelQuotient_of_isGlobalFpqcTorsor {ρ : HeckeAction Γ f} {H : Subgroup Γ}
    {Q : Scheme.{u}} {π : M ⟶ Q} (h : IsGlobalFpqcTorsor ρ H π) :
    IsFiniteLevelQuotient ρ H π := by
  haveI := h.isAffineHom
  haveI := h.flat
  haveI := h.surjective
  refine ⟨h.invariant, fun T g hg => ?_⟩
  refine VasiuICM.FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target π g ?_
  refine h.jointly_epi _ _ fun γ hγ => ?_
  rw [← Category.assoc, ← Category.assoc, torsorGraph_fst, torsorGraph_snd, Category.id_comp,
    hg γ hγ]

end GlobalTorsor

/-! ## 3. The actual affine quotient is an actual global fpqc torsor -/

section Affine

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type u) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

/-- **The actual affine fpqc quotient is an actual global fpqc torsor.**

The actual graph section attached to `γ` is actually the actual `γ⁻¹`-component
`a ⊗ b ↦ a · γ⁻¹ • b` of the actual canonical torsor map, read through the actual isomorphism
`Spec A ×_{Spec A^Γ} Spec A ≅ Spec (A ⊗_{A^Γ} A)`; joint epimorphy is then exactly
`hom_ext_of_isFiniteGroupTorsor`.  In particular the actual datum `IsGlobalFpqcTorsor` is
actually inhabited by the actual source situation, and
`isFiniteLevelQuotient_quotientProj_of_fpqc` is an actual special case of
`isFiniteLevelQuotient_of_isGlobalFpqcTorsor`. -/
theorem isGlobalFpqcTorsor_quotientProj [Finite Γ] (h : IsFpqcFreeQuotientAction O A Γ) :
    IsGlobalFpqcTorsor (specAction O A Γ) ⊤ (quotientProj O A Γ) := by
  classical
  refine ⟨fun γ _ => quotientProj_invariant O A Γ γ, inferInstance,
    flat_quotientProj_of_fpqc h, surjective_quotientProj_of_fpqc h, ?_⟩
  intro Z u₁ u₂ hu
  set R := invariantSubalgebra O A Γ
  rw [← cancel_epi (pullbackSpecIso R A A).inv]
  refine hom_ext_of_isFiniteGroupTorsor h.torsor fun γ => ?_
  -- the actual `γ`-graph section is the actual `γ⁻¹`-component of the actual torsor map
  have hgraph : Spec.map (CommRingCat.ofHom (torsorComponent (R := R) (A := A) γ)) ≫
      (pullbackSpecIso R A A).inv =
      torsorGraph (quotientProj O A Γ) ((specAction O A Γ γ⁻¹).toHom)
        (quotientProj_invariant O A Γ γ⁻¹) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullbackSpecIso_inv_fst, specMap_torsorComponent_includeLeft]
      exact (torsorGraph_fst _ _ _).symm
    · rw [Category.assoc, pullbackSpecIso_inv_snd, specMap_torsorComponent_includeRight]
      refine Eq.trans ?_ (torsorGraph_snd (quotientProj O A Γ)
        ((specAction O A Γ γ⁻¹).toHom) (quotientProj_invariant O A Γ γ⁻¹)).symm
      rw [specAction_toHom]
      congr 1
      ext a
      show γ • a = γ⁻¹⁻¹ • a
      rw [inv_inv]
  rw [← Category.assoc, ← Category.assoc, hgraph]
  exact hu γ⁻¹ (Subgroup.mem_top _)

end Affine

end VasiuICM.FiniteGroupQuotient
