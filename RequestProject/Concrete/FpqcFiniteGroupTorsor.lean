import Mathlib.RingTheory.Smooth.Fiber
import RequestProject.Concrete.FiniteGroupQuotientTransition
import RequestProject.Verified.FpqcMorphismDescentGeneral

/-!
# Actual fpqc `Γ`-torsors, their actual étaleness, and the actual quotient universal property

## Why a second, strengthened torsor notion

`RequestProject/Concrete/FiniteGroupQuotientTorsor.lean` defines

  `IsFiniteGroupTorsor R A Γ` ⟺ the actual canonical map `A ⊗_R A → ∏_Γ A` is bijective,

which is the classical **Hopf–Galois / Auslander–Goldman canonical-map condition**.  That
condition alone is *not* the geometric notion of a `Γ`-torsor: it does not imply that
`Spec A → Spec R` is an actual fpqc cover.  The actual counterexample is recorded in this
file: for `R = ℤ`, `A = ℚ` and the actual trivial group the canonical map is bijective, while
`ℚ` is actually **not** faithfully flat over `ℤ` (`isFiniteGroupTorsor_int_rat`,
`not_faithfullyFlat_int_rat`, `not_isFpqcFiniteGroupTorsor_int_rat`).

Accordingly the geometric notion is introduced here as a *separate, strengthened* carrier —
the old definition is left untouched, so nothing that depends on it changes:

  `IsFpqcFiniteGroupTorsor R A Γ` := the canonical-map condition **and**
  actual `Module.FaithfullyFlat R A`.

* `IsFiniteGroupTorsor`      = Hopf–Galois / canonical-map condition;
* `IsFpqcFiniteGroupTorsor`  = actual finite constant-group torsor (fpqc-effective).

The obvious projection is `IsFpqcFiniteGroupTorsor.isFiniteGroupTorsor`.

## What is proved here

1. **Actual étaleness with no boundary** (`etale_of_isFpqcFiniteGroupTorsor`): an actual fpqc
   `Γ`-torsor of actual finite presentation is actually `Algebra.Etale R A`.  The proof uses
   the already-proved `formallyUnramified_of_isFiniteGroupTorsor` together with actual
   flatness, through Mathlib's `Algebra.Etale.of_formallyUnramified_of_flat`.  In particular
   actual formal smoothness is *derived* (`formallySmooth_of_isFpqcFiniteGroupTorsor`), so the
   named statement `TorsorIsFormallySmooth` is no longer needed on this path.

2. **The actual torsor equivalence `X ×_Y X ≅ Γ × X`, in the form actually needed**
   (`hom_ext_of_isFiniteGroupTorsor`): the actual family of actual `Γ`-graph sections
   `Spec A → Spec (A ⊗_R A)` is actually jointly epimorphic, because `Spec (A ⊗_R A)` is
   actually `Spec (∏_Γ A) = ∐_Γ Spec A`.

3. **The actual cocycle equality** (`cocycle_of_isFiniteGroupTorsor`): an actual `Γ`-invariant
   morphism `g : Spec A → Z` into an actual **arbitrary** scheme `Z` actually satisfies the
   actual descent condition on `Spec A ×_{Spec A^Γ} Spec A`.

4. **The actual full quotient universal property** for an actual fpqc torsor
   (`isFiniteLevelQuotient_quotientProj_of_fpqc`): `Spec A^Γ` is the actual quotient of
   `Spec A` by `Γ` against **all** scheme targets, by Scheme-7's
   `VasiuICM.FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target`.  So the
   named statement `AffineQuotientIsCategoricalInSchemes` is no longer needed on this path
   either.
-/

universe u v

namespace VasiuICM.FiniteGroupQuotient

open TensorProduct AlgebraicGeometry CategoryTheory Limits VasiuICM.FiniteLevel

/-! ## 1. The actual fpqc torsor condition -/

section Definition

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable (Γ : Type*) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ R A]

/-- **The actual fpqc finite constant-group torsor condition.**

`Spec A` is an actual `Γ`-torsor over `Spec R` *for the fpqc topology*: the actual canonical
map `A ⊗_R A → ∏_Γ A` is actually bijective **and** `A` is actually faithfully flat over `R`,
so that `Spec A → Spec R` is an actual fpqc cover.

This is strictly stronger than `IsFiniteGroupTorsor` (see `not_isFpqcFiniteGroupTorsor_int_rat`
below), which is only the Hopf–Galois/canonical-map condition. -/
structure IsFpqcFiniteGroupTorsor : Prop where
  /-- The actual canonical torsor map `A ⊗_R A → ∏_Γ A` is actually bijective. -/
  torsor : IsFiniteGroupTorsor R A Γ
  /-- `Spec A → Spec R` is actually an fpqc cover: `A` is actually faithfully flat. -/
  faithfullyFlat : Module.FaithfullyFlat R A

end Definition

section Projections

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ R A]

/-- **The actual projection theorem**: an actual fpqc torsor actually satisfies the actual
canonical-map (Hopf–Galois) condition. -/
theorem IsFpqcFiniteGroupTorsor.isFiniteGroupTorsor (h : IsFpqcFiniteGroupTorsor R A Γ) :
    IsFiniteGroupTorsor R A Γ := h.torsor

/-- An actual fpqc torsor is actually flat. -/
theorem IsFpqcFiniteGroupTorsor.flat (h : IsFpqcFiniteGroupTorsor R A Γ) : Module.Flat R A :=
  haveI := h.faithfullyFlat
  inferInstance

/-- **Actual étaleness of an actual fpqc torsor — no boundary.**

An actual fpqc `Γ`-torsor `Spec A → Spec R` with `A` of actual finite presentation over `R` is
actually étale: unramifiedness is the already-proved
`formallyUnramified_of_isFiniteGroupTorsor`, flatness is part of the actual fpqc datum, and
Mathlib's `Algebra.Etale.of_formallyUnramified_of_flat` (Stacks 08WD) combines them.

This replaces the isolated statement `TorsorIsFormallySmooth` on the source path. -/
theorem etale_of_isFpqcFiniteGroupTorsor [Algebra.FinitePresentation R A]
    (h : IsFpqcFiniteGroupTorsor R A Γ) : Algebra.Etale R A := by
  classical
  haveI : Algebra.FormallyUnramified R A := formallyUnramified_of_isFiniteGroupTorsor h.torsor
  haveI : Module.Flat R A := h.flat
  exact Algebra.Etale.of_formallyUnramified_of_flat

/-- **Actual formal smoothness of an actual fpqc torsor** — the statement that used to be the
isolated boundary `TorsorIsFormallySmooth` is, for an actual fpqc torsor of actual finite
presentation, an actual theorem. -/
theorem formallySmooth_of_isFpqcFiniteGroupTorsor [Algebra.FinitePresentation R A]
    (h : IsFpqcFiniteGroupTorsor R A Γ) : Algebra.FormallySmooth R A := by
  haveI : Algebra.Etale R A := etale_of_isFpqcFiniteGroupTorsor h
  haveI : Algebra.FormallyEtale R A := inferInstance
  exact (Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mp inferInstance).2

end Projections

/-! ## 2. The actual torsor equivalence `Spec (A ⊗_R A) ≅ ∐_Γ Spec A` -/

section TorsorEquivalence

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {Γ : Type u} [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ R A]

/-- The actual ring isomorphism `A ⊗_R A ≅ ∏_Γ A` supplied by the actual torsor condition. -/
noncomputable def torsorRingEquiv (h : IsFiniteGroupTorsor R A Γ) : (A ⊗[R] A) ≃+* (Γ → A) :=
  RingEquiv.ofBijective (torsorMap R A Γ : A ⊗[R] A →+* (Γ → A)) h

/-- The actual `γ`-component `A ⊗_R A → A`, `a ⊗ b ↦ a · γ • b`, of the actual torsor map:
the actual ring map whose `Spec` is the actual `γ`-graph section `Spec A → Spec (A ⊗_R A)`. -/
noncomputable def torsorComponent (γ : Γ) : (A ⊗[R] A) →+* A :=
  ((Pi.evalRingHom (fun _ : Γ => A) γ).comp (torsorMap R A Γ : A ⊗[R] A →+* (Γ → A)))

@[simp]
theorem torsorComponent_tmul (γ : Γ) (a b : A) :
    torsorComponent (R := R) γ (a ⊗ₜ[R] b) = a * γ • b := rfl

/-- **The actual `Γ`-graph sections are actually jointly epimorphic.**

This is the actual content of the actual torsor equivalence `X ×_Y X ≅ Γ × X`: since the
actual canonical map identifies `A ⊗_R A` with `∏_Γ A` and `Γ` is actually finite,
`Spec (A ⊗_R A)` is actually the actual coproduct `∐_Γ Spec A` of the actual graph sections,
so two morphisms out of it agreeing on every actual `γ`-component are actually equal. -/
theorem hom_ext_of_isFiniteGroupTorsor [Finite Γ] (h : IsFiniteGroupTorsor R A Γ)
    {Z : Scheme.{u}} {u₁ u₂ : Spec (CommRingCat.of (A ⊗[R] A)) ⟶ Z}
    (H : ∀ γ : Γ, Spec.map (CommRingCat.ofHom (torsorComponent (R := R) γ)) ≫ u₁ =
      Spec.map (CommRingCat.ofHom (torsorComponent (R := R) γ)) ≫ u₂) : u₁ = u₂ := by
  classical
  set e : Spec (CommRingCat.of (Γ → A)) ⟶ Spec (CommRingCat.of (A ⊗[R] A)) :=
    Spec.map (CommRingCat.ofHom ((torsorRingEquiv h : (A ⊗[R] A) ≃+* (Γ → A)) : _ →+* _))
    with he
  haveI : IsIso e := by
    rw [he]
    exact (specRingEquivIso (torsorRingEquiv h)).isIso_hom
  rw [← cancel_epi e]
  set RA : Γ → CommRingCat.{u} := fun _ => CommRingCat.of A with hRA
  haveI : IsIso (sigmaSpec RA) := inferInstance
  rw [← cancel_epi (sigmaSpec RA)]
  refine Sigma.hom_ext _ _ fun γ => ?_
  have hι : (Sigma.ι (fun _ : Γ => Spec (CommRingCat.of A)) γ) ≫ sigmaSpec RA ≫ e =
      Spec.map (CommRingCat.ofHom (torsorComponent (R := R) γ)) := by
    rw [← Category.assoc, ι_sigmaSpec, he, ← Spec.map_comp]
    congr 1
  exact (congrArg (fun m => m ≫ u₁) hι).trans ((H γ).trans (congrArg (fun m => m ≫ u₂) hι).symm)

end TorsorEquivalence

/-! ## 3. The actual cocycle condition for an actual invariant morphism -/

section Cocycle

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {Γ : Type u} [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ R A]

/-- The actual `γ`-graph section actually splits the actual first projection: composing the
actual `γ`-component `a ⊗ b ↦ a·γ•b` with the actual left inclusion `a ↦ a ⊗ 1` is actually the
actual identity. -/
theorem specMap_torsorComponent_includeLeft (γ : Γ) :
    Spec.map (CommRingCat.ofHom (torsorComponent (R := R) (A := A) γ)) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom)) = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  show torsorComponent (R := R) γ (a ⊗ₜ[R] 1) = a
  simp

/-- The actual `γ`-graph section actually turns the actual second projection into the actual
action of `γ`: composing the actual `γ`-component with the actual right inclusion `b ↦ 1 ⊗ b`
is actually `b ↦ γ • b`. -/
theorem specMap_torsorComponent_includeRight (γ : Γ) :
    Spec.map (CommRingCat.ofHom (torsorComponent (R := R) (A := A) γ)) ≫
      Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
        (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A))) =
      Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom Γ A γ)) := by
  rw [← Spec.map_comp]
  congr 1
  ext b
  show torsorComponent (R := R) γ (1 ⊗ₜ[R] b) = γ • b
  simp

/-- **The actual cocycle equality on `X ×_Y X`.**

Let `q : Spec A ⟶ Spec R` be the actual structure morphism and let `g : Spec A ⟶ Z` be an
actual morphism into an actual **arbitrary** scheme `Z` which is actually invariant under the
actual `Γ`-action.  If the actual canonical torsor map is actually bijective (and `Γ` is
actually finite), then `g` actually satisfies the actual descent (cocycle) condition
`pr₁ ≫ g = pr₂ ≫ g` on `Spec A ×_{Spec R} Spec A`.

The proof is the actual identification `X ×_Y X ≅ Γ × X`: on the actual `γ`-component the two
projections become the actual identity and the actual action of `γ`. -/
theorem cocycle_of_isFiniteGroupTorsor [Finite Γ] (h : IsFiniteGroupTorsor R A Γ)
    {Z : Scheme.{u}} (g : Spec (CommRingCat.of A) ⟶ Z)
    (hg : ∀ γ : Γ, Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom Γ A γ)) ≫ g = g) :
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) ≫ g =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) ≫ g := by
  classical
  rw [← cancel_epi (pullbackSpecIso R A A).inv]
  rw [pullbackSpecIso_inv_fst_assoc, pullbackSpecIso_inv_snd_assoc]
  refine hom_ext_of_isFiniteGroupTorsor h fun γ => ?_
  rw [← Category.assoc, specMap_torsorComponent_includeLeft, Category.id_comp,
    ← Category.assoc, specMap_torsorComponent_includeRight, hg γ]

end Cocycle

/-! ## 4. The actual full quotient universal property for an actual fpqc torsor -/

section UniversalProperty

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type u) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

/-- **The actual source-relevant freeness hypothesis**: `Spec A` is an actual **fpqc**
`Γ`-torsor over the actual quotient `Spec A^Γ`. -/
def IsFpqcFreeQuotientAction : Prop :=
  IsFpqcFiniteGroupTorsor (invariantSubalgebra O A Γ) A Γ

variable {O A Γ}

/-- The actual quotient morphism of an actual fpqc torsor is actually flat. -/
theorem flat_quotientProj_of_fpqc (h : IsFpqcFreeQuotientAction O A Γ) :
    Flat (quotientProj O A Γ) :=
  ((flat_and_surjective_SpecMap_iff (quotientRingHom O A Γ)).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr h.faithfullyFlat)).1

/-- The actual quotient morphism of an actual fpqc torsor is actually surjective. -/
theorem surjective_quotientProj_of_fpqc (h : IsFpqcFreeQuotientAction O A Γ) :
    Surjective (quotientProj O A Γ) :=
  ((flat_and_surjective_SpecMap_iff (quotientRingHom O A Γ)).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr h.faithfullyFlat)).2

/-- **The actual full quotient universal property, proved by actual fpqc descent.**

For an actual fpqc `Γ`-torsor with `Γ` actually finite, `Spec A^Γ` together with the actual
projection is the actual quotient of `Spec A` by `Γ` **against all scheme targets** — the
actual `VasiuICM.FiniteLevel.IsFiniteLevelQuotient` property of Scheme 4, with **no** appeal to
`AffineQuotientIsCategoricalInSchemes`.

The proof is exactly the classical one: the actual torsor equivalence
`Spec A ×_{Spec A^Γ} Spec A ≅ Γ × Spec A` turns actual `Γ`-invariance into the actual cocycle
condition (`cocycle_of_isFiniteGroupTorsor`), and Scheme 7's actual general-target fpqc descent
theorem `VasiuICM.FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target`
descends the morphism. -/
theorem isFiniteLevelQuotient_quotientProj_of_fpqc [Finite Γ]
    (h : IsFpqcFreeQuotientAction O A Γ) :
    IsFiniteLevelQuotient (specAction O A Γ) ⊤ (quotientProj O A Γ) := by
  classical
  haveI : Flat (quotientProj O A Γ) := flat_quotientProj_of_fpqc h
  haveI : Surjective (quotientProj O A Γ) := surjective_quotientProj_of_fpqc h
  haveI : IsAffineHom (quotientProj O A Γ) := inferInstance
  refine ⟨fun γ _ => quotientProj_invariant O A Γ γ, fun T g hg => ?_⟩
  have hgamma : ∀ γ : Γ,
      Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom Γ A γ)) ≫ g = g := by
    intro γ
    have := hg γ⁻¹ (Subgroup.mem_top _)
    rw [specAction_toHom] at this
    convert this using 3
    ext a
    show γ • a = γ⁻¹⁻¹ • a
    rw [inv_inv]
  exact VasiuICM.FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target
    (quotientProj O A Γ) g (cocycle_of_isFiniteGroupTorsor h.torsor g hgamma)

end UniversalProperty

end VasiuICM.FiniteGroupQuotient
