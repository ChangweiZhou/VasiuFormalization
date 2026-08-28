import RequestProject.Concrete.FpqcFiniteGroupTorsor

/-!
# Actual finite étale torsor quotients, actual quotients in stages, and the actual Scheme-4
adapters

This file completes the finite-level pathway of [Va3, 3.2.3 2)], [Va3, 3.4.5] and [GST, 8.2.3]
for the source-relevant torsor notion `IsFpqcFiniteGroupTorsor`, with **no** appeal to the
named statements `TorsorIsFormallySmooth` or `AffineQuotientIsCategoricalInSchemes`.

## What is proved

* **Affine finite étale quotient, unconditional**
  (`finite_etale_quotientProj_of_fpqc`): for an actual fpqc `Γ`-torsor with `A` an actual
  finite `O`-module and of actual finite presentation over `A^Γ`, the actual projection
  `Spec A ⟶ Spec A^Γ` is actually finite **and** actually étale.

* **Quotient in stages** (`isFiniteLevelQuotient_transitionMap_of_fpqc`,
  `etale_transitionMap_of_fpqc`, `finite_etale_stages_of_fpqc`): for `N ⊴ Γ`, reusing the
  already-proved `A^Γ ≅ (A^N)^{Γ/N}` (`deckInvariantEquiv`), the two stages
  `Spec A ⟶ Spec A^N ⟶ Spec A^Γ` are actual finite étale torsor quotients, each with the
  actual **full** Scheme-4 universal property.

* **The finite étale property of the transition `𝓜/H₂ ⟶ 𝓜/H₁`**
  (`finite_etale_levelTransition_of_fpqc`), stated with Mathlib's actual
  `AlgebraicGeometry.IsFinite` and `AlgebraicGeometry.Etale` — no external `EtaleTransition`
  predicate.

* **Scheme-4 adapters** (`fpqcFiniteLevelQuotient`, `fpqcTransitionFiniteLevelQuotient`): the
  actual `VasiuICM.FiniteLevel.FiniteLevelQuotient` carriers of
  `RequestProject/Conditional/FiniteLevelIntegralModels.lean`, produced from actual fpqc
  torsor data alone.
-/

universe u v

namespace VasiuICM.FiniteLevel

open AlgebraicGeometry CategoryTheory

variable {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S}

/-- **The actual full quotient property is actually stable under composing with an actual
isomorphism** of the quotient scheme.  This is the exact analogue, for the full Scheme-4
property `IsFiniteLevelQuotient`, of `IsAffineTargetQuotient.comp_iso`, and it is how the
actual transition morphisms of the finite-level tower are recognized as actual quotient
morphisms. -/
theorem IsFiniteLevelQuotient.comp_iso {ρ : HeckeAction Γ f} {H : Subgroup Γ} {Q : Scheme.{u}}
    {π : M ⟶ Q} (h : IsFiniteLevelQuotient ρ H π) {Q' : Scheme.{u}} (e : Q ≅ Q') :
    IsFiniteLevelQuotient ρ H (π ≫ e.hom) where
  invariant γ hγ := by rw [← Category.assoc, h.invariant γ hγ]
  universal T g hg := by
    obtain ⟨c, hc, hu⟩ := h.universal g hg
    refine ⟨e.inv ≫ c, ?_, fun d hd => ?_⟩
    · show (π ≫ e.hom) ≫ (e.inv ≫ c) = g
      rw [Category.assoc, Iso.hom_inv_id_assoc, hc]
    · have hd' : π ≫ (e.hom ≫ d) = g := by rw [← Category.assoc]; exact hd
      rw [← hu (e.hom ≫ d) hd', Iso.inv_hom_id_assoc]

end VasiuICM.FiniteLevel

namespace VasiuICM.FiniteGroupQuotient

open AlgebraicGeometry CategoryTheory VasiuICM.FiniteLevel

noncomputable section

/-! ## 1. The actual affine finite étale quotient, with no boundary -/

section Affine

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type u) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

/-- The actual quotient morphism of an actual fpqc torsor of actual finite presentation is
actually étale — the affine case of the finite étale transitions of [Va3, 3.2.3 2)] and
[GST, 8.2.3], with **no** isolated smoothness statement. -/
theorem etale_quotientProj_of_fpqc [Algebra.FinitePresentation (invariantSubalgebra O A Γ) A]
    (h : IsFpqcFreeQuotientAction O A Γ) : Etale (quotientProj O A Γ) := by
  haveI : Algebra.Etale (invariantSubalgebra O A Γ) A := etale_of_isFpqcFiniteGroupTorsor h
  rw [quotientProj, quotientRingHom]
  exact etale_specMap_of_etale

/-- **The actual finite étale quotient theorem, affine case, unconditional.**

If the actual action makes `Spec A` an actual fpqc `Γ`-torsor over `Spec A^Γ`, if `A` is an
actual finite `O`-module and if `A` is actually of finite presentation over `A^Γ`, then the
actual quotient morphism `Spec A ⟶ Spec A^Γ` is actually **finite étale**.  Compare
`finite_etale_quotientProj`, which had to assume `TorsorIsFormallySmooth`. -/
theorem finite_etale_quotientProj_of_fpqc [Module.Finite O A]
    [Algebra.FinitePresentation (invariantSubalgebra O A Γ) A]
    (h : IsFpqcFreeQuotientAction O A Γ) :
    IsFinite (quotientProj O A Γ) ∧ Etale (quotientProj O A Γ) :=
  ⟨inferInstance, etale_quotientProj_of_fpqc O A Γ h⟩

end Affine

/-! ## 2. The actual quotient in stages `Spec A ⟶ Spec A^N ⟶ Spec A^Γ` -/

section Stages

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type u) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]
variable (N : Subgroup Γ) [N.Normal]

/-- **The actual finite-level transition is an actual quotient by the actual finite deck group,
against all scheme targets.**

Reusing the actual quotient-in-stages isomorphism `A^Γ ≅ (A^N)^{Γ/N}` of
`FiniteGroupQuotientTransition.lean`, the actual transition `Spec A^N ⟶ Spec A^Γ` carries the
actual **full** Scheme-4 universal property as soon as the actual deck action is an actual fpqc
torsor. -/
theorem isFiniteLevelQuotient_transitionMap_of_fpqc [Finite (Γ ⧸ N)]
    (h : IsFpqcFreeQuotientAction O (subgroupInvariants O A Γ N) (Γ ⧸ N)) :
    IsFiniteLevelQuotient (specAction O (subgroupInvariants O A Γ N) (Γ ⧸ N)) ⊤
      (transitionMap O A Γ N) := by
  rw [transitionMap_eq]
  exact (isFiniteLevelQuotient_quotientProj_of_fpqc h).comp_iso (deckQuotientIso O A Γ N)

/-- **The actual étale transition of [Va3, 3.2.3 2)] and [GST, 8.2.3], affine case, with no
boundary**: if the actual deck group `Γ/N` acts on `A^N` as an actual fpqc torsor, the actual
transition morphism `Spec A^N ⟶ Spec A^Γ` is actually étale. -/
theorem etale_transitionMap_of_fpqc [Finite (Γ ⧸ N)]
    [Algebra.FinitePresentation
      (invariantSubalgebra O (subgroupInvariants O A Γ N) (Γ ⧸ N))
      (subgroupInvariants O A Γ N)]
    (h : IsFpqcFreeQuotientAction O (subgroupInvariants O A Γ N) (Γ ⧸ N)) :
    Etale (transitionMap O A Γ N) := by
  rw [transitionMap_eq]
  haveI : Etale (quotientProj O (subgroupInvariants O A Γ N) (Γ ⧸ N)) :=
    etale_quotientProj_of_fpqc O (subgroupInvariants O A Γ N) (Γ ⧸ N) h
  infer_instance

/-- **The actual two-stage finite étale tower.**

Given actual fpqc torsor data at both stages, both actual morphisms

  `Spec A ⟶ Spec A^N` and `Spec A^N ⟶ Spec A^Γ`

are actually finite and actually étale, and they actually compose to the actual full quotient
morphism `Spec A ⟶ Spec A^Γ` (`quotientProj_transitionMap`).  This is the affine form of
[Va3, 3.4.5]: `𝓜 → 𝓜/H̃₀ → 𝓜/H₀`. -/
theorem finite_etale_stages_of_fpqc [Finite (Γ ⧸ N)] [Module.Finite O A]
    [Module.Finite O (subgroupInvariants O A Γ N)]
    [Algebra.FinitePresentation (invariantSubalgebra O A (N : Type u)) A]
    [Algebra.FinitePresentation
      (invariantSubalgebra O (subgroupInvariants O A Γ N) (Γ ⧸ N))
      (subgroupInvariants O A Γ N)]
    (h₁ : IsFpqcFreeQuotientAction O A (N : Type u))
    (h₂ : IsFpqcFreeQuotientAction O (subgroupInvariants O A Γ N) (Γ ⧸ N)) :
    (IsFinite (quotientProj O A (N : Type u)) ∧ Etale (quotientProj O A (N : Type u))) ∧
      (IsFinite (transitionMap O A Γ N) ∧ Etale (transitionMap O A Γ N)) ∧
      quotientProj O A (N : Type u) ≫ transitionMap O A Γ N = quotientProj O A Γ :=
  ⟨finite_etale_quotientProj_of_fpqc O A (N : Type u) h₁,
    ⟨inferInstance, etale_transitionMap_of_fpqc O A Γ N h₂⟩,
    quotientProj_transitionMap O A Γ N⟩

end Stages

/-! ## 3. The actual level transition `𝓜/H₂ ⟶ 𝓜/H₁` -/

section Levels

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type u) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]
variable (H₁ H₂ : Subgroup Γ) [(H₂.subgroupOf H₁).Normal]

/-- **The actual finite étale property of the actual transition `𝓜/H₂ ⟶ 𝓜/H₁` required by
[Va3, 3.2.3 2)] and [GST, 8.2.3].**

For an actual inclusion of actual levels `H₂ ≤ H₁` (with `H₂ ∩ H₁` normal in `H₁`, the shape
arranged in [Va3, 3.4.5]) and actual fpqc torsor data for the actual finite deck group
`H₁/H₂`, the actual transition morphism `Spec A^{H₂} ⟶ Spec A^{H₁}` is actually finite,
actually étale, and actually the quotient of `Spec A^{H₂}` by `H₁/H₂` against **all** scheme
targets.  Finiteness and étaleness are Mathlib's actual `IsFinite` and `Etale`. -/
theorem finite_etale_levelTransition_of_fpqc [Finite (H₁ ⧸ H₂.subgroupOf H₁)]
    [Module.Finite O (subgroupInvariants O A H₁ (H₂.subgroupOf H₁))]
    [Algebra.FinitePresentation
      (invariantSubalgebra O (subgroupInvariants O A H₁ (H₂.subgroupOf H₁))
        (H₁ ⧸ H₂.subgroupOf H₁))
      (subgroupInvariants O A H₁ (H₂.subgroupOf H₁))]
    (h : IsFpqcFreeQuotientAction O (subgroupInvariants O A H₁ (H₂.subgroupOf H₁))
      (H₁ ⧸ H₂.subgroupOf H₁)) :
    IsFinite (transitionMap O A H₁ (H₂.subgroupOf H₁)) ∧
      Etale (transitionMap O A H₁ (H₂.subgroupOf H₁)) ∧
      IsFiniteLevelQuotient
        (specAction O (subgroupInvariants O A H₁ (H₂.subgroupOf H₁))
          (H₁ ⧸ H₂.subgroupOf H₁)) ⊤ (transitionMap O A H₁ (H₂.subgroupOf H₁)) :=
  ⟨inferInstance, etale_transitionMap_of_fpqc O A H₁ (H₂.subgroupOf H₁) h,
    isFiniteLevelQuotient_transitionMap_of_fpqc O A H₁ (H₂.subgroupOf H₁) h⟩

end Levels

/-! ## 4. The actual Scheme-4 adapters -/

section Adapters

variable (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
variable (Γ : Type u) [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

/-- **The actual affine fpqc quotient, packaged as an actual Scheme-4 `FiniteLevelQuotient`** —
with no imported statement at all.  Compare `affineFiniteLevelQuotient`, which needs
`AffineQuotientIsCategoricalInSchemes`. -/
def fpqcFiniteLevelQuotient [Finite Γ] (h : IsFpqcFreeQuotientAction O A Γ) :
    FiniteLevelQuotient (specAction O A Γ) ⊤ where
  Q := quotientScheme O A Γ
  proj := quotientProj O A Γ
  isQuotient := isFiniteLevelQuotient_quotientProj_of_fpqc h

@[simp]
theorem fpqcFiniteLevelQuotient_proj [Finite Γ] (h : IsFpqcFreeQuotientAction O A Γ) :
    (fpqcFiniteLevelQuotient O A Γ h).proj = quotientProj O A Γ := rfl

/-- The actual structure morphism of the actual packaged fpqc quotient is the actual
constructed one over `Spec O`. -/
theorem fpqcFiniteLevelQuotient_structMor [Finite Γ] (h : IsFpqcFreeQuotientAction O A Γ) :
    (fpqcFiniteLevelQuotient O A Γ h).structMor = quotientStructMap O A Γ := by
  refine (fpqcFiniteLevelQuotient O A Γ h).isQuotient.hom_ext ?_
  rw [FiniteLevelQuotient.proj_structMor]
  exact (quotientProj_structMap O A Γ).symm

/-- **The actual Scheme-4 output of the actual source data**: from actual fpqc torsor data
alone one gets the actual `FiniteLevelQuotient` carrier together with the actual finiteness and
the actual étaleness of its actual projection. -/
theorem fpqcFiniteLevelQuotient_finite_etale [Finite Γ] [Module.Finite O A]
    [Algebra.FinitePresentation (invariantSubalgebra O A Γ) A]
    (h : IsFpqcFreeQuotientAction O A Γ) :
    IsFinite (fpqcFiniteLevelQuotient O A Γ h).proj ∧
      Etale (fpqcFiniteLevelQuotient O A Γ h).proj :=
  finite_etale_quotientProj_of_fpqc O A Γ h

variable (N : Subgroup Γ) [N.Normal]

/-- **The actual finite-level transition, packaged as an actual Scheme-4
`FiniteLevelQuotient`** for the actual finite deck group — with no imported statement. -/
def fpqcTransitionFiniteLevelQuotient [Finite (Γ ⧸ N)]
    (h : IsFpqcFreeQuotientAction O (subgroupInvariants O A Γ N) (Γ ⧸ N)) :
    FiniteLevelQuotient (specAction O (subgroupInvariants O A Γ N) (Γ ⧸ N)) ⊤ where
  Q := quotientScheme O A Γ
  proj := transitionMap O A Γ N
  isQuotient := isFiniteLevelQuotient_transitionMap_of_fpqc O A Γ N h

@[simp]
theorem fpqcTransitionFiniteLevelQuotient_proj [Finite (Γ ⧸ N)]
    (h : IsFpqcFreeQuotientAction O (subgroupInvariants O A Γ N) (Γ ⧸ N)) :
    (fpqcTransitionFiniteLevelQuotient O A Γ N h).proj = transitionMap O A Γ N := rfl

end Adapters

end

end VasiuICM.FiniteGroupQuotient
