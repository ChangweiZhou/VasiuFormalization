import RequestProject.Crystalline.OverSchemeFppfDescent
import RequestProject.Crystalline.VectorExtensionContractedProductDescent

/-!
# The short five lemma for vector extensions (locally free category)

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I: a morphism of extensions of `A` by the *same* vector
  group `V` which induces the identity on `V` and on `A` is an isomorphism (the short
  five lemma in the category of fppf sheaves of abelian groups).
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264, Ch. I:
  `E → A` is an fppf torsor under the kernel.

## What is proved here (round M-CRYS 6F, §2)

The boundary `Va3.Dieudonne.Messing.ExtensionShortFiveLemmaLocallyFree`, introduced in
round 6D and left unproved there, is **proved** in
`Va3.Dieudonne.Messing.extensionShortFiveLemmaLocallyFree`.  Nothing is assumed: the
argument is the torsor/fpqc one requested by the brief.

Let `v : Y.E → Z.E` be a morphism of extensions of `A` by `V` over `id_V` and `id_A`.

1. Pull back along the fppf cover `Y.E ×_A Z.E → Z.E` (the base change of the fppf
   projection `Y.E → A` along `Z.proj`).
2. Over this cover both `V`-torsors are trivialised: the tautological point `y₁` of
   `Y.E` and the torsor difference `k = z − v(y₁)` computed in `Z` (the actual
   `VectorExtensionByGroup.torsorDiff` of round 6E) produce the point
   `y₂ = y₁ + i_V(k)` of `Y.E` with `v(y₂) = z`.
3. Hence the base change of `v` along the cover is an actual isomorphism: `y₂` is an
   explicit two-sided inverse, its uniqueness coming from the torsor difference in `Y`.
4. Being an isomorphism satisfies fppf descent in the pinned Mathlib
   (`AlgebraicGeometry.descendsAlong_isomorphisms_surjective_inf_flat_inf_quasicompact`
   together with the fpqc ⇒ fppf instance), so `v` itself is an isomorphism.

No affineness, no quasi-compactness and no global freeness is used, and the short five
lemma is *not* assumed anywhere: `ExtensionShortFiveLemmaLocallyFree` is now a theorem.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S} {V : LocallyFreeVectorGroup S}

/-! ## 1. The fppf cover used to trivialise both torsors -/

/-- The projection of an extension, as an fppf cover inside `Over S` (Messing LNM 264
Ch. I: `E → A` is an fppf cover).  This is exactly the fppf exactness carried by a
`MessingVectorExtension`; nothing is assumed. -/
theorem VectorExtensionByGroup.isOverCoverFppf_proj {K : LocallyFreeVectorGroup S}
    (X : VectorExtensionByGroup A K) : IsOverCoverFppf X.proj :=
  ⟨X.toMessingVectorExtension.proj_flat, X.toMessingVectorExtension.proj_surjective,
    X.toMessingVectorExtension.proj_locallyOfFinitePresentation⟩

/-! ## 2. The short five lemma -/

/-- **The short five lemma for vector extensions with a locally free kernel** (proved).

A morphism `v : Y.E → Z.E` of extensions of `A` by the same locally free vector group
`V`, inducing the identity on `V` and lying over `A`, is an isomorphism.

The proof pulls back along the fppf cover `Z.E ×_A Y.E → Z.E`, writes down the actual
inverse there using the torsor differences of `Z` and of `Y`, and descends the
conclusion with Mathlib's fppf descent of isomorphisms. -/
theorem isIso_of_isMorphismOverLF_id {Y Z : VectorExtensionByGroup A V}
    (v : Y.E.overObj ⟶ Z.E.overObj) (hv : IsMorphismOverLF V.idHom Y Z v) : IsIso v := by
  haveI := hv.isMonHom
  have hvA : v ≫ Z.proj = Y.proj := hv.over_A
  have hvK : Y.inclK ≫ v = Z.inclK := by
    have h := hv.inclK_comp
    rwa [show (V.idHom).overHom = 𝟙 V.toGroup.overObj from rfl, Category.id_comp] at h
  -- the cover `W = Z.E ×_A Y.E → Z.E`
  set c : Limits.pullback Z.proj Y.proj ⟶ Z.E.overObj := pullback.fst Z.proj Y.proj with hc
  set y₁ : Limits.pullback Z.proj Y.proj ⟶ Y.E.overObj := pullback.snd Z.proj Y.proj with hy₁
  have hcond : c ≫ Z.proj = y₁ ≫ Y.proj := pullback.condition
  -- the point of `Y.E` over the tautological point of the cover which `v` sends to `c`
  have hk : (y₁ ≫ v) ≫ Z.proj = c ≫ Z.proj := by
    rw [Category.assoc, hvA, hcond]
  set k : Limits.pullback Z.proj Y.proj ⟶ V.toGroup.overObj := Z.torsorDiff hk with hkdef
  set y₂ : Limits.pullback Z.proj Y.proj ⟶ Y.E.overObj := y₁ * (k ≫ Y.inclK) with hy₂def
  have hy₂ : y₂ ≫ v = c := by
    rw [hy₂def, MonObj.mul_comp, Category.assoc, hvK, hkdef, Z.mul_torsorDiff_comp_inclK hk]
  -- the base change of `v` along the cover is an isomorphism
  set p₁ : Limits.pullback c v ⟶ Limits.pullback Z.proj Y.proj := pullback.fst c v with hp₁
  set p₂ : Limits.pullback c v ⟶ Y.E.overObj := pullback.snd c v with hp₂
  set s : Limits.pullback Z.proj Y.proj ⟶ Limits.pullback c v :=
    pullback.lift (𝟙 _) y₂ (by rw [Category.id_comp, hy₂]) with hs
  have hsp₁ : s ≫ p₁ = 𝟙 _ := by rw [hs, hp₁, pullback.lift_fst]
  have hsp₂ : s ≫ p₂ = y₂ := by rw [hs, hp₂, pullback.lift_snd]
  have hp₁s : p₁ ≫ s = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, ← hp₁, hsp₁, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, ← hp₂, hsp₂, Category.id_comp]
      -- `p₁ ≫ y₂ = p₂`: both are points of `Y.E` over the same point of `A`, and their
      -- torsor difference in `Y` is computed by the torsor difference in `Z`
      have hpc : p₁ ≫ c = p₂ ≫ v := pullback.condition
      have hy : (p₁ ≫ y₁) ≫ Y.proj = p₂ ≫ Y.proj := by
        rw [Category.assoc, ← hcond, ← Category.assoc, hpc, Category.assoc, hvA]
      set k' : Limits.pullback c v ⟶ V.toGroup.overObj := Y.torsorDiff hy with hk'
      have hk'mul : (p₁ ≫ y₁) * (k' ≫ Y.inclK) = p₂ := Y.mul_torsorDiff_comp_inclK hy
      have hnat : p₁ ≫ k
          = Z.torsorDiff (a := p₁ ≫ (y₁ ≫ v)) (b := p₁ ≫ c)
              (by simp only [Category.assoc] at hk ⊢; rw [hk]) := by
        rw [hkdef, Z.torsorDiff_naturality p₁ hk]
      have huniq : k' = Z.torsorDiff (a := p₁ ≫ (y₁ ≫ v)) (b := p₁ ≫ c)
          (by simp only [Category.assoc] at hk ⊢; rw [hk]) := by
        refine Z.torsorDiff_unique _ k' ?_
        rw [← Category.assoc, hpc, ← hk'mul, MonObj.mul_comp]
        simp only [Category.assoc, hvK]
      have hkk' : p₁ ≫ k = k' := by rw [hnat, huniq]
      rw [hy₂def, MonObj.comp_mul, ← Category.assoc, hkk', hk'mul]
  haveI : IsIso p₁ := ⟨s, hp₁s, hsp₁⟩
  -- fppf descent of isomorphisms
  have hsq : IsPullback p₁.left p₂.left c.left v.left :=
    (IsPullback.of_hasPullback c v).map (Over.forget S)
  have hcov : IsPullback c.left y₁.left Z.proj.left Y.proj.left :=
    (IsPullback.of_hasPullback Z.proj Y.proj).map (Over.forget S)
  have hQ : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u})
      c.left := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hcov.flip
        Y.toMessingVectorExtension.proj_surjective
    · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hcov.flip
        Y.toMessingVectorExtension.proj_flat
    · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hcov.flip
        Y.toMessingVectorExtension.proj_locallyOfFinitePresentation
  have hiso : (MorphismProperty.isomorphisms Scheme.{u}) v.left :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := MorphismProperty.isomorphisms Scheme.{u})
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) hsq hQ
      (inferInstanceAs (IsIso p₁.left))
  haveI : IsIso ((Over.forget S).map v) := hiso
  exact isIso_of_reflects_iso v (Over.forget S)

/-- **The short five lemma boundary of round 6D is now a theorem.**

`ExtensionShortFiveLemmaLocallyFree A` holds for every commutative group scheme `A`
over `S`; no hypothesis whatsoever is required. -/
theorem extensionShortFiveLemmaLocallyFree (A : CommGroupSchemeOver S) :
    ExtensionShortFiveLemmaLocallyFree A :=
  fun _ _ _ v hv => isIso_of_isMorphismOverLF_id v hv

end Messing
end Dieudonne
end Va3

end
