import RequestProject.Crystalline.SplitVectorExtensionsPushout

/-!
# Flatness is fppf local on the source (Stacks 02VL), proved

Informal source references.

* Stacks project, Tag 02VL: *the property "flat" is fppf local on the source*.
* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I; W. Messing, LNM 264, Ch. I: the contracted-product
  construction of the pushout of a vector extension, which is where the descent
  fact is consumed in this project.

## What this file does (round M-CRYS 6K)

Rounds 6E–6H-2 carried

```text
FlatIsFppfLocalOnSource :
  ∀ (c : P ⟶ Q) (g : Q ⟶ T), Flat c → Surjective c → LocallyOfFinitePresentation c →
    Flat (c ≫ g) → Flat g
```

as an explicit named hypothesis, because the pinned Mathlib does not provide it.
This file **proves** it — in fact in the stronger form in which the local finite
presentation of the cover is not needed:

```text
AlgebraicGeometry.Flat.of_comp_of_surjective :
  Flat c → Surjective c → Flat (c ≫ g) → Flat g
```

The argument is stalkwise.  For `x : Q` choose `y : P` above it; the stalk map of
`c` at `y` is a flat local homomorphism of local rings, hence *faithfully* flat
(`Module.FaithfullyFlat.of_flat_of_isLocalHom`), and the stalk map of `c ≫ g` at
`y` is flat.  So everything reduces to the algebraic descent statement proved
here as `Module.Flat.of_faithfullyFlat_scalarTower`:

```text
R → B → C,  C faithfully flat over B,  C flat over R  ⟹  B flat over R,
```

which follows from the injectivity criterion for flatness: an injective
`R`-linear map `f` stays injective after `B ⊗ -` because it does after
`C ⊗_B (B ⊗_R -) ≅ C ⊗_R -`, and a faithfully flat `B`-module reflects
injectivity.

Round 6K restated the three split-locus theorems of round 6H-2 with the
Stacks 02VL hypothesis discharged, leaving Stacks 02VM (local finite presentation
is fppf local on the source).  Round 6L then removed *both* descent facts from
the split locus altogether, so those three corollaries became duplicates and were
deleted; see the note at the end of this file.  Stacks 02VL is still consumed, in
the general (non-split) formulation
`Va3.Dieudonne.Messing.ContractedProductQuotient.Inputs.of_fppfLocalOnSource`.

## Main declarations

* `Module.Flat.of_faithfullyFlat_scalarTower` — the algebraic descent lemma.
* `RingHom.Flat.of_comp_of_faithfullyFlat` — its ring-homomorphism form.
* `AlgebraicGeometry.Flat.of_comp_of_surjective` — the scheme-theoretic form.
* `Va3.Dieudonne.Messing.flatIsFppfLocalOnSource` — Stacks 02VL, proved.
The three split-locus corollaries of round 6K were deleted in round 6L, which
removed both descent hypotheses from the split-locus theorems themselves; see the
note at the end of this file.

No `sorry`, no new axiom.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM TensorProduct

noncomputable section

/-! ## 1. Descent of flatness along a faithfully flat tower -/

namespace Module.Flat

/-- **Descent of flatness along a faithfully flat tower.**

If `C` is a faithfully flat `B`-algebra and `C` is flat over `R`, then `B` is
flat over `R`.  (The classical statement behind Stacks 02VL; here in module
form.)

Proof: for an injective `R`-linear map `f`, the map `C ⊗_B (B ⊗_R f)` is
identified with `C ⊗_R f` by `cancelBaseChange`, and the latter is injective
because `C` is `R`-flat; a faithfully flat `B`-module reflects injectivity, so
`B ⊗_R f` is injective. -/
theorem of_faithfullyFlat_scalarTower (R B C : Type u) [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
    [Module.FaithfullyFlat B C] [Module.Flat R C] : Module.Flat R B := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ f hf
  have hC : Function.Injective (f.baseChange C) := by
    simpa [LinearMap.baseChange_eq_ltensor] using!
      Module.Flat.lTensor_preserves_injective_linearMap (M := C) f hf
  have hB : Function.Injective (f.baseChange B) := by
    rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective B C]
    have key : LinearMap.lTensor C (f.baseChange B) =
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R B C C P).symm.toLinearMap ∘ₗ
          (f.baseChange C) ∘ₗ
          (TensorProduct.AlgebraTensorModule.cancelBaseChange R B C C N).toLinearMap := by
      ext n
      simp
    rw [key]
    simp only [LinearMap.coe_restrictScalars, LinearMap.coe_comp, LinearEquiv.coe_coe]
    exact (LinearEquiv.injective _).comp (hC.comp (LinearEquiv.injective _))
  simpa [LinearMap.baseChange_eq_ltensor] using! hB

end Module.Flat

namespace RingHom.Flat

/-- **Descent of flatness along a faithfully flat ring homomorphism**: if
`g : B → C` is faithfully flat and `g ∘ f : R → C` is flat, then `f : R → B` is
flat. -/
theorem of_comp_of_faithfullyFlat {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
    (f : R →+* B) (g : B →+* C) (hg : g.FaithfullyFlat) (hfg : (g.comp f).Flat) : f.Flat := by
  algebraize [f, g, g.comp f]
  have : Module.FaithfullyFlat B C := hg
  have : Module.Flat R C := hfg
  exact Module.Flat.of_faithfullyFlat_scalarTower R B C

end RingHom.Flat

/-! ## 2. The scheme-theoretic statement (Stacks 02VL) -/

namespace AlgebraicGeometry
namespace Flat

/-- **Flatness is fppf — indeed fpqc — local on the source** (Stacks 02VL).

If `c : P ⟶ Q` is flat and surjective and `c ≫ g` is flat, then `g : Q ⟶ T` is
flat.  Local finite presentation of `c` is *not* needed: the proof is stalkwise,
and a flat local homomorphism of local rings is automatically faithfully flat. -/
theorem of_comp_of_surjective {P Q T : Scheme.{u}} (c : P ⟶ Q) (g : Q ⟶ T)
    [Flat c] [Surjective c] [Flat (c ≫ g)] : Flat g := by
  rw [Flat.iff_flat_stalkMap]
  intro x
  obtain ⟨y, rfl⟩ := c.surjective x
  have h2 := Flat.stalkMap (c ≫ g) y
  rw [Scheme.Hom.stalkMap_comp] at h2
  refine RingHom.Flat.of_comp_of_faithfullyFlat
    (g.stalkMap (c.base y)).hom (c.stalkMap y).hom ?_ ?_
  · algebraize [(c.stalkMap y).hom]
    have hfl : Module.Flat _ _ := Flat.stalkMap c y
    haveI : IsLocalHom (algebraMap (Q.presheaf.stalk (c.base y)) (P.presheaf.stalk y)) :=
      inferInstanceAs (IsLocalHom (c.stalkMap y).hom)
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom
  · simpa using! h2

end Flat
end AlgebraicGeometry

/-! ## 3. The project hypothesis, discharged -/

namespace Va3
namespace Dieudonne
namespace Messing

/-- **Stacks 02VL, proved**: the hypothesis `FlatIsFppfLocalOnSource` carried by
rounds 6E–6H-2 is a theorem of the pinned library after all.  (The hypothesis
also assumes the cover to be locally of finite presentation; the proof does not
use it.) -/
theorem flatIsFppfLocalOnSource : FlatIsFppfLocalOnSource.{u} := by
  intro P Q T c g hc hcs _ hcg
  haveI := hc
  haveI := hcs
  haveI := hcg
  exact Flat.of_comp_of_surjective c g

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S} {K V : LocallyFreeVectorGroup S}
  {X : VectorExtensionByGroup A K} {φ : LocallyFreeVectorGroupHom K V}

/-- **The general (non-split) auxiliary fppf inputs, with Stacks 02VL
discharged.**

For an arbitrary contracted-product quotient `D` the two properties of the
descended projection required by `ContractedProductQuotient.Inputs` follow from
local finite presentation of the quotient morphism, flatness and local finite
presentation of `V → S`, and the two fppf-local-on-source descent facts.  The
flatness one is now the theorem `flatIsFppfLocalOnSource` above, so only
Stacks 02VM remains as a hypothesis here. -/
theorem ContractedProductQuotient.Inputs.of_lfpLocalOnSource
    (D : ContractedProductQuotient X φ) (hq : LocallyOfFinitePresentation D.q.left)
    (hVflat : Flat V.toGroup.hom) (hVlfp : LocallyOfFinitePresentation V.toGroup.hom)
    (hLfp : LocallyOfFinitePresentationIsFppfLocalOnSource.{u}) : D.Inputs :=
  .of_fppfLocalOnSource D hq hVflat hVlfp flatIsFppfLocalOnSource hLfp

/-! ### The split-locus corollaries of round 6K, superseded

Round 6K restated the three split-locus theorems with the Stacks 02VL hypothesis
discharged, as

```text
contractedProductQuotients_of_split_of_lfpLocal
vectorExtensionPushoutRepresentabilityLocallyFree_of_split_of_lfpLocal
vectorExtensionPushoutRepresentability_of_split_of_lfpLocal
```

each still carrying `LocallyOfFinitePresentationIsFppfLocalOnSource`
(Stacks 02VM).  Round 6L removed the need for *both* descent facts on the split
locus — the descended projection there is the actual first projection of
`A ×_S V`, hence a base change of `V → S`
(`Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.projQ_eq` and
`…Splitting.inputs`) — so

```text
contractedProductQuotients_of_split
vectorExtensionPushoutRepresentabilityLocallyFree_of_split
vectorExtensionPushoutRepresentability_of_split
```

now assume splitness alone and the three corollaries of this file would be
verbatim duplicates carrying an unused hypothesis.  They have therefore been
deleted rather than weakened; the general theorem `flatIsFppfLocalOnSource`
above is unaffected and is still what discharges Stacks 02VL in the *general*
(non-split) formulation `ContractedProductQuotient.Inputs.of_fppfLocalOnSource`.
-/

end Messing
end Dieudonne
end Va3

end
