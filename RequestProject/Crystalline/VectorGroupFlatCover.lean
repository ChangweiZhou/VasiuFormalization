import RequestProject.Crystalline.OverSchemeDescent
import RequestProject.Crystalline.LocallyFreeVectorExtensionClassification

/-!
# Locally free vector groups are affine, flat, faithfully flat covers of the base

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I: the vector group `V(M)` attached to a finite
  locally free module `M` is affine, flat and faithfully flat over the base; this
  is what makes `E ×_S V → E ×^K V` an fppf cover in the contracted-product
  construction.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264, Ch. I.

## What this file contains (round M-CRYS 6H, step 1)

The contracted-product boundary
`Va3.Dieudonne.Messing.ContractedProductQuotient`
(`RequestProject/Crystalline/VectorExtensionContractedProductDescent.lean`)
requires the quotient morphism to be an *affine faithfully flat cover*
(`VasiuICM.IsOverCover`).  Verifying this for the explicit quotient built in
`RequestProject/Crystalline/ContractedProductSplit.lean` needs the elementary
fact that the structure morphism of a (locally) free vector group is affine,
flat, surjective and locally of finite presentation.  None of these four facts
was available in the project, and `Flat (𝔸(n; S) ↘ S)` is absent from the
pinned Mathlib as well; they are all *proved* here.

## Main declarations

* `AlgebraicGeometry.AffineSpace.instFlatOverBase` — `𝔸(n; S) → S` is flat
  (proved from flatness of `ℤ[n]` over `ℤ`, by base change).
* `VasiuICM.IsVectorGroup.morphismProperty_hom`,
  `VasiuICM.IsVectorGroupLocally.morphismProperty_hom` — transfer of a
  Zariski-local-at-target morphism property from affine space to an arbitrary
  (locally) vectorial group scheme.
* `VasiuICM.IsVectorGroupLocally.isAffineHom_hom`, `.flat_hom`,
  `.surjective_hom`, `.locallyOfFinitePresentation_hom`, `.smooth_hom`.
* `Va3.Dieudonne.Messing.LocallyFreeVectorGroup.isOverCover_snd` — the
  projection `K ×_S W → W` is an actual affine faithfully flat cover of
  `Over S`, for every locally free vector group `K` and every `S`-scheme `W`.
* `Va3.Dieudonne.Messing.isOverCover_of_isIso` — an isomorphism of `Over S` is
  a cover.

No `sorry`, no new axiom.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.AffineSpace

/-- **Affine space is flat over its base.**

`𝔸(n; S) = S ×_{Spec ℤ} Spec ℤ[n]` and `ℤ[n]` is a free — hence flat — algebra
over `ℤ`, so the structure morphism is flat by base change.  (Mazur–Messing I:
the vector group `V(M)` is flat over the base; this is the free case.)  The
pinned Mathlib provides `IsAffineHom`, `Surjective` and
`LocallyOfFinitePresentation` for `𝔸(n; S) ↘ S` but not flatness. -/
instance instFlatOverBase (n : Type u) (S : Scheme.{u}) : Flat (𝔸(n; S) ↘ S) := by
  refine MorphismProperty.pullback_fst _ _ ?_
  have := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal (terminal.from _)
  rw [← terminal.comp_from (Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : (ULift.{u} ℤ) →+* MvPolynomial n (ULift.{u} ℤ)))),
    MorphismProperty.cancel_right_of_respectsIso (P := @Flat),
    HasRingHomProperty.Spec_iff (P := @Flat)]
  show RingHom.Flat (MvPolynomial.C : (ULift.{u} ℤ) →+* MvPolynomial n (ULift.{u} ℤ))
  rw [show (MvPolynomial.C : (ULift.{u} ℤ) →+* MvPolynomial n (ULift.{u} ℤ))
      = algebraMap (ULift.{u} ℤ) (MvPolynomial n (ULift.{u} ℤ)) from rfl,
    RingHom.flat_algebraMap_iff]
  infer_instance

/-- **Finite-rank affine space is smooth over its base.**

As for flatness above, affine space is obtained by base change from the
polynomial algebra over the terminal base.  For finite `n`, that polynomial
algebra is formally smooth and finitely presented, hence smooth. -/
instance instSmoothOverBase (n : Type u) [Finite n] (S : Scheme.{u}) :
    Smooth (𝔸(n; S) ↘ S) := by
  refine MorphismProperty.pullback_fst _ _ ?_
  have := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal (terminal.from _)
  rw [← terminal.comp_from (Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : (ULift.{u} ℤ) →+* MvPolynomial n (ULift.{u} ℤ)))),
    MorphismProperty.cancel_right_of_respectsIso (P := @Smooth),
    HasRingHomProperty.Spec_iff (P := @Smooth)]
  rw [show (MvPolynomial.C : (ULift.{u} ℤ) →+* MvPolynomial n (ULift.{u} ℤ)) =
    algebraMap (ULift.{u} ℤ) (MvPolynomial n (ULift.{u} ℤ)) from rfl]
  change RingHom.Smooth
    (algebraMap (ULift.{u} ℤ) (MvPolynomial n (ULift.{u} ℤ)))
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry.AffineSpace

namespace VasiuICM

variable {S : Scheme.{u}}

/-! ## 1. Morphism properties of the structure map of a vector group -/

/-- **Transfer of a morphism property from affine space to a vector group.**

If `P` respects isomorphisms and holds for the structure morphism of every
finite-rank affine space over `S`, then it holds for the structure morphism of
every group scheme that is a vector group in the intrinsic sense of
`VasiuICM.IsVectorGroup`. -/
theorem IsVectorGroup.morphismProperty_hom {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    {G : CommGroupSchemeOver S} (hG : IsVectorGroup G)
    (hP : ∀ n : Type u, Finite n → P (𝔸(n; S) ↘ S)) : P G.hom := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hG
  have hcomp : G.hom = e.toHom ≫ VectorGroup.proj n S := e.hom_over.symm
  rw [hcomp]
  exact (P.cancel_left_of_respectsIso e.toHom _).2 (hP n hn)

/-- **Transfer of a Zariski-local morphism property to a locally vectorial group
scheme.**

If `P` is Zariski-local at the target and holds for the structure morphism of
every finite-rank affine space over every base, then it holds for the structure
morphism of every group scheme that is *locally* a vector group
(`VasiuICM.IsVectorGroupLocally`), i.e. for the group scheme attached to a
finite locally free module (Mazur–Messing I). -/
theorem IsVectorGroupLocally.morphismProperty_hom {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtTarget P] {G : CommGroupSchemeOver S} (hG : IsVectorGroupLocally G)
    (hP : ∀ (T : Scheme.{u}) (n : Type u), Finite n → P (𝔸(n; T) ↘ T)) : P G.hom := by
  obtain ⟨𝒰, h⟩ := hG
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := P) (f := G.hom) 𝒰]
  intro i
  exact (h i).morphismProperty_hom fun n hn => hP _ n hn

/-- The structure morphism of a locally vectorial group scheme is affine. -/
theorem IsVectorGroupLocally.isAffineHom_hom {G : CommGroupSchemeOver S}
    (hG : IsVectorGroupLocally G) : IsAffineHom G.hom :=
  hG.morphismProperty_hom fun _ _ _ => inferInstance

/-- The structure morphism of a locally vectorial group scheme is flat. -/
theorem IsVectorGroupLocally.flat_hom {G : CommGroupSchemeOver S}
    (hG : IsVectorGroupLocally G) : Flat G.hom :=
  hG.morphismProperty_hom fun _ _ _ => inferInstance

/-- The structure morphism of a locally vectorial group scheme is surjective:
a vector group is faithfully flat over the base. -/
theorem IsVectorGroupLocally.surjective_hom {G : CommGroupSchemeOver S}
    (hG : IsVectorGroupLocally G) : Surjective G.hom :=
  hG.morphismProperty_hom fun _ _ _ => inferInstance

/-- The structure morphism of a locally vectorial group scheme is locally of
finite presentation, so a vector group is an fppf — not merely fpqc — cover of
the base. -/
theorem IsVectorGroupLocally.locallyOfFinitePresentation_hom {G : CommGroupSchemeOver S}
    (hG : IsVectorGroupLocally G) : LocallyOfFinitePresentation G.hom :=
  hG.morphismProperty_hom fun _ _ hn => by
    haveI := hn; infer_instance

/-- **A finite locally free vector group is smooth over its base.**

Smoothness is Zariski-local on the target, and after the defining open cover a
locally vectorial group is an affine space.  This is the source geometric fact
needed for the infinitesimal lifting step in Messing's Lie sequence; it does
not replace local freeness by the generally false global-freeness assertion. -/
theorem IsVectorGroupLocally.smooth_hom {G : CommGroupSchemeOver S}
    (hG : IsVectorGroupLocally G) : Smooth G.hom :=
  hG.morphismProperty_hom fun _ _ hn => by
    haveI := hn
    infer_instance

end VasiuICM

namespace Va3.Dieudonne.Messing

open VasiuICM

variable {S : Scheme.{u}}

namespace LocallyFreeVectorGroup

variable (K : LocallyFreeVectorGroup S)

/-- The structure morphism of a locally free vector group is affine. -/
theorem isAffineHom_hom : IsAffineHom K.toGroup.hom :=
  K.isVectorGroupLocally.isAffineHom_hom

/-- The structure morphism of a locally free vector group is flat. -/
theorem flat_hom : Flat K.toGroup.hom :=
  K.isVectorGroupLocally.flat_hom

/-- The structure morphism of a locally free vector group is surjective. -/
theorem surjective_hom : Surjective K.toGroup.hom :=
  K.isVectorGroupLocally.surjective_hom

/-- The structure morphism of a locally free vector group is locally of finite
presentation. -/
theorem locallyOfFinitePresentation_hom : LocallyOfFinitePresentation K.toGroup.hom :=
  K.isVectorGroupLocally.locallyOfFinitePresentation_hom

/-- The structure morphism of a locally free vector group is smooth. -/
theorem smooth_hom : Smooth K.toGroup.hom :=
  K.isVectorGroupLocally.smooth_hom

end LocallyFreeVectorGroup

/-- The kernel group scheme in every source-correct Messing extension is
smooth.  This is derived from its locally free vector-group certificate. -/
theorem MessingVectorExtension.ker_smooth {A : CommGroupSchemeOver S}
    (X : MessingVectorExtension A) : Smooth X.ker.hom :=
  X.ker_isVectorGroupLocally.smooth_hom

/-! ## 2. The projection `K ×_S W → W` is an affine faithfully flat cover -/

/-- An isomorphism of `Over S` is an affine faithfully flat cover. -/
theorem isOverCover_of_isIso {W Y : Over S} (f : W ⟶ Y) [IsIso f] : IsOverCover f := by
  haveI : IsIso f.left := by
    exact ⟨(inv f).left, by rw [← Over.comp_left, IsIso.hom_inv_id, Over.id_left],
      by rw [← Over.comp_left, IsIso.inv_hom_id, Over.id_left]⟩
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- **The projection `K ×_S W → W` is an actual affine faithfully flat cover.**

This is the geometric input that makes the contracted product an fppf quotient:
a locally free vector group is an affine faithfully flat group scheme over the
base, hence so is any of its base changes. -/
theorem LocallyFreeVectorGroup.isOverCover_snd (K : LocallyFreeVectorGroup S) (W : Over S) :
    IsOverCover (snd K.toGroup.overObj W) := by
  have hleft : (snd K.toGroup.overObj W).left
      = pullback.snd K.toGroup.overObj.hom W.hom := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [hleft]
  · exact MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ K.isAffineHom_hom
  · exact MorphismProperty.pullback_snd (P := @Flat) _ _ K.flat_hom
  · exact MorphismProperty.pullback_snd (P := @Surjective) _ _ K.surjective_hom

/-- The projection `K ×_S W → W` is locally of finite presentation. -/
theorem LocallyFreeVectorGroup.locallyOfFinitePresentation_snd
    (K : LocallyFreeVectorGroup S) (W : Over S) :
    LocallyOfFinitePresentation (snd K.toGroup.overObj W).left := by
  have hleft : (snd K.toGroup.overObj W).left
      = pullback.snd K.toGroup.overObj.hom W.hom := rfl
  rw [hleft]
  exact MorphismProperty.pullback_snd (P := @LocallyOfFinitePresentation) _ _
    K.locallyOfFinitePresentation_hom

end Va3.Dieudonne.Messing

end
