/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
The affine coordinate-algebra construction is adapted from the retained
AnthropicDrinfeldBasisRepresentation proof, upstream commit
6e837e75355538c7f80bab5b956861e86c4eacc2. Modified 2026-10-09 to expose the
actual finite étale scheme's rank as its geometric section cardinality.
-/
import RequestProject.Crystalline.AffineFieldSectionCardinality
import Mathlib.AlgebraicGeometry.Morphisms.Finite

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace VasiuICM

/-- Composition with a specified isomorphism over the base preserves actual sections. -/
def schemeSectionEquivOfIso {S X Y : Scheme.{u}} (e : X ≅ Y)
    (f : X ⟶ S) (g : Y ⟶ S) (h : e.hom ≫ g = f) :
    SchemeHomOver (𝟙 S) f ≃ SchemeHomOver (𝟙 S) g where
  toFun p := ⟨p.1 ≫ e.hom, by rw [Category.assoc, h, p.2]⟩
  invFun q := ⟨q.1 ≫ e.inv, by rw [Category.assoc, ← h, ← Category.assoc e.inv,
    Iso.inv_hom_id, Category.id_comp, q.2]⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv q := by apply Subtype.ext; simp

/-- The actual cartesian square identifies sections over the new base with
sections of the original scheme over that base morphism. -/
def schemeHomOverPullbackEquiv {S S' X X' T : Scheme.{u}}
    (c : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (b : S' ⟶ S)
    (h : CategoryTheory.IsPullback c f' f b) (t : T ⟶ S') :
    SchemeHomOver t f' ≃ SchemeHomOver (t ≫ b) f where
  toFun p := ⟨p.1 ≫ c, by rw [Category.assoc, h.w, ← Category.assoc, p.2]⟩
  invFun q := ⟨h.lift q.1 t q.2, h.lift_snd _ _ _⟩
  left_inv p := by
    apply Subtype.ext
    apply h.hom_ext
    · exact h.lift_fst _ _ _
    · exact (h.lift_snd _ _ _).trans p.2.symm
  right_inv q := by
    apply Subtype.ext
    exact h.lift_fst _ _ _

variable {K : Type u} [Field K] {X : Scheme.{u}}

/-- The original global sections, with the algebra structure supplied by f. -/
def finiteSchemeCoordinateRing (f : X ⟶ Spec (CommRingCat.of K)) : Type u := Γ(X, ⊤)

instance (f : X ⟶ Spec (CommRingCat.of K)) : CommRing (finiteSchemeCoordinateRing f) :=
  inferInstanceAs (CommRing Γ(X, ⊤))

instance (f : X ⟶ Spec (CommRingCat.of K)) : Algebra K (finiteSchemeCoordinateRing f) :=
  (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).toAlgebra

instance finiteSchemeCoordinateRing_finite (f : X ⟶ Spec (CommRingCat.of K))
    [IsFinite f] : Module.Finite K (finiteSchemeCoordinateRing f) := by
  have h₁ : f.appTop.hom.Finite := f.finite_app ⊤ (isAffineOpen_top _)
  have h₂ : (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom.Finite :=
    RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).2
  exact h₁.comp h₂

/-- The canonical affine isomorphism has the original structure map. -/
theorem finiteSchemeCoordinateRing_structure (f : X ⟶ Spec (CommRingCat.of K))
    [IsAffine X] :
    Spec.map (CommRingCat.ofHom (algebraMap K (finiteSchemeCoordinateRing f))) =
      X.isoSpec.inv ≫ f := by
  change Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop) = _
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, Scheme.isoSpec_inv_naturality]

instance finiteSchemeCoordinateRing_etale (f : X ⟶ Spec (CommRingCat.of K))
    [IsAffine X] [Etale f] : Algebra.Etale K (finiteSchemeCoordinateRing f) := by
  haveI : Etale (Spec.map (CommRingCat.ofHom
      (algebraMap K (finiteSchemeCoordinateRing f)))) := by
    rw [finiteSchemeCoordinateRing_structure]
    infer_instance
  exact RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)
      (φ := CommRingCat.ofHom (algebraMap K (finiteSchemeCoordinateRing f)))).mp inferInstance)

/-- The finite étale scheme's actual coordinate rank is its geometric section count. -/
theorem finiteEtaleScheme_finrank_eq_card_sections [IsAlgClosed K]
    (f : X ⟶ Spec (CommRingCat.of K)) [IsFinite f] [Etale f] :
    Module.finrank K (finiteSchemeCoordinateRing f) =
      Nat.card (SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f) := by
  letI : IsAffine X := isAffine_of_isAffineHom f
  rw [finiteEtale_finrank_eq_card_schemeSections K (finiteSchemeCoordinateRing f)]
  exact Nat.card_congr (schemeSectionEquivOfIso X.isoSpec.symm
    (Spec.map (CommRingCat.ofHom (algebraMap K (finiteSchemeCoordinateRing f)))) f
    (finiteSchemeCoordinateRing_structure f).symm)

/-- Geometric fibre rank is the number of original scheme sections over that
geometric point; the fibre and its coordinate algebra are constructed here. -/
theorem finiteEtale_geometricFibre_rank [IsAlgClosed K]
    {S : Scheme.{u}} (f : X ⟶ S) (b : Spec (CommRingCat.of K) ⟶ S)
    [IsFinite f] [Etale f] :
    Module.finrank K (finiteSchemeCoordinateRing (CategoryTheory.Limits.pullback.snd f b)) =
      Nat.card (SchemeHomOver b f) := by
  rw [finiteEtaleScheme_finrank_eq_card_sections]
  have e := schemeHomOverPullbackEquiv
    (CategoryTheory.Limits.pullback.fst f b) (CategoryTheory.Limits.pullback.snd f b)
    f b (CategoryTheory.IsPullback.of_hasPullback f b) (𝟙 _)
  simpa only [Category.id_comp] using! Nat.card_congr e

end VasiuICM
