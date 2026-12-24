import RequestProject.Crystalline.FiniteEtaleAlgebraGeometricCardinality
import RequestProject.Crystalline.AnthropicRelativeGroupLawBridge
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Geometric algebra points and actual affine scheme sections

The comparison uses the ordinary fully faithful Spec functor and preserves
its original structure map. Together with the finite étale algebra theorem,
it reads algebra rank as the number of actual scheme sections.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace VasiuICM

variable (K C : Type u) [Field K] [CommRing C] [Algebra K C]

/-- A geometric algebra point is a section of its original affine structure map. -/
def algebraPointToSchemeSection (φ : C →ₐ[K] K) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (Spec.map (CommRingCat.ofHom (algebraMap K C))) :=
  ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), by
    rw [← Spec.map_comp]
    have he : φ.toRingHom.comp (algebraMap K C) = RingHom.id K := by
      ext a
      exact φ.commutes a
    change Spec.map (CommRingCat.ofHom (φ.toRingHom.comp (algebraMap K C))) = _
    rw [he]
    exact Spec.map_id _⟩

theorem algebraPointToSchemeSection_bijective :
    Function.Bijective (algebraPointToSchemeSection K C) := by
  constructor
  · intro φ ψ h
    have he := Spec.map_injective (congrArg Subtype.val h)
    exact AlgHom.ext fun c => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) c
  · intro q
    let ψ₀ := (Spec.preimage q.1).hom
    have hmap : Spec.map (CommRingCat.ofHom ψ₀) = q.1 := Spec.map_preimage q.1
    have hbase : ψ₀.comp (algebraMap K C) = RingHom.id K := by
      have he : CommRingCat.ofHom (ψ₀.comp (algebraMap K C)) =
          CommRingCat.ofHom (RingHom.id K) := by
        apply Spec.map_injective
        change Spec.map (CommRingCat.ofHom (ψ₀.comp (algebraMap K C))) =
          Spec.map (𝟙 (CommRingCat.of K))
        rw [Spec.map_id]
        rw [show CommRingCat.ofHom (ψ₀.comp (algebraMap K C)) =
          CommRingCat.ofHom (algebraMap K C) ≫ CommRingCat.ofHom ψ₀ from rfl,
          Spec.map_comp, hmap]
        exact q.2
      exact congrArg CommRingCat.Hom.hom he
    let ψ : C →ₐ[K] K :=
      { toRingHom := ψ₀
        commutes' := fun a => by
          change ψ₀ (algebraMap K C a) = a
          exact DFunLike.congr_fun hbase a }
    refine ⟨ψ, ?_⟩
    apply Subtype.ext
    exact hmap

/-- This equivalence includes all actual sections, with no splitness premise. -/
def algebraPointSchemeSectionEquiv :
    (C →ₐ[K] K) ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (Spec.map (CommRingCat.ofHom (algebraMap K C))) :=
  Equiv.ofBijective _ (algebraPointToSchemeSection_bijective K C)

/-- The rank of a finite étale field algebra is the cardinality of the
actual scheme sections of its structure morphism. -/
theorem finiteEtale_finrank_eq_card_schemeSections
    [IsAlgClosed K] [Module.Finite K C] [Algebra.Etale K C] :
    Module.finrank K C = Nat.card (SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (Spec.map (CommRingCat.ofHom (algebraMap K C)))) := by
  rw [finiteEtale_finrank_eq_card_algHom K C]
  exact Nat.card_congr (algebraPointSchemeSectionEquiv K C)

end VasiuICM
