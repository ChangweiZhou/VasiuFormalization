import RequestProject.Conditional.VasiuProEtaleCover
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Generic geometry used by the prescribed-marking consumers

This module has no original-curve or compatible-level imports. Its opaque
scheme and functor arguments keep generic geometric proofs independent of
the concrete coefficient and representing algebras.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits

namespace VasiuICM.StandardModularDistinguishedCompatible.Aux

theorem etalePullbackSnd {X Y S : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (hf : Etale f) : Etale (pullback.snd f g) :=
  MorphismProperty.pullback_snd (P := @Etale) f g hf

theorem surjectivePullbackSnd {X Y S : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (hf : Surjective f) : Surjective (pullback.snd f g) :=
  MorphismProperty.pullback_snd (P := @Surjective) f g hf

theorem affineSourceOfFinite {X S : Scheme.{u}} [IsAffine S]
    (f : X ⟶ S) (hf : IsFinite f) : IsAffine X := by
  haveI : IsFinite f := hf
  exact isAffine_of_isAffineHom f

theorem hasLimitOfAffineDiagram {J : Type u} [SmallCategory J]
    (F : J ⥤ Scheme.{u}) [∀ j, IsAffine (F.obj j)] : HasLimit F := by
  have e : F ≅ (F ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec := by
    refine NatIso.ofComponents (fun i => (F.obj i).isoSpec) ?_
    intro i j f
    exact (F.obj i).toSpecΓ_naturality (F.map f)
  haveI : HasLimit ((F ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec) :=
    ProEtale.hasLimit_spec_comp _
  exact hasLimit_of_iso e.symm

end VasiuICM.StandardModularDistinguishedCompatible.Aux

#print axioms VasiuICM.StandardModularDistinguishedCompatible.Aux.hasLimitOfAffineDiagram
