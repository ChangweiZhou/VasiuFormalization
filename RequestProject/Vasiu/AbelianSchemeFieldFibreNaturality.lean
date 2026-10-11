import RequestProject.Vasiu.AbelianSchemeFieldFibreGlobalSections

/-! # Field-change compatibility of actual fibre global functions

The actual comparison between two field fibres is defined by the pullback
universal property. Its projection equation and naturality of Gamma(Spec)
show that the induced map on global sections is exactly the given field map
under the canonical scalar equivalences.

This is compatibility between field fibres, not a relative pushforward or
cohomology-and-base-change theorem over a general base.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  {K L : Type u} [Field K] [Field L]
  (s : Spec (CommRingCat.of K) ⟶ S) (φ : K →+* L)

/-- The actual comparison map from the L-fibre to the K-fibre. -/
def fieldFibreChangeMap :
    pullback A.hom (Spec.map (CommRingCat.ofHom φ) ≫ s) ⟶ pullback A.hom s :=
  pullback.lift
    (pullback.fst A.hom (Spec.map (CommRingCat.ofHom φ) ≫ s))
    (pullback.snd A.hom (Spec.map (CommRingCat.ofHom φ) ≫ s) ≫
      Spec.map (CommRingCat.ofHom φ))
    (by rw [Category.assoc]; exact pullback.condition)

@[reassoc (attr := simp)]
theorem fieldFibreChangeMap_fst :
    A.fieldFibreChangeMap s φ ≫ pullback.fst A.hom s =
      pullback.fst A.hom (Spec.map (CommRingCat.ofHom φ) ≫ s) := by
  simp only [fieldFibreChangeMap, pullback.lift_fst]

@[reassoc (attr := simp)]
theorem fieldFibreChangeMap_snd :
    A.fieldFibreChangeMap s φ ≫ pullback.snd A.hom s =
      pullback.snd A.hom (Spec.map (CommRingCat.ofHom φ) ≫ s) ≫
        Spec.map (CommRingCat.ofHom φ) := by
  simp only [fieldFibreChangeMap, pullback.lift_snd]

/-- The scalar maps commute with the actual field-fibre comparison. -/
theorem fieldFibreChangeMap_scalarMap :
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (pullback.snd A.hom s).appTop) ≫
      (A.fieldFibreChangeMap s φ).appTop =
    CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
      (pullback.snd A.hom (Spec.map (CommRingCat.ofHom φ) ≫ s)).appTop := by
  rw [Category.assoc, ← Scheme.Hom.comp_appTop, fieldFibreChangeMap_snd,
    Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]

/-- A constant on the K-fibre pulls back to its image under the given field map. -/
theorem fieldFibreChangeMap_appTop_apply (k : K) :
    (A.fieldFibreChangeMap s φ).appTop (A.fieldFibreGlobalSectionsRingEquiv s k) =
      A.fieldFibreGlobalSectionsRingEquiv
        (Spec.map (CommRingCat.ofHom φ) ≫ s) (φ k) := by
  exact ConcreteCategory.congr_hom (A.fieldFibreChangeMap_scalarMap s φ) k

/-- Under the canonical identifications with K and L, the map on every
actual global section is precisely the supplied field homomorphism. -/
theorem fieldFibreChangeMap_appTop_coordinates (g : Γ(pullback A.hom s, ⊤)) :
    (A.fieldFibreGlobalSectionsRingEquiv
      (Spec.map (CommRingCat.ofHom φ) ≫ s)).symm
        ((A.fieldFibreChangeMap s φ).appTop g) =
      φ ((A.fieldFibreGlobalSectionsRingEquiv s).symm g) := by
  obtain ⟨k, rfl⟩ := (A.fieldFibreGlobalSectionsRingEquiv s).surjective g
  rw [A.fieldFibreChangeMap_appTop_apply s φ,
    RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.fieldFibreChangeMap
#print axioms VasiuICM.AbelianSchemeCore.fieldFibreChangeMap_scalarMap
#print axioms VasiuICM.AbelianSchemeCore.fieldFibreChangeMap_appTop_apply
#print axioms VasiuICM.AbelianSchemeCore.fieldFibreChangeMap_appTop_coordinates
