import RequestProject.Vasiu.StandardModularActualGenericBoundary
import RequestProject.Vasiu.StandardModularHeckeProduction

/-!
# Wiring the prime-to-`p` integral canonical model to the actual generic objects

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.3 1), 2): the integral canonical model is the
  **full** faithfully flat `O_(v)`-scheme `𝓜`, and the finite schemes `𝓜/H^p`
  are its compact-open quotients; the generic fibre of `𝓜/H^p` is the
  finite-level Shimura variety `Sh_{H_pH^p}(G,X)`.
* `Va3_src/Va3_2003.tex`, §3.2.7(2), (3): the adjoint and toric-part
  replacements.

`StandardModularHeckePrimeToPModel.ModularPrimeToPICM` is the corrected
prime-to-`p` object of the previous round.  It identifies its distinguished
compact-open quotient `𝓜/H^p(3)` with the integral fine level-three modular
model (`levelThreeIso`).  `StandardModularExactGenericPackage` constructs the
three actual generic Shimura schemes at the exact production indices.  This
module connects the two:

* `levelThreeQuotientGenericIso`, `levelThreeQuotientGenericIso_over` — the
  generic fibre of the compact-open quotient `𝓜/H^p(3)` **is** the actual
  Hodge-cover generic object of the package, as a scheme over the modular
  arithmetic generic base.
* `fullToCoverGenericHom` — consequently the generic fibre of the full model,
  i.e. the generic object `𝓜_K` used by the production boundary, has an actual
  morphism onto the actual cover object: the level-three degeneracy map.
* `fullToAdjointGenericHom`, `fullToTargetGenericHom` — composing with the
  package's two finite morphisms wires `𝓜_K` to the actual adjoint object and
  to the actual toric-target object as well.  All three morphisms are
  morphisms of `ℚ`-schemes over the modular arithmetic generic base.

Nothing here claims that `𝓜_K` *equals* a finite-level object; that
identification is exactly the index blindness which
`StandardModularHeckeBoundaryLevelAudit` records and which the package removes.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2000000

namespace VasiuICM
namespace StandardModularPrimeToPGenericWiring

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics
open StandardModularIntegralLevelThreeProduction StandardModularLevelThreeGenericScheme
open StandardModularExactGenericObjects StandardModularAdjointGenericObject
open StandardModularExactGenericPackage
open StandardModularHeckePrimeToPModel

variable {p : ℕ} {hp : p.Prime} (X : ModularPrimeToPICM p hp)

/-! ## The generic fibre of the level-three quotient is the cover object -/

/-- The level-three identification of the prime-to-`p` model, read as an
isomorphism of `O_(v)`-schemes from the integral fine level-three model to the
compact-open quotient `𝓜/H^p(3)`. -/
theorem levelThreeIso_symm_over :
    X.levelThreeIso.symm.hom ≫ (X.levels X.levelThree).structMor =
      (modularIntegralLevelThreeModel p hp).structureMorphism := by
  rw [← X.levelThreeIso_over, Iso.symm_hom, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp]

/-- **The generic fibre of the compact-open quotient `𝓜/H^p(3)` is the actual
Hodge-cover generic Shimura scheme.**

This is the wiring of the corrected prime-to-`p` integral canonical model to the
actual generic objects: the finite-level object of the production is the generic
fibre of a compact-open quotient of `𝓜`, not of `𝓜` itself. -/
def levelThreeQuotientGenericIso :
    ICMGeometry.genericFibre (X.levels X.levelThree).structMor ≅
      (coverGenericObject p hp).carrier :=
  ICMGeometry.genericIsoOfModelIso (genericFibreIsoFixed p hp)
    X.levelThreeIso.symm (levelThreeIso_symm_over X)

/-- The identification is one of schemes over the modular arithmetic generic
base. -/
theorem levelThreeQuotientGenericIso_over :
    (levelThreeQuotientGenericIso X).hom ≫ (coverGenericObject p hp).structureMorphism =
      ICMGeometry.genericFibreStruct (X.levels X.levelThree).structMor := by
  have hinv : X.levelThreeIso.symm.inv ≫
      (modularIntegralLevelThreeModel p hp).structureMorphism =
        (X.levels X.levelThree).structMor := by
    rw [← levelThreeIso_symm_over X, Iso.inv_hom_id_assoc]
  show ((ICMGeometry.genericFibreMapIso X.levelThreeIso.symm
      (levelThreeIso_symm_over X)).symm ≪≫ genericFibreIsoFixed p hp).hom ≫
      (coverGenericObject p hp).structureMorphism = _
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ICMGeometry.genericFibreMapIso_inv]
  rw [show (coverGenericObject p hp).structureMorphism =
      fixedGenericStructureMorphism p hp from rfl, genericFibreIsoFixed_over p hp]
  exact ICMGeometry.genericFibreMap_struct X.levelThreeIso.symm.inv hinv

/-! ## The full generic object maps to the three actual generic objects -/

/-- **The level-three degeneracy morphism on generic fibres.**

The generic object `𝓜_K` of the production boundary maps to the actual
Hodge-cover generic Shimura scheme: first by functoriality of the generic fibre
along the compact-open projection `𝓜 ⟶ 𝓜/H^p(3)`, then by the identification
above. -/
def fullToCoverGenericHom :
    X.genericObject.carrier ⟶ (coverGenericObject p hp).carrier :=
  ICMGeometry.genericFibreMap (X.levels X.levelThree).proj
      (X.levels X.levelThree).proj_structMor ≫
    (levelThreeQuotientGenericIso X).hom

/-- It is a morphism over the modular arithmetic generic base. -/
theorem fullToCoverGenericHom_over :
    fullToCoverGenericHom X ≫ (coverGenericObject p hp).structureMorphism =
      X.genericObject.structureMorphism := by
  rw [fullToCoverGenericHom, Category.assoc, levelThreeQuotientGenericIso_over X]
  exact ICMGeometry.genericFibreMap_struct _ _

/-- **The generic object of the prime-to-`p` model maps to the actual adjoint
generic Shimura scheme**, through the actual cover-to-adjoint quotient of the
package. -/
def fullToAdjointGenericHom :
    X.genericObject.carrier ⟶ (adjointGenericObject p hp).carrier :=
  fullToCoverGenericHom X ≫ coverToAdjointHom

theorem fullToAdjointGenericHom_over :
    fullToAdjointGenericHom X ≫ (adjointGenericObject p hp).structureMorphism =
      X.genericObject.structureMorphism := by
  rw [fullToAdjointGenericHom, Category.assoc, coverToAdjointHom_over p hp]
  exact fullToCoverGenericHom_over X

/-- **The generic object of the prime-to-`p` model maps to the actual
toric-target generic Shimura scheme**, through the inverse of the class-set
isomorphism.  Its existence uses the toric class-set theorem. -/
def fullToTargetGenericHom (five_le_p : 5 ≤ p) :
    X.genericObject.carrier ⟶ (targetGenericObject p hp).carrier :=
  letI := targetToCoverHom_isIso p hp five_le_p
  fullToCoverGenericHom X ≫ inv (targetToCoverHom p hp)

theorem fullToTargetGenericHom_over (five_le_p : 5 ≤ p) :
    fullToTargetGenericHom X five_le_p ≫ (targetGenericObject p hp).structureMorphism =
      X.genericObject.structureMorphism := by
  haveI := targetToCoverHom_isIso p hp five_le_p
  have hinv : inv (targetToCoverHom p hp) ≫ (targetGenericObject p hp).structureMorphism =
      (coverGenericObject p hp).structureMorphism := by
    rw [← targetToCoverHom_over p hp, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  show (fullToCoverGenericHom X ≫ inv (targetToCoverHom p hp)) ≫ _ = _
  rw [Category.assoc, hinv]
  exact fullToCoverGenericHom_over X

/-- **The package attached to the prime-to-`p` production.**  For `p ≥ 5` the
three actual generic objects and the two actual finite morphisms are those of
`exactModularGenericPackage`; the previous three declarations connect them to
the generic fibre of the corrected prime-to-`p` integral canonical model. -/
def productionPackage (five_le_p : 5 ≤ p) : ModularGenericPackage p hp :=
  exactModularGenericPackage p hp five_le_p

@[simp] theorem productionPackage_coverObject (five_le_p : 5 ≤ p) :
    (productionPackage (p := p) (hp := hp) five_le_p).coverObject = coverGenericObject p hp :=
  rfl

@[simp] theorem productionPackage_adjointObject (five_le_p : 5 ≤ p) :
    (productionPackage (p := p) (hp := hp) five_le_p).adjointObject =
      adjointGenericObject p hp := rfl

@[simp] theorem productionPackage_targetObject (five_le_p : 5 ≤ p) :
    (productionPackage (p := p) (hp := hp) five_le_p).targetObject =
      targetGenericObject p hp := rfl

end StandardModularPrimeToPGenericWiring
end VasiuICM
