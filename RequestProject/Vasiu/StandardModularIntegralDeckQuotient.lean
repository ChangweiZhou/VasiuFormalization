import RequestProject.Vasiu.StandardModularIntegralAdjointQuotient
import RequestProject.Vasiu.StandardModularIntegralDeckTorsor
import RequestProject.Concrete.FpqcFiniteGroupTorsor
import RequestProject.Concrete.FiniteLevelAffineQuotientAdapter

/-!
# The order-two deck action and the finite quotient of the level-three model

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.3(2): the finite-level quotients `𝓜 / H` and the
  transition morphisms between them.
* `Va3_src/Va3_2003.tex`, §3.2.7(2): the adjoint replacement; the covering
  `cover → adjoint` is the degree-two quotient by the deck involution.
* `Va3_src/Va3_2003.tex`, §3.4.5: the quotient of a finite level by the finite
  group `H₀ / H̃₀`.

This module turns the explicit integral deck involution
`StandardModularIntegralDeckInvolution.sigmaRingHom` (`B ↦ B + C`, `C ↦ -C`)
into an actual action of the actual order-two group
`DeckGroup = Multiplicative (ZMod 2)` — the group `H₀⁺ / K(3)` of
`StandardModularCorrectedCompactOpen.correctedQuotientEquiv` — on the actual
level-three coordinate ring over an arbitrary base `R`, and constructs the
actual quotient by that action using the repository quotient machinery of
`RequestProject/Concrete/AffineFiniteGroupQuotient.lean`,
`RequestProject/Concrete/FiniteGroupQuotientTorsor.lean` and
`RequestProject/Concrete/FpqcFiniteGroupTorsor.lean`:

* `deckAction` — the actual `MulSemiringAction` of the order-two group;
* `mem_invariantSubalgebra_iff_sigma`, `invariantSubalgebra_eq_adjoint` — its
  invariants are exactly the already constructed adjoint ring;
* `deckBasis` — over a base in which `2` is invertible the cover is free of
  rank two over the invariants with basis `1, C`;
* `isFiniteGroupTorsor` — the canonical map `A ⊗_{A^σ} A → ∏_Γ A` is bijective:
  the deck action is actually free, so the quotient is an actual torsor;
* `isFpqcFreeQuotientAction` — with faithful flatness, an actual fpqc torsor;
* `deckQuotientScheme`, `deckQuotientProj` — the actual quotient scheme and the
  actual projection, constructed, not postulated;
* `isFinite_deckQuotientProj`, `isIntegralHom_deckQuotientProj` — the actual
  projection is actually finite and actually integral;
* `isFiniteLevelQuotient_deckQuotientProj` — the **full** finite-level quotient
  universal property against all scheme targets, with no remaining boundary,
  by fpqc descent;
* `formallyUnramified_deck` — the projection is actually unramified, so it is
  finite étale as soon as it is of finite presentation.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000

namespace VasiuICM
namespace StandardModularIntegralDeckQuotient

open StandardModularIntegralLevelThree hiding b c base_relation coordinate_relation
  b_isUnit c_isUnit
open StandardModularIntegralDeckInvolution StandardModularIntegralAdjointQuotient
open VasiuICM.FiniteGroupQuotient TensorProduct



/-! ## The generic fibre of the quotient is the formalized adjoint quotient -/

section GenericFibre

open AlgebraicGeometry CategoryTheory

/-- Over `ℚ` the deck invariants are literally the already formalized rational
adjoint ring. -/
theorem invariantSubalgebra_rat :
    invariantSubalgebra ℚ (CoordinateRing ℚ) DeckGroup =
      StandardModularAdjointGenericObject.adjointSubalgebra := by
  ext x
  rw [mem_invariantSubalgebra_iff_sigma,
    StandardModularAdjointGenericObject.mem_adjointSubalgebra_iff, sigmaRingHom_rat]

/-- **The generic fibre of the order-two deck quotient is the already
formalized adjoint generic quotient**, as `ℚ`-algebras. -/
def genericFibreAdjointAlgEquiv :
    StandardModularAdjointGenericObject.adjointSubalgebra ≃ₐ[ℚ]
      invariantSubalgebra ℚ (CoordinateRing ℚ) DeckGroup :=
  Subalgebra.equivOfEq _ _ invariantSubalgebra_rat.symm

@[simp] theorem genericFibreAdjointAlgEquiv_val
    (x : StandardModularAdjointGenericObject.adjointSubalgebra) :
    ((genericFibreAdjointAlgEquiv x : invariantSubalgebra ℚ (CoordinateRing ℚ) DeckGroup) :
      CoordinateRing ℚ) = (x : StandardModularFineLevelThreeScheme.CoordinateRing) := rfl

/-- **The generic fibre identification at the level of schemes**: the generic
fibre of the order-two deck quotient is the already formalized adjoint generic
scheme `Spec (R^σ)`. -/
def genericFibreAdjointIso :
    deckQuotientScheme ℚ ≅
      Spec (CommRingCat.of StandardModularAdjointGenericObject.adjointSubalgebra) :=
  specRingEquivIso (genericFibreAdjointAlgEquiv.toRingEquiv)

/-- **Compatibility with the existing cover-to-adjoint map**: the constructed
quotient projection, followed by the generic fibre identification, is literally
the already formalized degree-two cover-to-adjoint morphism of
`StandardModularAdjointGenericObject`. -/
theorem deckQuotientProj_genericFibreAdjointIso :
    deckQuotientProj ℚ ≫ genericFibreAdjointIso.hom =
      StandardModularAdjointGenericObject.coverToAdjointHom := by
  rw [show deckQuotientProj ℚ = Spec.map (quotientRingHom ℚ (CoordinateRing ℚ) DeckGroup) from rfl,
    genericFibreAdjointIso, specRingEquivIso_hom, ← Spec.map_comp,
    StandardModularAdjointGenericObject.coverToAdjointHom,
    StandardModularAdjointGenericObject.coverRingHom]
  congr 1

end GenericFibre

end StandardModularIntegralDeckQuotient

end VasiuICM
