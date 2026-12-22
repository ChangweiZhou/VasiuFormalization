import RequestProject.Vasiu.StandardModularHeckePrimeToPModel
import RequestProject.Vasiu.StandardModularExactGenericPackage

/-!
# Hostile regressions for the modular generic reconstruction

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(2), (3): the adjoint and toric-part
  replacements, whose generic objects the modular production consumes.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3 and
  `Vasiu_integral_models_streamlined.tex`, §8.1.

These regressions guard the reconstruction carried out in
`StandardModularExactGenericObjects`, `StandardModularAdjointGenericObject` and
`StandardModularExactGenericPackage` against the two ways in which it could
silently degenerate back into the index-blind interpretation audited in
`StandardModularHeckeBoundaryLevelAudit`.

* `codiagonal`, `codiagonal_isIso_of_unique`, `codiagonal_not_isIso_of_two` —
  the class-set decomposition of the toric target is an isomorphism onto the
  Hodge cover **exactly** because the class set is a singleton: over an index
  type with two distinct elements the same codiagonal morphism is *not* an
  isomorphism, as soon as the cover has two distinct endomorphisms.
* `deckSchemeAut_ne_id`, `twoCopies_of_cover_not_isIso` — the Hodge-cover object
  does have two distinct endomorphisms (the identity and the deck involution),
  so the previous item applies to it: the proved isomorphism
  `targetToCoverHom_isIso` cannot be a formal consequence of the shape of the
  construction, it consumes the class-set theorem
  `ℚ^× \ 𝔸_f^× / H^{tor} = {1}`.
* `reflexData_agree`, `cover_adjoint_not_identified` — equality of reflex fields
  and of reflex primes does **not** identify the generic Shimura varieties: the
  cover and adjoint production indices share both, yet no generic object can
  serve at both indices compatibly with the actual quotient morphism.
* `heckeBoundary_is_index_blind`, `package_is_not_index_blind` — the old
  boundary collapses the three indices, while the package does not.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2000000

namespace VasiuICM
namespace StandardModularGenericReconstructionRegressions

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics
open StandardModularExactGenericObjects StandardModularAdjointGenericObject
open StandardModularExactGenericPackage StandardModularDeckInvolution
open StandardModularFineLevelThreeScheme

/-! ## The class-set input of the toric comparison is load-bearing -/

/-- The codiagonal morphism of an `S`-indexed family of copies of one scheme.
For `S` the toric class set and the Hodge-cover scheme this is exactly
`StandardModularExactGenericObjects.targetToCoverHom`. -/
def codiagonal (S : Type) (W : Scheme.{0}) : (∐ fun _ : S => W) ⟶ W :=
  Sigma.desc fun _ => 𝟙 W

/-- **If the index set is a singleton the codiagonal is an isomorphism.**  This
is the positive half of the toric comparison, isolated from the modular
context. -/
theorem codiagonal_isIso_of_unique (S : Type) (W : Scheme.{0}) (hS : Unique S) :
    IsIso (codiagonal S W) := by
  letI := hS
  refine ⟨Sigma.ι (fun _ : S => W) default, ?_, ?_⟩
  · apply Sigma.hom_ext
    intro i
    have hi : i = default := Subsingleton.elim _ _
    subst hi
    simp [codiagonal]
  · simp [codiagonal]

/-- **If the index set has two distinct elements the codiagonal is not an
isomorphism**, provided the scheme has two distinct endomorphisms.

Hence the toric-target-to-cover comparison is an isomorphism only because of the
class-set computation; nothing about the shape of the construction forces it. -/
theorem codiagonal_not_isIso_of_two {S : Type} {W : Scheme.{0}} {i₀ i₁ : S}
    (hne : i₀ ≠ i₁) {f g : W ⟶ W} (hfg : f ≠ g) :
    ¬ IsIso (codiagonal S W) := by
  classical
  intro hiso
  apply hfg
  set d : (∐ fun _ : S => W) ⟶ W := codiagonal S W with hd
  set u : (∐ fun _ : S => W) ⟶ W := Sigma.desc (Function.update (fun _ : S => g) i₀ f) with hu
  have key : ∀ i : S, Sigma.ι (fun _ : S => W) i ≫ u = inv d ≫ u := by
    intro i
    have h1 : Sigma.ι (fun _ : S => W) i ≫ d = 𝟙 W := by simp [hd, codiagonal]
    calc Sigma.ι (fun _ : S => W) i ≫ u
        = (Sigma.ι (fun _ : S => W) i ≫ d) ≫ inv d ≫ u := by
          rw [Category.assoc, IsIso.hom_inv_id_assoc]
      _ = inv d ≫ u := by rw [h1, Category.id_comp]
  have h0 := key i₀
  have h1 := key i₁
  rw [hu] at h0 h1
  simp only [colimit.ι_desc, Cofan.mk_ι_app] at h0 h1
  rw [Function.update_self] at h0
  rw [Function.update_of_ne (Ne.symm hne)] at h1
  exact h0.trans h1.symm

variable (p : ℕ) (hp : p.Prime)

/-- The toric-target-to-cover morphism *is* the codiagonal of the class-set
family. -/
theorem targetToCoverHom_eq_codiagonal :
    targetToCoverHom p hp = codiagonal (ToricClassSet p hp) (coverGenericObject p hp).carrier :=
  rfl

/-- **The deck involution is not the identity** on the Hodge-cover scheme, so
the cover has two distinct endomorphisms. -/
theorem deckSchemeAut_ne_id :
    deckSchemeAut ≠ 𝟙 (Spec (CommRingCat.of CoordinateRing)) := by
  intro h
  rw [deckSchemeAut, ← Spec.map_id] at h
  have hring := Spec.map_inj.mp h
  exact sigmaRingHom_ne_id (congrArg CommRingCat.Hom.hom hring)

/-- **With a two-element class set the toric comparison would fail.**

The codiagonal of two copies of the actual Hodge-cover scheme is not an
isomorphism.  Together with `targetToCoverHom_eq_codiagonal` this shows that
`targetToCoverHom_isIso` is a consequence of the singleton theorem for
`ℚ^× \ 𝔸_f^× / H^{tor}` and not of a definitional identification of the toric
target with the cover. -/
theorem twoCopies_of_cover_not_isIso :
    ¬ IsIso (codiagonal Bool (coverGenericObject p hp).carrier) :=
  codiagonal_not_isIso_of_two (i₀ := false) (i₁ := true) (by decide)
    (f := 𝟙 _) (g := deckSchemeAut) fun h => deckSchemeAut_ne_id h.symm

/-! ## Reflex data do not determine the generic Shimura variety -/

open StandardModularExactGenericIndices in
/-- The cover and adjoint production indices carry the same reflex field and the
same reflex prime record. -/
theorem reflexData_agree (five_le_p : 5 ≤ p) :
    boundary.reflexField (coverIndex p hp five_le_p).datum =
        boundary.reflexField (adjointIndex p hp five_le_p).datum ∧
      (coverIndex p hp five_le_p).reflexPrime =
        (adjointIndex p hp five_le_p).reflexPrime :=
  ⟨rfl, rfl⟩

/-- **Equality of reflex fields and primes does not imply equality of the
generic Shimura varieties.**

Although the cover and adjoint production indices have the same reflex field and
the same reflex prime, no generic object `V` can be identified with both the
actual cover object and the actual adjoint object compatibly with the actual
cover-to-adjoint quotient morphism: that morphism is not an isomorphism. -/
theorem cover_adjoint_not_identified
    (V : GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp))
    (eCover : V.carrier ≅ (coverGenericObject p hp).carrier)
    (eAdjoint : V.carrier ≅ (adjointGenericObject p hp).carrier)
    (hcompat : eCover.inv ≫ eAdjoint.hom = coverToAdjointHom) (five_le_p : 5 ≤ p) : False :=
  (exactModularGenericPackage p hp five_le_p).no_common_carrier_for_cover_and_adjoint
    V eCover eAdjoint hcompat

/-! ## The old boundary is index blind, the package is not -/

open StandardModularHeckePrimeToPModel StandardModularHeckeBoundaryLevelAudit in
/-- **Regression: the old boundary of the prime-to-`p` production is index
blind** — it attaches one and the same generic object to the Hodge-cover and to
the toric-target index.  Retained so that a future change which silently
reintroduces such an assignment is visible. -/
theorem heckeBoundary_is_index_blind (X : ModularPrimeToPICM p hp) (five_le_p : 5 ≤ p) :
    X.heckeBoundary.genericShimuraVariety
        ModularCurveShimura.rationalGroup
        (coverProductionLevel (p := p) (hp := hp) five_le_p)
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) =
      X.heckeBoundary.genericShimuraVariety
        ModularCurveToricTarget.group
        (targetProductionLevel (p := p) (hp := hp) five_le_p)
        (.target) (boundary.reflexField (.adjoint)) (basePrime p hp) :=
  (targetObject_eq_coverObject X five_le_p).symm

/-- **Regression: the actual package is not index blind.**  Its cover and
adjoint objects are related by a morphism which is not an isomorphism, so they
cannot be one object presented twice. -/
theorem package_is_not_index_blind (five_le_p : 5 ≤ p) :
    ¬ IsIso (exactModularGenericPackage p hp five_le_p).coverToAdjoint :=
  (exactModularGenericPackage p hp five_le_p).coverToAdjoint_not_isIso

/-- **Regression: the toric-target-to-cover morphism of the package is an
isomorphism.**  Its proof is `targetToCoverHom_isIso`, which factors through the
class-set theorem, not through any definitional equality of the two indices. -/
theorem package_targetToCover_isIso (five_le_p : 5 ≤ p) :
    IsIso (exactModularGenericPackage p hp five_le_p).targetToCover :=
  (exactModularGenericPackage p hp five_le_p).targetToCover_isIso

end StandardModularGenericReconstructionRegressions
end VasiuICM
