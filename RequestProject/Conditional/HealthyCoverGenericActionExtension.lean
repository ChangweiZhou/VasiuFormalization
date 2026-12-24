import RequestProject.Conditional.IntegralCanonicalModelGeometry
import RequestProject.Conditional.FiniteLevelIntegralModels
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Extending a generic action using a healthy quotient cover

The extension property can be tested on a healthy Galois cover even when
healthiness of the quotient has not been established.  Extend a generic
endomorphism after precomposition with the cover.  EP uniqueness proves
invariance, the categorical quotient descends the extension, and faithful
flatness of the cover proves the required generic-fibre equation.

This is the action-extension argument needed for Va3 6.2.3 without imposing
finite-type smoothness on the all-level descended component.  There is no
new assumption about descent or isomorphism invariance of the test class.
-/

noncomputable section

namespace VasiuICM.ICMGeometry

open AlgebraicGeometry CategoryTheory

universe u v w

/-- Generic-fibre functoriality is a pullback. This local proof keeps the
healthy-cover argument independent of the Shimura transfer interfaces. -/
private theorem isPullback_genericFibreMap_cover
    {O : Type} [CommRing O] {M N : Scheme.{0}}
    {fM : M ⟶ baseScheme O} {fN : N ⟶ baseScheme O}
    (v : M ⟶ N) (hv : v ≫ fN = fM) :
    IsPullback (genericFibreMap v hv) (genericFibreProj fM)
      (genericFibreProj fN) v := by
  have htarget : IsPullback (genericFibreProj fN)
      (genericFibreStruct fN) fN (genericInclusion O) :=
    IsPullback.of_hasPullback _ _
  have hsource : IsPullback (genericFibreProj fM)
      (genericFibreMap v hv ≫ genericFibreStruct fN)
      (v ≫ fN) (genericInclusion O) := by
    have h := IsPullback.of_hasPullback fM (genericInclusion O)
    rwa [genericFibreMap_struct, hv]
  exact (IsPullback.of_bot hsource
    (by rw [genericFibreMap_proj]) htarget).flip

variable {O : Type} [CommRing O]
  (T : HealthyRegularTestClass O) {M Y : Scheme.{0}}
  (f : M ⟶ baseScheme O) (fY : Y ⟶ baseScheme O)
  (hY : T.IsHealthyRegular fY) (hep : HasExtensionProperty T f)
  (π : Y ⟶ M) (hπ : π ≫ f = fY)
  {Delta : Type u} [Group Delta]
  (delta : FiniteLevel.HeckeAction Delta fY)
  (hq : FiniteLevel.IsFiniteLevelQuotient delta ⊤ π)

include hY hep hπ hq in
/-- Endomorphisms of the quotient are determined by their generic fibres:
test the equality on the healthy cover and cancel the quotient projection. -/
theorem hom_ext_of_healthyQuotient {a b : M ⟶ M}
    (ha : a ≫ f = f) (hb : b ≫ f = f)
    (hab : genericFibreMap a ha = genericFibreMap b hb) : a = b := by
  apply hq.hom_ext
  apply hep.hom_ext hY
    (by rw [Category.assoc, ha, hπ])
    (by rw [Category.assoc, hb, hπ])
  rw [genericFibreMap_comp π hπ a ha,
    genericFibreMap_comp π hπ b hb, hab]

include hY hep hπ hq in
/-- A generic endomorphism extends uniquely across a healthy, faithfully
flat categorical quotient cover.  Healthiness is required only upstairs. -/
theorem existsUnique_genericEndomorphism_of_healthyQuotient
    [Flat π] [Surjective π]
    (u : genericFibre f ⟶ genericFibre f)
    (hu : u ≫ genericFibreStruct f = genericFibreStruct f) :
    ∃! a : {a : M ⟶ M // a ≫ f = f}, genericFibreMap a.1 a.2 = u := by
  let πK := genericFibreMap π hπ
  obtain ⟨v, hv, hvg⟩ := hep.exists_extension fY hY (πK ≫ u) (by
    rw [Category.assoc, hu]
    exact genericFibreMap_struct π hπ)
  have hinv : ∀ sigma ∈ (⊤ : Subgroup Delta),
      (delta sigma).toHom ≫ v = v := by
    intro sigma hsigma
    have hs := FiniteLevel.AutOver.toHom_over (delta sigma)
    apply hep.hom_ext hY (by rw [Category.assoc, hv, hs]) hv
    rw [genericFibreMap_comp (delta sigma).toHom hs v hv, hvg]
    dsimp only [πK]
    rw [← Category.assoc, ← genericFibreMap_comp (delta sigma).toHom hs π hπ]
    exact congrArg (fun k => k ≫ u)
      (genericFibreMap_congr _ _ (hq.invariant sigma hsigma))
  let a := hq.desc v hinv
  have hpa : π ≫ a = v := hq.proj_desc v hinv
  have ha : a ≫ f = f := by
    apply hq.hom_ext
    rw [← Category.assoc, hpa, hv, hπ]
  have hag : genericFibreMap a ha = u := by
    haveI : Flat πK := MorphismProperty.of_isPullback
      (P := @Flat) (isPullback_genericFibreMap_cover π hπ).flip inferInstance
    haveI : Surjective πK := MorphismProperty.of_isPullback
      (P := @Surjective) (isPullback_genericFibreMap_cover π hπ).flip inferInstance
    haveI : Epi πK := Flat.epi_of_flat_of_surjective πK
    apply (cancel_epi πK).mp
    dsimp only [πK]
    rw [← genericFibreMap_comp π hπ a ha]
    exact (genericFibreMap_congr _ _ hpa).trans hvg
  refine ⟨⟨a, ha⟩, hag, ?_⟩
  rintro ⟨b, hb⟩ hbg
  apply Subtype.ext
  exact hom_ext_of_healthyQuotient T f fY hY hep π hπ delta hq hb ha
    (hbg.trans hag.symm)

variable [Flat π] [Surjective π]
  {Gamma : Type v} [Group Gamma]
  (rho : FiniteLevel.HeckeAction Gamma (genericFibreStruct f))

/-- Extend a generic action element by testing EP on the healthy cover and
descending the invariant extension through its categorical quotient. -/
def extendedActionMapOfHealthyQuotient (gamma : Gamma) :
    {a : M ⟶ M // a ≫ f = f} :=
  Classical.choose (existsUnique_genericEndomorphism_of_healthyQuotient
    T f fY hY hep π hπ delta hq
    (rho gamma).toHom (FiniteLevel.AutOver.toHom_over (rho gamma)))

/-- The quotient-descended action map has the prescribed generic fibre. -/
theorem extendedActionMapOfHealthyQuotient_generic (gamma : Gamma) :
    genericFibreMap
        (extendedActionMapOfHealthyQuotient T f fY hY hep π hπ delta hq rho gamma).1
        (extendedActionMapOfHealthyQuotient T f fY hY hep π hπ delta hq rho gamma).2 =
      (rho gamma).toHom :=
  (Classical.choose_spec (existsUnique_genericEndomorphism_of_healthyQuotient
    T f fY hY hep π hπ delta hq
    (rho gamma).toHom (FiniteLevel.AutOver.toHom_over (rho gamma)))).1

/-- EP uniqueness on the cover supplies the neutral action law downstairs. -/
theorem extendedActionMapOfHealthyQuotient_one :
    (extendedActionMapOfHealthyQuotient T f fY hY hep π hπ delta hq rho 1).1 =
      𝟙 M := by
  apply hom_ext_of_healthyQuotient T f fY hY hep π hπ delta hq
    (extendedActionMapOfHealthyQuotient T f fY hY hep π hπ delta hq rho 1).2
    (Category.id_comp f)
  rw [extendedActionMapOfHealthyQuotient_generic, genericFibreMap_id]
  simp

/-- EP uniqueness on the cover supplies the multiplication law downstairs. -/
theorem extendedActionMapOfHealthyQuotient_mul (sigma tau : Gamma) :
    (extendedActionMapOfHealthyQuotient T f fY hY hep π hπ delta hq rho
      (sigma * tau)).1 =
      (extendedActionMapOfHealthyQuotient T f fY hY hep π hπ delta hq rho tau).1 ≫
        (extendedActionMapOfHealthyQuotient T f fY hY hep π hπ delta hq rho sigma).1 := by
  let aSigma := extendedActionMapOfHealthyQuotient T f fY hY hep π hπ delta hq rho sigma
  let aTau := extendedActionMapOfHealthyQuotient T f fY hY hep π hπ delta hq rho tau
  have hcomp : (aTau.1 ≫ aSigma.1) ≫ f = f := by
    rw [Category.assoc, aSigma.2, aTau.2]
  apply hom_ext_of_healthyQuotient T f fY hY hep π hπ delta hq
    (extendedActionMapOfHealthyQuotient T f fY hY hep π hπ delta hq rho
      (sigma * tau)).2 hcomp
  rw [extendedActionMapOfHealthyQuotient_generic,
    genericFibreMap_comp aTau.1 aTau.2 aSigma.1 aSigma.2,
    extendedActionMapOfHealthyQuotient_generic, extendedActionMapOfHealthyQuotient_generic]
  simp

/-- An extended action element is invertible by extending the inverse
generic element and applying the proved identity and multiplication laws. -/
def extendedActionAutOfHealthyQuotient (gamma : Gamma) : FiniteLevel.AutOver f := by
  let e : M ≅ M :=
    { hom := (extendedActionMapOfHealthyQuotient T f fY hY hep π hπ delta hq rho gamma).1
      inv := (extendedActionMapOfHealthyQuotient T f fY hY hep π hπ delta hq rho gamma⁻¹).1
      hom_inv_id := by
        simpa [extendedActionMapOfHealthyQuotient_one] using!
          (extendedActionMapOfHealthyQuotient_mul T f fY hY hep π hπ delta hq rho
            gamma⁻¹ gamma).symm
      inv_hom_id := by
        simpa [extendedActionMapOfHealthyQuotient_one] using!
          (extendedActionMapOfHealthyQuotient_mul T f fY hY hep π hπ delta hq rho
            gamma gamma⁻¹).symm }
  -- Mathlib Dec 2026: `Aut` is a structure wrapping the isomorphism.
  exact .of (Over.isoMk e
    (extendedActionMapOfHealthyQuotient T f fY hY hep π hπ delta hq rho gamma).2)

@[simp]
theorem extendedActionAutOfHealthyQuotient_toHom (gamma : Gamma) :
    (extendedActionAutOfHealthyQuotient T f fY hY hep π hπ delta hq rho gamma).toHom =
      (extendedActionMapOfHealthyQuotient T f fY hY hep π hπ delta hq rho gamma).1 := rfl

/-- A generic action on an EP model extends using a healthy faithfully flat
quotient cover.  No finite-type smoothness or healthiness of the model itself
is required. -/
def extendGenericActionOfHealthyQuotient : FiniteLevel.HeckeAction Gamma f where
  toFun := extendedActionAutOfHealthyQuotient T f fY hY hep π hπ delta hq rho
  map_one' := by
    apply FiniteLevel.AutOver.toHom_injective
    simp [extendedActionMapOfHealthyQuotient_one]
  map_mul' sigma tau := by
    apply FiniteLevel.AutOver.toHom_injective
    simp [extendedActionMapOfHealthyQuotient_mul]

/-- The integral action obtained from the healthy quotient cover restricts
to the original generic action. -/
theorem extendGenericActionOfHealthyQuotient_generic (gamma : Gamma) :
    genericFibreMap
        (extendGenericActionOfHealthyQuotient T f fY hY hep π hπ delta hq rho gamma).toHom
        (FiniteLevel.AutOver.toHom_over
          (extendGenericActionOfHealthyQuotient T f fY hY hep π hπ delta hq rho gamma)) =
      (rho gamma).toHom :=
  extendedActionMapOfHealthyQuotient_generic T f fY hY hep π hπ delta hq rho gamma

end VasiuICM.ICMGeometry
