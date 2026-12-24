import RequestProject.Conditional.IntegralCanonicalModelGeometry
import RequestProject.Conditional.FiniteLevelIntegralModels

/-! Generic actions extend to healthy regular models with the extension
property. These are the same general definitions and proofs as the earlier
compatibility module, independent of its Vasiu production imports. -/

noncomputable section
namespace VasiuICM
namespace ICMGeometry

open CategoryTheory AlgebraicGeometry

universe u v

variable {O : Type u} [CommRing O]
  (T : HealthyRegularTestClass O) {M : Scheme.{u}}
  (f : M ⟶ baseScheme O) (hhr : T.IsHealthyRegular f)
  (hep : HasExtensionProperty T f)
  {Gamma : Type v} [Group Gamma]
  (rho : FiniteLevel.HeckeAction Gamma (genericFibreStruct f))

/-- The unique EP extension of one generic Hecke automorphism, using only that
the model is a healthy regular test scheme ([Va3, 3.2.3 3)]). -/
def extendedActionMapOfHealthyRegular (gamma : Gamma) : {a : M ⟶ M // a ≫ f = f} :=
  Classical.choose (hep f hhr (rho gamma).toHom (FiniteLevel.AutOver.toHom_over (rho gamma)))

/-- The EP extension has the prescribed generic restriction. -/
theorem extendedActionMapOfHealthyRegular_generic (gamma : Gamma) :
    genericFibreMap (extendedActionMapOfHealthyRegular T f hhr hep rho gamma).1
        (extendedActionMapOfHealthyRegular T f hhr hep rho gamma).2 =
      (rho gamma).toHom :=
  (Classical.choose_spec
    (hep f hhr (rho gamma).toHom (FiniteLevel.AutOver.toHom_over (rho gamma)))).1

/-- EP uniqueness promotes the generic neutral law to the integral model. -/
theorem extendedActionMapOfHealthyRegular_one :
    (extendedActionMapOfHealthyRegular T f hhr hep rho 1).1 = 𝟙 M := by
  apply hep.hom_ext hhr
    (extendedActionMapOfHealthyRegular T f hhr hep rho 1).2 (Category.id_comp f)
  rw [extendedActionMapOfHealthyRegular_generic, genericFibreMap_id]
  simp

/-- EP uniqueness promotes the generic multiplication law to the integral
model. -/
theorem extendedActionMapOfHealthyRegular_mul (sigma tau : Gamma) :
    (extendedActionMapOfHealthyRegular T f hhr hep rho (sigma * tau)).1 =
      (extendedActionMapOfHealthyRegular T f hhr hep rho tau).1 ≫
        (extendedActionMapOfHealthyRegular T f hhr hep rho sigma).1 := by
  let aSigma := extendedActionMapOfHealthyRegular T f hhr hep rho sigma
  let aTau := extendedActionMapOfHealthyRegular T f hhr hep rho tau
  have hcomp : (aTau.1 ≫ aSigma.1) ≫ f = f := by
    rw [Category.assoc, aSigma.2, aTau.2]
  apply hep.hom_ext hhr
    (extendedActionMapOfHealthyRegular T f hhr hep rho (sigma * tau)).2 hcomp
  rw [extendedActionMapOfHealthyRegular_generic,
    genericFibreMap_comp aTau.1 aTau.2 aSigma.1 aSigma.2,
    extendedActionMapOfHealthyRegular_generic, extendedActionMapOfHealthyRegular_generic]
  simp

/-- Each extended Hecke map is an automorphism over the base. -/
def extendedActionAutOfHealthyRegular (gamma : Gamma) : FiniteLevel.AutOver f := by
  let e : M ≅ M :=
    { hom := (extendedActionMapOfHealthyRegular T f hhr hep rho gamma).1
      inv := (extendedActionMapOfHealthyRegular T f hhr hep rho gamma⁻¹).1
      hom_inv_id := by
        simpa [extendedActionMapOfHealthyRegular_one] using!
          (extendedActionMapOfHealthyRegular_mul T f hhr hep rho gamma⁻¹ gamma).symm
      inv_hom_id := by
        simpa [extendedActionMapOfHealthyRegular_one] using!
          (extendedActionMapOfHealthyRegular_mul T f hhr hep rho gamma gamma⁻¹).symm }
  -- Mathlib Dec 2026: `Aut` is a structure wrapping the isomorphism.
  exact .of (Over.isoMk e (extendedActionMapOfHealthyRegular T f hhr hep rho gamma).2)

@[simp]
theorem extendedActionAutOfHealthyRegular_toHom (gamma : Gamma) :
    (extendedActionAutOfHealthyRegular T f hhr hep rho gamma).toHom =
      (extendedActionMapOfHealthyRegular T f hhr hep rho gamma).1 := rfl

/-- **A generic Hecke action extends uniquely to a healthy regular model with
the EP** ([Va3, 3.2.3 1), 3)]).

This is the source's argument: the only property of the ambient object it uses
is that the object is itself an admissible healthy regular test scheme, which
for Va3's full prime-to-`p` object is its regular formal smoothness
([Va3, 6.2.3]'s `𝒞_p`) and for a finite level is Faltings' theorem applied to
smoothness. -/
def extendGenericActionOfHealthyRegular : FiniteLevel.HeckeAction Gamma f where
  toFun := extendedActionAutOfHealthyRegular T f hhr hep rho
  map_one' := by
    apply FiniteLevel.AutOver.toHom_injective
    simp [extendedActionMapOfHealthyRegular_one]
  map_mul' sigma tau := by
    apply FiniteLevel.AutOver.toHom_injective
    simp [extendedActionMapOfHealthyRegular_mul]

/-- The extended integral action restricts to the original generic action. -/
theorem extendGenericActionOfHealthyRegular_generic (gamma : Gamma) :
    genericFibreMap (extendGenericActionOfHealthyRegular T f hhr hep rho gamma).toHom
        (FiniteLevel.AutOver.toHom_over
          (extendGenericActionOfHealthyRegular T f hhr hep rho gamma)) =
      (rho gamma).toHom :=
  extendedActionMapOfHealthyRegular_generic T f hhr hep rho gamma

end ICMGeometry
end VasiuICM

#print axioms VasiuICM.ICMGeometry.extendGenericActionOfHealthyRegular
#print axioms VasiuICM.ICMGeometry.extendGenericActionOfHealthyRegular_generic
