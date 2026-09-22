import RequestProject.Conditional.IntegralCanonicalModelGeometry

/-!
# EP against smooth test schemes versus EP against healthy regular schemes

The modular production uses `HealthyRegularTestClass.smoothTestClass`, whose
`IsHealthyRegular` is Mathlib `Smooth`.  Vasiu's [Va3, 3.2.3 3)] tests against
*healthy regular* schemes, and [Va3, 3.2.1 2)] defines healthiness by extension
of abelian schemes over extensible pairs — a strictly larger class, since
[Va3, 3.2.2 1), 3.2.17] (Faltings, corrected in the purity paper `math/0209095`,
Prop. 4.1) only says that formally smooth regular schemes are *among* the
healthy regular ones.

Which way the implication runs is not a matter of naming, so it is recorded here
as a theorem rather than as prose: **EP against a larger test class implies EP
against a smaller one.**  Hence

* source EP (healthy regular) ⟹ the restricted EP the production actually uses;
* the converse does **not** follow, and nothing in this module supplies it.

So a theorem proved for `smoothTestClass` is a consequence of the source clause,
never a substitute for it.

## Contents (no `sorry`, no new axioms)

* `TestClassLE` — one test class is contained in another.
* `hasExtensionProperty_mono` — EP is antitone in the test class.
* `smoothTestClass_le` — the smooth class is contained in every admissible test
  class, because every admissible class contains the smooth schemes.
* `hasExtensionProperty_smoothTestClass_of_hasExtensionProperty` — source EP
  implies the restricted EP used in production.
-/

noncomputable section

namespace VasiuICM
namespace ICMGeometry

open CategoryTheory AlgebraicGeometry

universe u

variable {O : Type u} [CommRing O]

/-- **Containment of test classes**: every test scheme of `T₁` is one of `T₂`. -/
def TestClassLE (T₁ T₂ : HealthyRegularTestClass O) : Prop :=
  ∀ {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O), T₁.IsHealthyRegular fY → T₂.IsHealthyRegular fY

/-- **The extension property is antitone in the test class.**

Testing against fewer schemes is a weaker requirement, so EP for the larger
class implies EP for the smaller one. -/
theorem hasExtensionProperty_mono {T₁ T₂ : HealthyRegularTestClass O}
    (h : TestClassLE T₁ T₂) {M : Scheme.{u}} {f : M ⟶ baseScheme O}
    (hEP : HasExtensionProperty T₂ f) :
    HasExtensionProperty T₁ f :=
  fun _ fY hY u hu => hEP fY (h fY hY) u hu

/-- **The smooth class is the smallest admissible test class.**

Every `HealthyRegularTestClass` must contain the smooth schemes — that is its
one constraint, `healthy_of_smooth`, recording Faltings' theorem.  So the smooth
class is contained in every admissible class. -/
theorem smoothTestClass_le (T : HealthyRegularTestClass O) :
    TestClassLE (HealthyRegularTestClass.smoothTestClass O) T :=
  fun fY hY => T.healthy_of_smooth fY hY

/-- **Source EP implies the restricted EP the production uses.**

If a model has the extension property against a genuine healthy-regular test
class, then it has it against smooth test schemes.  The converse is not proved
here and does not follow: `smoothTestClass` is strictly smaller unless the
healthy-regular class happens to coincide with the smooth one. -/
theorem hasExtensionProperty_smoothTestClass_of_hasExtensionProperty
    (T : HealthyRegularTestClass O) {M : Scheme.{u}} {f : M ⟶ baseScheme O}
    (hEP : HasExtensionProperty T f) :
    HasExtensionProperty (HealthyRegularTestClass.smoothTestClass O) f :=
  hasExtensionProperty_mono (smoothTestClass_le T) hEP

/-- `TestClassLE` is reflexive, so the implication above is not vacuous: applied
to the smooth class itself it is the identity. -/
theorem testClassLE_refl (T : HealthyRegularTestClass O) : TestClassLE T T :=
  fun _ hY => hY

end ICMGeometry
end VasiuICM

#print axioms VasiuICM.ICMGeometry.hasExtensionProperty_mono
#print axioms VasiuICM.ICMGeometry.hasExtensionProperty_smoothTestClass_of_hasExtensionProperty
