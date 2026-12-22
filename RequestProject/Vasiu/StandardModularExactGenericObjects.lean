import RequestProject.Vasiu.StandardModularArithmeticGenericCarrier
import RequestProject.Vasiu.StandardModularToricClassSet
import RequestProject.Vasiu.StandardModularExactGenericIndices

/-!
# The actual generic Shimura schemes at the exact production levels

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(3): the toric-part replacement
  `(G₁,X₁,H₁) ↦ (G₁ × 𝔾ₘ, X₁ × {pt}, H₁ × H^{tor})` and its projection to the
  Hodge cover.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, and
  `Vasiu_integral_models_streamlined.tex`, §8.1, which consume that projection.

This module replaces, for the Hodge-cover and toric-target indices, the
level-blind assignment audited in `StandardModularHeckeBoundaryLevelAudit` by
**actual, distinct generic Shimura schemes**, and proves the comparison between
them from actual arithmetic.

* `coverGenericObject` — the actual Hodge-cover generic Shimura variety at the
  exact production level: the fine level-three modular scheme over the modular
  arithmetic generic base (`fixedGenericShimuraVariety`), which carries the
  proved complex uniformization of the level-three modular curve.
* `ToricClassSet` — the actual represented double quotient
  `ℚ^× \ 𝔸_f^× / H^{tor}` at the exact production toric level, as an
  `AdelicDoubleQuotient` of `𝔾ₘ` with the one-point Hodge domain.
* `toricClassSetUnique` — it is a singleton, by
  `StandardModularToricClassSet.toric_double_coset_singleton`.  This is the
  arithmetic theorem, *not* an identification of indices.
* `targetGenericObject` — the actual toric-target generic Shimura variety at
  the exact production level.  Since the target group is the direct product
  `GL₂ × 𝔾ₘ`, the target level is the product level and the `𝔾ₘ`-component of
  the target Deligne morphism is trivial
  (`toricTarget_torusComponent_h_eq_trivialTorusH`,
  `toricTargetLevel_eq_inf`), the target Shimura variety is the disjoint union
  of copies of the cover indexed by the toric class set.  That is how it is
  constructed here: an actual coproduct of schemes, *not* the cover itself.
* `targetToCoverHom` — the actual projection morphism of the toric-part
  replacement, the codiagonal of that coproduct, over the same arithmetic base.
* `targetToCoverHom_isIso` — **it is an isomorphism**, and its proof passes
  through `toricClassSetUnique`, i.e. through the class-set theorem
  `ℚ^× \ 𝔸_f^× / H^{tor} = {1}`.  Nothing here is an isomorphism by
  definitional equality of the two indices; `targetToCoverHom_isIso_of_unique`
  isolates the dependence.
-/

noncomputable section

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 200000

namespace VasiuICM
namespace StandardModularExactGenericObjects

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularLevelThreeGenericScheme
open StandardModularToricClassSet StandardModularMultiplicativePoints
open AffineGroupHopf

variable (p : ℕ) (hp : p.Prime)

/-! ## The toric class set as a represented adelic double quotient -/

/-- The Hodge domain of the toric factor `𝔾ₘ` of Va3 §3.2.7(3): a single point,
because the `𝔾ₘ`-component of the target Deligne morphism is trivial. -/
def toricPointDomain : RationalHodgeDomain (multiplicativeGroup ℚ) where
  carrier := PUnit
  rationalPointAction :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }

/-- The exact toric component of the production target level: integral at every
finite place, and congruent to `1` modulo three away from `p`. -/
def toricComponentLevel : FiniteAdelicLevel (multiplicativeGroup ℚ) :=
  ⟨multiplicativePrimeToPAssembledPrincipalSubgroup p hp 3⟩

/-- The toric component of the exact production target level is the one used by
`toricTargetPrimeToPFiniteAdelicLevel` at principal level three. -/
theorem toricComponentLevel_eq (hp5 : 5 ≤ p) :
    (toricComponentLevel p hp).subgroup =
      multiplicativePrimeToPAssembledPrincipalSubgroup p hp
        (ModularPrincipalLevelIndex.three p hp hp5).1 := rfl

/-- **The toric class set `ℚ^× \ 𝔸_f^× / H^{tor}`** at the exact production
level, as the represented adelic double quotient of the toric factor. -/
abbrev ToricClassSet : Type :=
  AdelicDoubleQuotient (multiplicativeGroup ℚ) toricPointDomain (toricComponentLevel p hp)

instance : Nonempty (ToricClassSet p hp) :=
  ⟨Quotient.mk _ (PUnit.unit, 1)⟩

theorem toricClassSet_subsingleton (hp5 : 5 ≤ p) : Subsingleton (ToricClassSet p hp) := by
  constructor
  refine Quotient.ind₂ ?_
  intro a b
  apply Quotient.sound
  obtain ⟨q, h, hmem, hx⟩ := toric_double_coset_singleton hp hp5 (a.2⁻¹ * b.2)
  refine ⟨q, ⟨h, hmem⟩, rfl, ?_⟩
  have hb : b.2 = a.2 * (ratPointToIdelePoint q * h) := by
    rw [← hx]
    group
  rw [hb]
  have hcomm : a.2 * ratPointToIdelePoint q = ratPointToIdelePoint q * a.2 :=
    points_mul_comm _ _
  calc a.2 * (ratPointToIdelePoint q * h) = (a.2 * ratPointToIdelePoint q) * h := by
        rw [mul_assoc]
    _ = (ratPointToIdelePoint q * a.2) * h := by rw [hcomm]
    _ = rationalPointToFiniteAdele (multiplicativeGroup ℚ) q * a.2 * h := rfl

/-- **The toric class set at the exact production level is a singleton.**

This is the actual arithmetic theorem `ℚ^× \ 𝔸_f^× / H^{tor} = {1}`, proved
from `𝔸_f^× = ℚ^× · Ẑ^×` and `(ℤ/3)ˣ = {±1}`. -/
def toricClassSetUnique (hp5 : 5 ≤ p) : Unique (ToricClassSet p hp) :=
  letI : Inhabited (ToricClassSet p hp) := ⟨Quotient.mk _ (PUnit.unit, 1)⟩
  @Unique.mk' _ _ (toricClassSet_subsingleton p hp hp5)

/-! ## The actual generic Shimura schemes -/

/-- **The actual Hodge-cover generic Shimura variety at the exact production
level**: the fine level-three modular scheme over the modular arithmetic
generic base. -/
def coverGenericObject :
    GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp) :=
  fixedGenericShimuraVariety p hp
    (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)

@[simp] theorem coverGenericObject_carrier :
    (coverGenericObject p hp).carrier = StandardModularFineLevelThreeScheme.scheme.left := rfl

/-- **The actual toric-target generic Shimura variety at the exact production
level**: the disjoint union of copies of the Hodge cover indexed by the toric
class set.

This is the scheme-level form of the product decomposition of the complex
points of a Shimura variety for a direct product group with a product level and
a trivial torus Hodge component. -/
def targetGenericObject :
    GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp) where
  testClass := ICMGeometry.HealthyRegularTestClass.smoothTestClass _
  carrier := ∐ fun _ : ToricClassSet p hp => (coverGenericObject p hp).carrier
  structureMorphism := Sigma.desc fun _ => (coverGenericObject p hp).structureMorphism

@[simp] theorem targetGenericObject_carrier :
    (targetGenericObject p hp).carrier =
      ∐ fun _ : ToricClassSet p hp => (coverGenericObject p hp).carrier := rfl

/-- **The actual toric-target to Hodge-cover morphism of Va3 §3.2.7(3)** at the
exact production levels: the codiagonal of the class-set decomposition. -/
def targetToCoverHom :
    (targetGenericObject p hp).carrier ⟶ (coverGenericObject p hp).carrier :=
  Sigma.desc fun _ => 𝟙 _

/-- The projection is a morphism over the modular arithmetic generic base. -/
theorem targetToCoverHom_over :
    targetToCoverHom p hp ≫ (coverGenericObject p hp).structureMorphism =
      (targetGenericObject p hp).structureMorphism := by
  apply Sigma.hom_ext
  intro i
  simp [targetToCoverHom, targetGenericObject]

/-- **The toric-target to cover morphism is an isomorphism as soon as the toric
class set is a singleton.**  This isolates the exact arithmetic input: the
isomorphism is *not* obtained from any identification of the two indices. -/
theorem targetToCoverHom_isIso_of_unique (hU : Unique (ToricClassSet p hp)) :
    IsIso (targetToCoverHom p hp) := by
  letI := hU
  refine ⟨Sigma.ι (fun _ : ToricClassSet p hp => (coverGenericObject p hp).carrier) default,
    ?_, ?_⟩
  · apply Sigma.hom_ext
    intro i
    have hi : i = default := Subsingleton.elim _ _
    subst hi
    simp [targetToCoverHom]
  · simp [targetToCoverHom]

/-- **The actual toric-target to cover morphism at the exact production levels
is an isomorphism**, by the class-set theorem. -/
theorem targetToCoverHom_isIso (hp5 : 5 ≤ p) : IsIso (targetToCoverHom p hp) :=
  targetToCoverHom_isIso_of_unique p hp (toricClassSetUnique p hp hp5)

/-- The resulting actual isomorphism of generic Shimura schemes. -/
def targetToCoverIso (hp5 : 5 ≤ p) :
    (targetGenericObject p hp).carrier ≅ (coverGenericObject p hp).carrier :=
  letI := targetToCoverHom_isIso p hp hp5
  asIso (targetToCoverHom p hp)

@[simp] theorem targetToCoverIso_hom (hp5 : 5 ≤ p) :
    (targetToCoverIso p hp hp5).hom = targetToCoverHom p hp := rfl

end StandardModularExactGenericObjects
end VasiuICM

#print axioms VasiuICM.StandardModularExactGenericObjects.toricClassSet_subsingleton

#print axioms VasiuICM.StandardModularExactGenericObjects.coverGenericObject

#print axioms VasiuICM.StandardModularExactGenericObjects.targetGenericObject

#print axioms VasiuICM.StandardModularExactGenericObjects.targetToCoverHom_over

#print axioms VasiuICM.StandardModularExactGenericObjects.targetToCoverHom_isIso

#print axioms VasiuICM.StandardModularExactGenericObjects.targetToCoverIso
