import RequestProject.Vasiu.StandardModularIntegralLevelThreeProduction

/-!
# The fixed modular model-geometry boundary

`StandardModularBaseModelObstruction` proves that, as long as the
model-geometry boundary `B` is a *parameter* of the modular production, the
base integral canonical model cannot be constructed: a boundary is free to
interpret every generic Shimura variety by the empty scheme, and then no
integral model at the modular index is an integral canonical model.  The
obstruction is therefore removed only by *fixing* a boundary whose generic
Shimura varieties are actual constructed schemes.

This module constructs one.

* `pointVariety` — the arithmetic base itself, viewed as a generic scheme over
  itself.  This is the value taken at every reflex prime other than the fixed
  modular one; those indices are never used by the production and are never
  compared with the modular index (see `primeDatum_eq_of_liesOver`).
* `modularGenericShimuraVariety` — the generic scheme attached to a reflex
  prime: the **fixed rational fine level-three modular scheme** of
  `StandardModularFineLevelThreeScheme`, over the arithmetic generic base of
  `basePrime p hp`, at the modular reflex prime, and `pointVariety` elsewhere.
* `primeDatum_eq_of_liesOver` — every reflex field of the modular Shimura
  boundary is the one computed field, so a lying-over relation between two of
  its primes forces the two primes to be equal.  This is what makes Deligne
  functoriality provable for the fixed interpretation: the two indices of a
  finite map of modular Shimura quadruples carry the *same* generic scheme,
  and the base map between them is the identity.
* `modularModelGeometryBoundary` — the resulting actual
  `ModelGeometryBoundary boundary`, with all four fields proved.
* `modularIntegralLevelThreeModel_isICM` — at the fixed boundary, the actual
  integral fine level-three model over `Spec O_(v)` is an actual integral
  canonical model, given the single narrow classical input
  `Va3LevelThreeExtensionProperty` (the smooth-test-class consequence of
  [Va3, 3.2.3 3)], via `hasExtensionProperty_smoothTestClass_of_hasExtensionProperty`),
  which is stated at the already fixed scheme, level and morphism.

Scope.  The interpretation is *level-blind*: it depends on the reflex prime
only, so it attaches the same fixed modular scheme to the cover, adjoint and
target indices at `basePrime p hp`.  It is therefore not a canonical-model
functor for all Shimura data — no such functor is constructed anywhere in this
repository — but it is an actual boundary made of actual modular schemes, at
which the production's integral-canonical-model statements are statements
about the fine level-three modular curve rather than about a scheme chosen by
the caller.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry Limits

namespace VasiuICM
namespace StandardModularFixedModelBoundary

open ModularCurveLiteralSemantics StandardModularLevelThreeGenericScheme
open StandardModularIntegralLevelThreeProduction

/-! ## The default interpretation away from the modular prime -/

/-- The arithmetic generic base, viewed as a generic scheme over itself.  This
is the value of the fixed interpretation at reflex primes other than the fixed
modular one. -/
def pointVariety (E : ReflexNumberField) (w : ReflexPrimeDatum E) :
    GenericShimuraVariety E w where
  testClass := ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing
  carrier := ICMGeometry.genericBase w.localRing
  structureMorphism := 𝟙 _

/-- Transport of a generic scheme along an equality of reflex fields and a
heterogeneous equality of reflex primes. -/
def transportGSV {E F : ReflexNumberField} (h : E = F) {w : ReflexPrimeDatum E}
    {u : ReflexPrimeDatum F} (hw : HEq w u) (V : GenericShimuraVariety F u) :
    GenericShimuraVariety E w := by
  subst h
  cases hw
  exact V

@[simp] theorem transportGSV_rfl {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    (V : GenericShimuraVariety E w) :
    transportGSV rfl HEq.rfl V = V := rfl

/-! ## The fixed interpretation -/

variable (p : ℕ) (hp : p.Prime)

open Classical in
/-- **The fixed modular interpretation of generic Shimura varieties.**

At the fixed modular reflex prime it is the fixed rational fine level-three
modular scheme over the modular arithmetic generic base
(`StandardModularLevelThreeGenericScheme.fixedGenericShimuraVariety`); at every
other reflex prime it is the arithmetic base itself.  No scheme is chosen by a
caller. -/
def modularGenericShimuraVariety (E : ReflexNumberField) (w : ReflexPrimeDatum E) :
    GenericShimuraVariety E w :=
  if h : E = boundary.reflexField (.adjoint) ∧ HEq w (basePrime p hp) then
    transportGSV h.1 h.2
      (fixedGenericShimuraVariety p hp
        (ICMGeometry.HealthyRegularTestClass.smoothTestClass _))
  else pointVariety E w

/-- At the fixed modular reflex prime the interpretation is the fixed
level-three modular generic scheme. -/
theorem modularGenericShimuraVariety_base :
    modularGenericShimuraVariety p hp (boundary.reflexField (.adjoint))
        (basePrime p hp) =
      fixedGenericShimuraVariety p hp
        (ICMGeometry.HealthyRegularTestClass.smoothTestClass _) := by
  rw [modularGenericShimuraVariety, dif_pos ⟨rfl, HEq.rfl⟩]
  rfl

/-- Whatever the index, the interpretation carries the smooth healthy-regular
test class of its own arithmetic base. -/
theorem modularGenericShimuraVariety_testClass
    (E : ReflexNumberField) (w : ReflexPrimeDatum E) :
    (modularGenericShimuraVariety p hp E w).testClass =
      ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing := by
  rw [modularGenericShimuraVariety]
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := h
    subst h1
    cases h2
    rfl
  · rfl

/-! ## Deligne functoriality at the fixed interpretation -/

/-- **All reflex primes compared by the modular boundary coincide.**

Every reflex field of the modular Shimura boundary is the one computed field
`E(G^ad, X^ad)`, so an inclusion of reflex fields is the identity and the
lying-over relation of a finite map of modular Shimura quadruples degenerates
to equality of the two prime records. -/
theorem primeDatum_eq_of_liesOver {E : ReflexNumberField}
    {v w : ReflexPrimeDatum E} (h : E.field ≤ E.field) (hlo : v.LiesOver h w) :
    v = w := by
  have hid : ReflexNumberField.ringOfIntegersHom h = RingHom.id _ := rfl
  rw [ReflexPrimeDatum.LiesOver, hid, Ideal.comap_id] at hlo
  cases v
  cases w
  simpa using hlo

/-- The fraction-field map attached to a prime lying over itself is the
identity. -/
theorem fractionRingHom_self {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    {h : E.field ≤ E.field} (hlo : v.LiesOver h v) :
    ReflexPrimeDatum.fractionRingHom hlo = RingHom.id (FractionRing v.localRing) := by
  have hloc : ReflexPrimeDatum.localizationHom hlo = RingHom.id v.localRing := by
    rw [ReflexPrimeDatum.localizationHom_eq_localRingEquivOfEq h rfl hlo]
    rfl
  have he : ∀ x : v.localRing,
      v.localFractionEquiv.symm
          (algebraMap v.localRing (FractionRing (NumberField.RingOfIntegers E.field)) x)
        = algebraMap v.localRing (FractionRing v.localRing) x := by
    intro x
    rw [← ReflexPrimeDatum.localFractionEquiv_algebraMap]
    exact v.localFractionEquiv.symm_apply_apply _
  have key : (ReflexPrimeDatum.fractionRingHom hlo).comp
        v.localFractionEquiv.symm.toRingHom =
      (RingHom.id (FractionRing v.localRing)).comp
        v.localFractionEquiv.symm.toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors v.localRing)
      (RingHom.ext fun x => ?_)
    show ReflexPrimeDatum.fractionRingHom hlo
        (v.localFractionEquiv.symm
          (algebraMap v.localRing (FractionRing (NumberField.RingOfIntegers E.field)) x))
      = v.localFractionEquiv.symm
          (algebraMap v.localRing (FractionRing (NumberField.RingOfIntegers E.field)) x)
    rw [he x]
    have h1 := ReflexPrimeDatum.fractionRingHom_algebraMap hlo x
    rw [hloc] at h1
    simpa using h1
  refine RingHom.ext fun z => ?_
  have hz : z = v.localFractionEquiv.symm (v.localFractionEquiv z) :=
    (v.localFractionEquiv.symm_apply_apply z).symm
  rw [hz]
  exact congrArg (fun F : _ →+* _ => F (v.localFractionEquiv z)) key

/-- Hence the arithmetic base map of such a lying-over relation is the
identity morphism of the generic base. -/
theorem specMap_fractionRingHom_self {E : ReflexNumberField}
    {v : ReflexPrimeDatum E} {h : E.field ≤ E.field} (hlo : v.LiesOver h v) :
    Spec.map (CommRingCat.ofHom (ReflexPrimeDatum.fractionRingHom hlo)) =
      𝟙 (ICMGeometry.genericBase v.localRing) := by
  rw [fractionRingHom_self hlo]
  simp [ICMGeometry.genericBase]

/-- The comparison morphism of a fixed generic scheme with the pullback of
itself along the identity base map. -/
def selfBaseChangeHom {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    (V : GenericShimuraVariety E v) :
    V.carrier ⟶ pullback V.structureMorphism (𝟙 (ICMGeometry.genericBase v.localRing)) :=
  pullback.lift (𝟙 V.carrier) V.structureMorphism (by simp)

/-- The comparison morphism is an actual isomorphism: its inverse is the first
pullback projection. -/
instance selfBaseChangeHom_isIso {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    (V : GenericShimuraVariety E v) : IsIso (selfBaseChangeHom V) := by
  refine ⟨pullback.fst _ _, ?_, ?_⟩
  · simp [selfBaseChangeHom]
  · apply pullback.hom_ext
    · simp [selfBaseChangeHom]
    · simp [selfBaseChangeHom, pullback.condition]

/-- **Deligne functoriality for one fixed generic scheme over the identity
base map.**  The comparison morphism is an isomorphism onto the pullback,
hence integral. -/
def selfBaseChangeMap {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    (V : GenericShimuraVariety E v) :
    GenericShimuraBaseChangeMap V V (𝟙 (ICMGeometry.genericBase v.localRing)) where
  hom := selfBaseChangeHom V
  commutes := by simp [selfBaseChangeHom]
  integral := inferInstance

@[simp] theorem selfBaseChangeMap_hom {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    (V : GenericShimuraVariety E v) :
    (selfBaseChangeMap V).hom = selfBaseChangeHom V := rfl

/-- Transport of a generic base-change map along an equality of arithmetic base
maps. -/
def transportBaseChangeMap {E F : ReflexNumberField} {v : ReflexPrimeDatum E}
    {w : ReflexPrimeDatum F} {X : GenericShimuraVariety E v}
    {Y : GenericShimuraVariety F w}
    {b b' : ICMGeometry.genericBase w.localRing ⟶ ICMGeometry.genericBase v.localRing}
    (hb : b = b') (F' : GenericShimuraBaseChangeMap X Y b) :
    GenericShimuraBaseChangeMap X Y b' := hb ▸ F'

/-- Transport preserves the property of the comparison morphism being an
isomorphism. -/
theorem transportBaseChangeMap_hom_isIso {E F : ReflexNumberField}
    {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F} {X : GenericShimuraVariety E v}
    {Y : GenericShimuraVariety F w}
    {b b' : ICMGeometry.genericBase w.localRing ⟶ ICMGeometry.genericBase v.localRing}
    (hb : b = b') (F' : GenericShimuraBaseChangeMap X Y b) (hF : IsIso F'.hom) :
    IsIso (transportBaseChangeMap hb F').hom := by
  subst hb
  exact hF

/-- **Deligne functoriality for the fixed modular interpretation.**

A lying-over relation between two primes of one reflex field is an equality,
and over the resulting identity base map the fixed generic scheme maps
isomorphically to the pullback of itself. -/
def baseChangeMapOfPrimeEq {E : ReflexNumberField}
    (V : (u : ReflexPrimeDatum E) → GenericShimuraVariety E u)
    {v w : ReflexPrimeDatum E} (h : E.field ≤ E.field) (hlo : v.LiesOver h w) :
    GenericShimuraBaseChangeMap (V v) (V w)
      (Spec.map (CommRingCat.ofHom (ReflexPrimeDatum.fractionRingHom hlo))) := by
  have he : v = w := primeDatum_eq_of_liesOver h hlo
  subst he
  exact transportBaseChangeMap (specMap_fractionRingHom_self hlo).symm
    (selfBaseChangeMap (V v))

/-- **The Deligne functoriality comparison of the fixed interpretation is an
isomorphism.**  This is the degeneration of Va3's generic comparison morphism at
the modular indices, where the two compared Shimura quadruples have the same
reflex prime. -/
theorem baseChangeMapOfPrimeEq_hom_isIso {E : ReflexNumberField}
    (V : (u : ReflexPrimeDatum E) → GenericShimuraVariety E u)
    {v w : ReflexPrimeDatum E} (h : E.field ≤ E.field) (hlo : v.LiesOver h w) :
    IsIso (baseChangeMapOfPrimeEq V h hlo).hom := by
  have he : v = w := primeDatum_eq_of_liesOver h hlo
  subst he
  exact transportBaseChangeMap_hom_isIso _ _ (selfBaseChangeHom_isIso (V v))

/-- **A base change of an isomorphism of cospan legs is an isomorphism.**

If `phi : T ⟶ P` is an isomorphism over a base morphism `q`, then the induced
morphism of pullbacks along any `g` is an isomorphism.  This is the shape in
which Va3's generic comparison morphism over the finite Galois base is built
from Deligne functoriality. -/
theorem isIso_pullbackLift_of_isIso {T P W Bs : Scheme.{0}}
    {f : T ⟶ Bs} {q : P ⟶ Bs} {g : W ⟶ Bs} (phi : T ⟶ P) [IsIso phi]
    (hphi : phi ≫ q = f) :
    IsIso (pullback.lift (f := q) (g := g) (pullback.fst f g ≫ phi)
      (pullback.snd f g)
      (by rw [Category.assoc, hphi]; exact pullback.condition)) := by
  refine ⟨pullback.lift (f := f) (g := g) (pullback.fst q g ≫ inv phi)
      (pullback.snd q g) ?_, ?_, ?_⟩
  · rw [Category.assoc, ← hphi, IsIso.inv_hom_id_assoc]
    exact pullback.condition (f := q) (g := g)
  · apply pullback.hom_ext <;> simp
  · apply pullback.hom_ext <;> simp

/-! ## The fixed modular model-geometry boundary -/

/-- **The fixed modular model-geometry boundary.**

All four fields are actual: the healthy-regular test class is the smooth class
of each arithmetic base, the generic Shimura varieties are the fixed modular
interpretation above, and Deligne functoriality holds because a finite map of
modular Shimura quadruples relates two equal reflex primes, over which the
generic base map is the identity. -/
def modularModelGeometryBoundary : ModelGeometryBoundary.{0} boundary where
  healthyRegularTestClass := fun _ w =>
    ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing
  genericShimuraVariety := fun _ _ _ E w => modularGenericShimuraVariety p hp E w
  genericShimuraVariety_testClass := fun _ _ _ E w =>
    modularGenericShimuraVariety_testClass p hp E w
  finiteMapFunctoriality := fun {_ _ _ _ _ _ _ _} f =>
    baseChangeMapOfPrimeEq (fun u => modularGenericShimuraVariety p hp _ u)
      f.targetReflexField_le_source f.sourcePrime_liesOver_target

/-- The fixed boundary interprets the generic Shimura variety at the modular
reflex prime by the fixed rational fine level-three modular scheme, at every
group, level and datum index. -/
theorem modularModelGeometryBoundary_genericShimuraVariety_base
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) (X : boundary.Datum) :
    (modularModelGeometryBoundary p hp).genericShimuraVariety G H X
        (boundary.reflexField (.adjoint)) (basePrime p hp) =
      fixedGenericShimuraVariety p hp
        (ICMGeometry.HealthyRegularTestClass.smoothTestClass _) :=
  modularGenericShimuraVariety_base p hp

/-- **Anti-vacuity of the fixed boundary.**

Unlike `StandardModularBaseModelObstruction.emptyGenericBoundary`, at the exact
production index the generic Shimura variety of the fixed boundary is the fine
level-three modular scheme, which carries the proved complex uniformization at
`H_p K^p(3)`. -/
theorem modularModelGeometryBoundary_hasComplexUniformization (hp5 : 5 ≤ p)
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) (X : boundary.Datum) :
    ((modularModelGeometryBoundary p hp).genericShimuraVariety G H X
          (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier =
        StandardModularFineLevelThreeScheme.scheme.left ∧
      Nonempty (CanonicalShimuraModel.ComplexUniformization
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp hp5)).subgroup
        StandardModularFineLevelThreeScheme.scheme) := by
  rw [modularModelGeometryBoundary_genericShimuraVariety_base]
  exact fixedGenericShimuraVariety_carrier_hasComplexUniformization p hp hp5 _

/-! ## The base integral canonical model at the fixed boundary -/

/-- **The integral fine level-three model is an integral canonical model at
the fixed modular boundary.**

This is the statement that `StandardModularBaseModelObstruction` shows to be
unprovable while the boundary is a parameter: at the fixed boundary it is a
theorem, given the single narrow classical input `Va3LevelThreeExtensionProperty`
(the smooth-test-class consequence of [Va3, 3.2.3 3)] at the already fixed
morphism).  Smoothness, surjectivity and
the generic-fibre identification are proved, not assumed.  It holds at every
group, level and datum index, because the fixed interpretation depends only on
the arithmetic base. -/
theorem modularIntegralLevelThreeModel_isICM (five_le_p : 5 ≤ p)
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) (X : boundary.Datum)
    (hEP : Va3LevelThreeExtensionProperty p hp
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)) :
    (modularModelGeometryBoundary p hp).IsIntegralCanonicalModel G H X
      (boundary.reflexField (.adjoint)) (basePrime p hp)
      (modularIntegralLevelThreeModel p hp) := by
  refine ?_
  rw [ModelGeometryBoundary.IsIntegralCanonicalModel]
  rw [modularModelGeometryBoundary_genericShimuraVariety_base p hp G H X]
  exact ⟨genericFibreIsoFixed p hp,
    modularIntegralLevelThreeModel_isIntegralCanonicalModel p hp five_le_p _ hEP⟩

/-- **Deligne functoriality of the fixed modular boundary is always an
isomorphism.**  Every finite map of modular Shimura quadruples relates two equal
reflex primes, over which the comparison morphism is the isomorphism
`selfBaseChangeHom`. -/
theorem modularModelGeometryBoundary_functoriality_hom_isIso
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} {X₁ X₂ : boundary.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (boundary.reflexField X₁)}
    {v₂ : ReflexPrimeDatum (boundary.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap boundary G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂) :
    IsIso ((modularModelGeometryBoundary p hp).finiteMapFunctoriality f).hom :=
  baseChangeMapOfPrimeEq_hom_isIso _ _ _

end StandardModularFixedModelBoundary
end VasiuICM
