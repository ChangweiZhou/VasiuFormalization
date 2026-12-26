import RequestProject.Vasiu.StandardModularGenericBaseHelpers
import RequestProject.Vasiu.StandardModularExactGenericPackage
import RequestProject.Vasiu.ModularCurveAdjointMapsNonexistence

/-!
# Algebraic boundary dispatch for the legacy sigma-invariant package

Semantic correction (2026-10-29): this file builds an inhabitant of the
existing `ModelGeometryBoundary` type from a datum-indexed algebraic family.
The type records scheme maps, their base compatibility and integrality; it
does not require agreement with the actual map of adelic double quotients.
Consequently this construction is NOT a proof of Deligne/Va3 canonical
functoriality for the `.cover → .adjoint` branch of
`exactModularGenericPackage`, whose map is `Spec R → Spec R^σ`.

For the original principal-three adjoint datum/level, the checked quotient
projection is bijective. The sigma-invariant map instead identifies an
explicit pair of distinct complex points. Their required commuting comparison
is obstructed; an unrelated bare uniformization certificate is not refuted.
The implementation of `finiteMapFunctoriality` below dispatches on datum labels
and reflex-base data and contains no such analytic compatibility proof.

All declarations/proofs are retained as algebraic results. The names
`actualModularBoundary` and `finiteMapFunctoriality` are retained API names,
not a certification of the disputed branch as a canonical Shimura model.
`DatumMapAllowed` describes the chosen literal predicate, not a classification
of all mathematical Shimura morphisms. The sigma-quotient non-isomorphism
cannot be used to reject the genuine principal-three adjoint projection.
Corrected finite geometry and separately supplied healthy-regular all-level
EP obligations are unaffected; no finite EP or full-level smoothness is
asserted here.
-/

noncomputable section

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 200000

namespace VasiuICM
namespace StandardModularActualGenericBoundary

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularCoverNormalizationTrivial
open StandardModularExactGenericPackage

/-! ## Allowed directions in the recorded literal datum predicate -/

/-- The directions in which the modular semantics admits a map of Shimura data.
The three missing directions are exactly those in which
`ModularCurveLiteralSemantics.MapsDatum` is `False`. -/
def DatumMapAllowed : boundary.Datum → boundary.Datum → Prop
  | .cover, .cover => True
  | .cover, .adjoint => True
  | .adjoint, .adjoint => True
  | .target, .cover => True
  | .target, .adjoint => True
  | .target, .target => True
  | .adjoint, .cover => False
  | .cover, .target => True
  | .adjoint, .target => False

/-- **The literal `MapsDatum` predicate implies an allowed direction.** The directions
`adjoint → cover` and `adjoint → target` are empty by the weight argument
(`ModularCurveAdjointMapsNonexistence`); `cover → target` (`g ↦ (g, 1)`) is allowed. -/
theorem allowed_of_mapsDatum {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ}
    (f : AffineGroupHopf.Hom G₁ G₂) {X Y : boundary.Datum}
    (h : boundary.MapsDatum f X Y) : DatumMapAllowed X Y := by
  cases X <;> cases Y <;> first
    | exact trivial
    | exact h
    | exact (ModularCurveAdjointMapsNonexistence.not_mapsDatum_adjoint_cover f h).elim
    | exact (ModularCurveAdjointMapsNonexistence.not_mapsDatum_adjoint_target f h).elim

/-! ## Families of generic Shimura schemes with actual morphisms -/

/-- A datum-indexed family of generic Shimura schemes over one arithmetic base,
together with an actual integral morphism over that base in every allowed
direction.

Unlike `StandardModularExactGenericBoundary.GSVFamily`, this algebraic
record permits non-isomorphic comparison maps. That permits the sigma quotient
but does not establish its canonical interpretation. -/
structure GSVMapFamily (E : ReflexNumberField) (w : ReflexPrimeDatum E) where
  /-- The generic Shimura scheme attached to each datum. -/
  obj : boundary.Datum → GenericShimuraVariety E w
  /-- Each of them carries the smooth test class of the base.  This is a
  restriction of the source's healthy-regular class ([Va3, 3.2.2 1)]): an
  extension property against it is the smooth-test-class restriction of
  [Va3, 3.2.3 3)], not the source clause. -/
  testClass_eq : ∀ X, (obj X).testClass =
    ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing
  /-- The actual comparison morphism in each allowed direction. -/
  map : ∀ X Y, DatumMapAllowed X Y → ((obj X).carrier ⟶ (obj Y).carrier)
  /-- Each comparison is a morphism over the arithmetic base. -/
  map_over : ∀ X Y h, map X Y h ≫ (obj Y).structureMorphism = (obj X).structureMorphism
  /-- Each chosen comparison is integral; no analytic functoriality square is included. -/
  map_integral : ∀ X Y h, IsIntegralHom (map X Y h)

/-- Transport of a family along an equality of reflex fields and primes. -/
def GSVMapFamily.transport {E F : ReflexNumberField} (h : E = F) {w : ReflexPrimeDatum E}
    {u : ReflexPrimeDatum F} (hw : HEq w u) (P : GSVMapFamily F u) : GSVMapFamily E w := by
  subst h
  cases hw
  exact P

@[simp] theorem GSVMapFamily.transport_rfl {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    (P : GSVMapFamily E w) : GSVMapFamily.transport rfl HEq.rfl P = P := rfl

/-- The constant family at one generic Shimura scheme, with identity
comparisons. -/
def constantMapFamily {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    (V : GenericShimuraVariety E w)
    (hV : V.testClass = ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing) :
    GSVMapFamily E w where
  obj _ := V
  testClass_eq _ := hV
  map _ _ _ := 𝟙 _
  map_over _ _ _ := Category.id_comp _
  map_integral _ _ _ := inferInstance

/-! ## The family of the actual modular package -/

variable {p : ℕ} {hp : p.Prime}

/-- The generic Shimura scheme attached to each modular datum by a package: the
actual cover, adjoint and toric-target objects. -/
def packageObj (P : ModularGenericPackage p hp) :
    boundary.Datum → GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp)
  | .cover => P.coverObject
  | .adjoint => P.adjointObject
  | .target => P.targetObject

/-- The actual comparison morphism of a package in each allowed direction: the
identity, the cover-to-adjoint quotient, the toric-target-to-cover isomorphism,
its inverse (the section `g ↦ (g, 1)` on Shimura varieties), and their composite. -/
def packageMap (P : ModularGenericPackage p hp) :
    (X Y : boundary.Datum) → DatumMapAllowed X Y →
      ((packageObj P X).carrier ⟶ (packageObj P Y).carrier)
  | .cover, .cover, _ => 𝟙 _
  | .cover, .adjoint, _ => P.coverToAdjoint
  | .adjoint, .adjoint, _ => 𝟙 _
  | .target, .cover, _ => P.targetToCover
  | .target, .adjoint, _ => P.targetToAdjoint
  | .target, .target, _ => 𝟙 _
  | .adjoint, .cover, h => h.elim
  | .cover, .target, _ => haveI := P.targetToCover_isIso; inv P.targetToCover
  | .adjoint, .target, h => h.elim

/-- The chosen algebraic package family. It attaches its three scheme
records to the three datum labels and its chosen finite morphisms to allowed
directions. The sigma branch is not certified as Va3 canonical functoriality. -/
def packageFamily (P : ModularGenericPackage p hp) :
    GSVMapFamily (boundary.reflexField (.adjoint)) (basePrime p hp) where
  obj := packageObj P
  testClass_eq X := by
    cases X
    · exact P.coverObject_testClass
    · exact P.adjointObject_testClass
    · exact P.targetObject_testClass
  map := packageMap P
  map_over X Y h := by
    cases X <;> cases Y
    · exact Category.id_comp _
    · exact P.coverToAdjoint_over
    · haveI := P.targetToCover_isIso
      change inv P.targetToCover ≫ P.targetObject.structureMorphism = _
      rw [← P.targetToCover_over, IsIso.inv_hom_id_assoc]
      rfl
    · exact h.elim
    · exact Category.id_comp _
    · exact h.elim
    · exact P.targetToCover_over
    · exact P.targetToAdjoint_over
    · exact Category.id_comp _
  map_integral X Y h := by
    cases X <;> cases Y
    · exact (inferInstance : IsIntegralHom (𝟙 (packageObj P .cover).carrier))
    · exact P.coverToAdjoint_integral
    · haveI := P.targetToCover_isIso
      exact (inferInstance : IsIntegralHom (inv P.targetToCover))
    · exact h.elim
    · exact (inferInstance : IsIntegralHom (𝟙 (packageObj P .adjoint).carrier))
    · exact h.elim
    · haveI := P.targetToCover_isIso
      exact (inferInstance : IsIntegralHom P.targetToCover)
    · exact P.targetToAdjoint_integral
    · exact (inferInstance : IsIntegralHom (𝟙 (packageObj P .target).carrier))

@[simp] theorem packageFamily_obj_cover (P : ModularGenericPackage p hp) :
    (packageFamily P).obj .cover = P.coverObject := rfl

@[simp] theorem packageFamily_obj_adjoint (P : ModularGenericPackage p hp) :
    (packageFamily P).obj .adjoint = P.adjointObject := rfl

@[simp] theorem packageFamily_obj_target (P : ModularGenericPackage p hp) :
    (packageFamily P).obj .target = P.targetObject := rfl

@[simp] theorem packageFamily_map_coverToAdjoint (P : ModularGenericPackage p hp) (h) :
    (packageFamily P).map .cover .adjoint h = P.coverToAdjoint := rfl

@[simp] theorem packageFamily_map_targetToCover (P : ModularGenericPackage p hp) (h) :
    (packageFamily P).map .target .cover h = P.targetToCover := rfl

/-! ## Algebraic pullback comparison from a given integral morphism -/

/-- **Algebraic pullback comparison from a given integral morphism over the base.**

Given two generic Shimura schemes over one arithmetic base and an actual
integral morphism between them over that base, the comparison morphism into the
pullback along the identity base map is again integral.  No invertibility is
assumed. This permits carrying the algebraic sigma quotient without
certifying it as the canonical adjoint quotient. -/
def morphismBaseChangeMap {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    (A B : GenericShimuraVariety E v) (φ : B.carrier ⟶ A.carrier)
    (hφ : φ ≫ A.structureMorphism = B.structureMorphism) (hint : IsIntegralHom φ) :
    GenericShimuraBaseChangeMap A B (𝟙 (ICMGeometry.genericBase v.localRing)) where
  hom := pullback.lift φ B.structureMorphism (by simpa using! hφ)
  commutes := by simp
  integral := by
    haveI := hint
    haveI : IsIso (pullback.fst A.structureMorphism
        (𝟙 (ICMGeometry.genericBase v.localRing))) := isIso_pullback_fst _ _
    have hfactor : pullback.lift (f := A.structureMorphism)
        (g := 𝟙 (ICMGeometry.genericBase v.localRing)) φ B.structureMorphism
          (by simpa using! hφ) =
        φ ≫ inv (pullback.fst A.structureMorphism
          (𝟙 (ICMGeometry.genericBase v.localRing))) := by
      rw [← Category.comp_id (pullback.lift (f := A.structureMorphism)
        (g := 𝟙 (ICMGeometry.genericBase v.localRing)) φ B.structureMorphism
          (by simpa using! hφ))]
      rw [← IsIso.hom_inv_id (pullback.fst A.structureMorphism
        (𝟙 (ICMGeometry.genericBase v.localRing))), ← Category.assoc]
      congr 1
      simp
    rw [hfactor]
    infer_instance

/-- The functoriality morphism constructed from `φ` is `φ` followed by the
inverse of the (invertible) first pullback projection. -/
theorem morphismBaseChangeMap_hom_eq {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    (A B : GenericShimuraVariety E v) (φ : B.carrier ⟶ A.carrier)
    (hφ : φ ≫ A.structureMorphism = B.structureMorphism) (hint : IsIntegralHom φ) :
    haveI : IsIso (pullback.fst A.structureMorphism
        (𝟙 (ICMGeometry.genericBase v.localRing))) := isIso_pullback_fst _ _
    (morphismBaseChangeMap A B φ hφ hint).hom =
      φ ≫ inv (pullback.fst A.structureMorphism
        (𝟙 (ICMGeometry.genericBase v.localRing))) := by
  haveI : IsIso (pullback.fst A.structureMorphism
      (𝟙 (ICMGeometry.genericBase v.localRing))) := isIso_pullback_fst _ _
  show pullback.lift φ B.structureMorphism _ = _
  rw [← Category.comp_id (pullback.lift (f := A.structureMorphism)
    (g := 𝟙 (ICMGeometry.genericBase v.localRing)) φ B.structureMorphism
      (by simpa using! hφ))]
  rw [← IsIso.hom_inv_id (pullback.fst A.structureMorphism
    (𝟙 (ICMGeometry.genericBase v.localRing))), ← Category.assoc]
  congr 1
  simp

/-- If `φ` is an isomorphism, so is the functoriality morphism built from it. -/
theorem isIso_morphismBaseChangeMap_hom {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    (A B : GenericShimuraVariety E v) (φ : B.carrier ⟶ A.carrier)
    (hφ : φ ≫ A.structureMorphism = B.structureMorphism) (hint : IsIntegralHom φ)
    (h : IsIso φ) : IsIso (morphismBaseChangeMap A B φ hφ hint).hom := by
  haveI := h
  haveI : IsIso (pullback.fst A.structureMorphism
      (𝟙 (ICMGeometry.genericBase v.localRing))) := isIso_pullback_fst _ _
  rw [morphismBaseChangeMap_hom_eq A B φ hφ hint]
  infer_instance

/-- If the functoriality morphism constructed from `φ` is an isomorphism, then
so is `φ`.  This is the converse direction used by the hostile regressions. -/
theorem isIso_of_morphismBaseChangeMap_hom {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    (A B : GenericShimuraVariety E v) (φ : B.carrier ⟶ A.carrier)
    (hφ : φ ≫ A.structureMorphism = B.structureMorphism) (hint : IsIntegralHom φ)
    (h : IsIso (morphismBaseChangeMap A B φ hφ hint).hom) : IsIso φ := by
  haveI := h
  haveI : IsIso (pullback.fst A.structureMorphism
      (𝟙 (ICMGeometry.genericBase v.localRing))) := isIso_pullback_fst _ _
  have hcomp : (morphismBaseChangeMap A B φ hφ hint).hom ≫
      pullback.fst A.structureMorphism (𝟙 (ICMGeometry.genericBase v.localRing)) = φ := by
    show pullback.lift φ B.structureMorphism _ ≫ _ = φ
    simp
  rw [← hcomp]
  infer_instance

/-- The converse of `transportBaseChangeMap_hom_isIso`: transport along an
equality of base maps does not create isomorphisms. -/
theorem isIso_of_transportBaseChangeMap_hom {E F : ReflexNumberField}
    {v : ReflexPrimeDatum E} {w : ReflexPrimeDatum F} {X : GenericShimuraVariety E v}
    {Y : GenericShimuraVariety F w}
    {b b' : ICMGeometry.genericBase w.localRing ⟶ ICMGeometry.genericBase v.localRing}
    (hb : b = b') (F' : GenericShimuraBaseChangeMap X Y b)
    (h : IsIso (transportBaseChangeMap hb F').hom) : IsIso F'.hom := by
  subst hb
  exact h

/-- Algebraic comparison for a family of scheme records with chosen
morphisms, over a lying-over relation of primes of one reflex field.
This does not establish the analytic functoriality square. -/
def familyBaseChangeMap {E : ReflexNumberField}
    (P : (u : ReflexPrimeDatum E) → GSVMapFamily E u) (X Y : boundary.Datum)
    (hallow : DatumMapAllowed Y X)
    {v w : ReflexPrimeDatum E} (h : E.field ≤ E.field) (hlo : v.LiesOver h w) :
    GenericShimuraBaseChangeMap ((P v).obj X) ((P w).obj Y)
      (Spec.map (CommRingCat.ofHom (ReflexPrimeDatum.fractionRingHom hlo))) := by
  have he : v = w := primeDatum_eq_of_liesOver h hlo
  subst he
  exact transportBaseChangeMap (specMap_fractionRingHom_self hlo).symm
    (morphismBaseChangeMap ((P v).obj X) ((P v).obj Y) ((P v).map Y X hallow)
      ((P v).map_over Y X hallow) ((P v).map_integral Y X hallow))

/-- If the functoriality morphism of the family is an isomorphism, so is the
comparison morphism of the family itself. -/
theorem isIso_map_of_familyBaseChangeMap_hom {E : ReflexNumberField}
    (P : (u : ReflexPrimeDatum E) → GSVMapFamily E u) (X Y : boundary.Datum)
    (hallow : DatumMapAllowed Y X)
    {v w : ReflexPrimeDatum E} (h : E.field ≤ E.field) (hlo : v.LiesOver h w)
    (hiso : IsIso (familyBaseChangeMap P X Y hallow h hlo).hom) :
    IsIso ((P w).map Y X hallow) := by
  have he : v = w := primeDatum_eq_of_liesOver h hlo
  subst he
  rw [familyBaseChangeMap] at hiso
  refine isIso_of_morphismBaseChangeMap_hom ((P v).obj X) ((P v).obj Y)
    ((P v).map Y X hallow) ((P v).map_over Y X hallow) ((P v).map_integral Y X hallow) ?_
  exact isIso_of_transportBaseChangeMap_hom (specMap_fractionRingHom_self hlo).symm _ hiso

/-- If the comparison morphism of the family is an isomorphism, so is the
functoriality morphism it induces. -/
theorem isIso_familyBaseChangeMap_hom {E : ReflexNumberField}
    (P : (u : ReflexPrimeDatum E) → GSVMapFamily E u) (X Y : boundary.Datum)
    (hallow : DatumMapAllowed Y X)
    {v w : ReflexPrimeDatum E} (h : E.field ≤ E.field) (hlo : v.LiesOver h w)
    (hiso : IsIso ((P w).map Y X hallow)) :
    IsIso (familyBaseChangeMap P X Y hallow h hlo).hom := by
  have he : v = w := primeDatum_eq_of_liesOver h hlo
  subst he
  rw [familyBaseChangeMap]
  exact transportBaseChangeMap_hom_isIso _ _
    (isIso_morphismBaseChangeMap_hom ((P v).obj X) ((P v).obj Y) ((P v).map Y X hallow)
      ((P v).map_over Y X hallow) ((P v).map_integral Y X hallow) hiso)

/-! ## The boundary -/

variable (P : ModularGenericPackage p hp)

open Classical in
/-- The algebraic dispatch: the package family at the modular reflex prime,
the constant family at the arithmetic base elsewhere. -/
def familyAt (E : ReflexNumberField) (w : ReflexPrimeDatum E) : GSVMapFamily E w :=
  if h : E = boundary.reflexField (.adjoint) ∧ HEq w (basePrime p hp) then
    GSVMapFamily.transport h.1 h.2 (packageFamily P)
  else constantMapFamily (pointVariety E w) rfl

theorem familyAt_base :
    familyAt P (boundary.reflexField (.adjoint)) (basePrime p hp) = packageFamily P := by
  rw [familyAt, dif_pos ⟨rfl, HEq.rfl⟩]
  rfl

/-- An algebraic boundary record obtained from the chosen family.

At the modular reflex prime it attaches the package objects. Its
`finiteMapFunctoriality` field is constructed from the chosen integral maps
and datum-label dispatch, not from a proved complex uniformization square.
For the legacy sigma-quotient branch this must not be advertised as the
canonical Deligne/Va3 functorial morphism. The recorded test class is the
explicit `smoothTestClass`; no source-strength healthy-regular EP is derived. -/
def actualModularBoundary : ModelGeometryBoundary.{0} boundary where
  healthyRegularTestClass := fun _ w =>
    ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing
  genericShimuraVariety := fun _ _ X E w => (familyAt P E w).obj X
  genericShimuraVariety_testClass := fun _ _ X E w => (familyAt P E w).testClass_eq X
  finiteMapFunctoriality := fun {_ _ X₁ X₂ _ _ _ _} f =>
    familyBaseChangeMap (fun u => familyAt P _ u) X₂ X₁
      (allowed_of_mapsDatum _ f.tripleMap.pairMap.mapsDatum)
      f.targetReflexField_le_source f.sourcePrime_liesOver_target

/-- At the Hodge-cover datum the boundary attaches the actual cover object. -/
theorem actualModularBoundary_cover
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) :
    (actualModularBoundary P).genericShimuraVariety G H (.cover)
        (boundary.reflexField (.adjoint)) (basePrime p hp) = P.coverObject := by
  show (familyAt P _ _).obj (.cover) = _
  rw [familyAt_base]
  rfl

/-- At the adjoint label the boundary attaches the **chosen algebraic object**,
not the Hodge cover. -/
theorem actualModularBoundary_adjoint
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) :
    (actualModularBoundary P).genericShimuraVariety G H (.adjoint)
        (boundary.reflexField (.adjoint)) (basePrime p hp) = P.adjointObject := by
  show (familyAt P _ _).obj (.adjoint) = _
  rw [familyAt_base]
  rfl

/-- At the toric-target datum the boundary attaches the actual class-set
object. -/
theorem actualModularBoundary_target
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) :
    (actualModularBoundary P).genericShimuraVariety G H (.target)
        (boundary.reflexField (.adjoint)) (basePrime p hp) = P.targetObject := by
  show (familyAt P _ _).obj (.target) = _
  rw [familyAt_base]
  rfl

/-- Non-isomorphism of the chosen algebraic comparison in this boundary.
For the legacy exact package this follows from the sigma quotient. It does
not imply non-isomorphism of the original adjoint Shimura projection, nor
certify that the chosen map realizes that projection. -/
theorem actualModularBoundary_coverToAdjoint_not_isIso
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ v₂ : ReflexPrimeDatum (boundary.reflexField (.adjoint))}
    (f : FiniteShimuraQuadrupleMap boundary G₁ G₂ (.cover) (.adjoint) H₁ H₂ v₁ v₂)
    (hv : v₁ = basePrime p hp) :
    ¬ IsIso ((actualModularBoundary P).finiteMapFunctoriality f).hom := by
  intro hiso
  have hmap := isIso_map_of_familyBaseChangeMap_hom (fun u => familyAt P _ u)
    (.adjoint) (.cover) (allowed_of_mapsDatum _ f.tripleMap.pairMap.mapsDatum)
    f.targetReflexField_le_source f.sourcePrime_liesOver_target hiso
  subst hv
  have key : ∀ (F : GSVMapFamily (boundary.reflexField (.adjoint)) (basePrime p hp)),
      F = packageFamily P → ∀ h, IsIso (F.map .cover .adjoint h) → IsIso P.coverToAdjoint := by
    rintro F rfl h hF
    exact hF
  exact P.coverToAdjoint_not_isIso (key _ (familyAt_base P) _ hmap)

/-- **The toric-target-to-cover comparison of this boundary is an
isomorphism.**

Its proof is the package field `targetToCover_isIso`, i.e. at the actual package
the class-set theorem `ℚ^× \ 𝔸_f^× / H^{tor} = {1}`; it is *not* obtained from
an identification of the two indices, which the previous theorem shows this
boundary does not make. -/
theorem actualModularBoundary_targetToCover_isIso
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ v₂ : ReflexPrimeDatum (boundary.reflexField (.adjoint))}
    (f : FiniteShimuraQuadrupleMap boundary G₁ G₂ (.target) (.cover) H₁ H₂ v₁ v₂)
    (hv : v₁ = basePrime p hp) :
    IsIso ((actualModularBoundary P).finiteMapFunctoriality f).hom := by
  subst hv
  refine isIso_familyBaseChangeMap_hom (fun u => familyAt P _ u) (.cover) (.target)
    (allowed_of_mapsDatum _ f.tripleMap.pairMap.mapsDatum)
    f.targetReflexField_le_source f.sourcePrime_liesOver_target ?_
  have key : ∀ (F : GSVMapFamily (boundary.reflexField (.adjoint)) (basePrime p hp)),
      F = packageFamily P → ∀ h, IsIso (F.map .target .cover h) := by
    rintro F rfl h
    exact P.targetToCover_isIso
  exact key _ (familyAt_base P) _

/-- There is no finite map of Shimura quadruples from the adjoint datum to the cover datum:
by the weight argument no group morphism carries the adjoint Hodge morphism to the cover one
(`ModularCurveAdjointMapsNonexistence.not_mapsDatum_adjoint_cover`). -/
theorem isEmpty_finiteShimuraQuadrupleMap_adjoint_cover
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (boundary.reflexField (.adjoint))}
    {v₂ : ReflexPrimeDatum (boundary.reflexField (.cover))} :
    IsEmpty (FiniteShimuraQuadrupleMap boundary G₁ G₂ (.adjoint) (.cover) H₁ H₂ v₁ v₂) :=
  ⟨fun f => ModularCurveAdjointMapsNonexistence.not_mapsDatum_adjoint_cover _
    f.tripleMap.pairMap.mapsDatum⟩

end StandardModularActualGenericBoundary
end VasiuICM

#print axioms VasiuICM.StandardModularActualGenericBoundary.actualModularBoundary

#print axioms VasiuICM.StandardModularActualGenericBoundary.actualModularBoundary_coverToAdjoint_not_isIso

#print axioms VasiuICM.StandardModularActualGenericBoundary.actualModularBoundary_targetToCover_isIso

#print axioms VasiuICM.StandardModularActualGenericBoundary.isEmpty_finiteShimuraQuadrupleMap_adjoint_cover
