import RequestProject.Vasiu.StandardModularExactGenericPackage
import RequestProject.Vasiu.StandardModularExactGenericBoundary

/-!
# The modular model-geometry boundary carrying all three actual generic objects

Informal source references.

* `Va3_src/Va3_2003.tex`, §2.4: a finite map of Shimura quadruples, and the
  pro-finiteness (here: integrality) of the induced morphism of generic Shimura
  varieties.
* `Va3_src/Va3_2003.tex`, §3.2.7(2), (3): the adjoint replacement and the
  toric-part replacement.
* `De2, Cor. 5.4`, as cited by `ModelGeometryBoundary.finiteMapFunctoriality`.

`StandardModularExactGenericBoundary` made the modular boundary sensitive to the
Shimura datum for the *toric target* only; its comparison morphisms were
required to be isomorphisms, so the adjoint datum still had to receive the
Hodge-cover object.  The actual adjoint object `Spec R^σ` of
`StandardModularAdjointGenericObject` is a proper quotient of the cover, so it
cannot be inserted into a family of that shape.

This module replaces isomorphisms by **actual morphisms**, and thereby carries
all three actual objects of `StandardModularExactGenericPackage` in an actual
`ModelGeometryBoundary`:

* `DatumMapAllowed`, `allowed_of_mapsDatum` — the modular semantics
  (`ModularCurveLiteralSemantics.MapsDatum`) admits a map of data only in the
  six directions `cover → cover`, `cover → adjoint`, `adjoint → adjoint`,
  `target → cover`, `target → adjoint`, `target → target`; in the three
  remaining directions it is `False`.  Consequently no morphism has to be
  invented in a direction that has no mathematical counterpart — in particular
  none from the adjoint object back to the Hodge cover.
* `GSVMapFamily`, `packageFamily` — a datum-indexed family of generic Shimura
  schemes with an actual integral morphism over the arithmetic base in each
  allowed direction; the package of
  `StandardModularExactGenericPackage.exactModularGenericPackage` gives one.
* `morphismBaseChangeMap` — Deligne functoriality out of such a morphism.
* `actualModularBoundary` — the resulting actual boundary, with
  `actualModularBoundary_cover`, `actualModularBoundary_adjoint`,
  `actualModularBoundary_target` identifying the three attached objects.
* `actualModularBoundary_targetToCover_isIso` and
  `actualModularBoundary_coverToAdjoint_not_isIso` — its toric comparison is an
  isomorphism (by the class-set theorem) while its adjoint comparison is
  **not**.  The second statement is the exact price of honesty: the argument of
  `StandardModularGenericBoundary`, which deduced Va3 6.1.2's normalization
  clause from invertibility of the cover-to-adjoint comparison, is unavailable
  at this boundary, because that invertibility was an artefact of the
  index-blind interpretation.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 2000000

namespace VasiuICM
namespace StandardModularActualGenericBoundary

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularCoverNormalizationTrivial
open StandardModularExactGenericPackage

/-! ## Which maps of modular data exist -/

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
  | .cover, .target => False
  | .adjoint, .target => False

/-- **An actual map of modular Shimura data goes in an allowed direction.**  In
particular there is no map from the adjoint datum to the Hodge-cover datum, so
a boundary never has to produce a generic morphism in that direction. -/
theorem allowed_of_mapsDatum {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ}
    (f : AffineGroupHopf.Hom G₁ G₂) {X Y : boundary.Datum}
    (h : boundary.MapsDatum f X Y) : DatumMapAllowed X Y := by
  cases X <;> cases Y <;> first
    | exact trivial
    | exact h

/-! ## Families of generic Shimura schemes with actual morphisms -/

/-- A datum-indexed family of generic Shimura schemes over one arithmetic base,
together with an actual integral morphism over that base in every allowed
direction.

This is the weakening of `StandardModularExactGenericBoundary.GSVFamily` which
the actual adjoint object forces: the comparison morphisms are *not* required to
be isomorphisms. -/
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
  /-- Each comparison is integral, i.e. pro-finite in the sense of Va3 §2.4. -/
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
and their composite. -/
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
  | .cover, .target, h => h.elim
  | .adjoint, .target, h => h.elim

/-- **The actual modular family of generic Shimura schemes.**  It attaches the
three actual objects of the package to the three modular data, and the actual
finite morphisms of Va3 §3.2.7 to the allowed directions. -/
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
    · exact h.elim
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
    · exact h.elim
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

/-! ## Deligne functoriality from an actual morphism -/

/-- **Deligne functoriality from an actual integral morphism over the base.**

Given two generic Shimura schemes over one arithmetic base and an actual
integral morphism between them over that base, the comparison morphism into the
pullback along the identity base map is again integral.  No invertibility is
assumed; this is what allows the actual adjoint quotient to be carried. -/
def morphismBaseChangeMap {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    (A B : GenericShimuraVariety E v) (φ : B.carrier ⟶ A.carrier)
    (hφ : φ ≫ A.structureMorphism = B.structureMorphism) (hint : IsIntegralHom φ) :
    GenericShimuraBaseChangeMap A B (𝟙 (ICMGeometry.genericBase v.localRing)) where
  hom := pullback.lift φ B.structureMorphism (by simpa using hφ)
  commutes := by simp
  integral := by
    haveI := hint
    haveI : IsIso (pullback.fst A.structureMorphism
        (𝟙 (ICMGeometry.genericBase v.localRing))) := isIso_pullback_fst _ _
    have hfactor : pullback.lift (f := A.structureMorphism)
        (g := 𝟙 (ICMGeometry.genericBase v.localRing)) φ B.structureMorphism
          (by simpa using hφ) =
        φ ≫ inv (pullback.fst A.structureMorphism
          (𝟙 (ICMGeometry.genericBase v.localRing))) := by
      rw [← Category.comp_id (pullback.lift (f := A.structureMorphism)
        (g := 𝟙 (ICMGeometry.genericBase v.localRing)) φ B.structureMorphism
          (by simpa using hφ))]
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
      (by simpa using hφ))]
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

/-- Deligne functoriality of a family of generic Shimura schemes with actual
morphisms, over a lying-over relation of primes of one reflex field. -/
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
/-- The actual interpretation: the package family at the modular reflex prime,
the constant family at the arithmetic base elsewhere. -/
def familyAt (E : ReflexNumberField) (w : ReflexPrimeDatum E) : GSVMapFamily E w :=
  if h : E = boundary.reflexField (.adjoint) ∧ HEq w (basePrime p hp) then
    GSVMapFamily.transport h.1 h.2 (packageFamily P)
  else constantMapFamily (pointVariety E w) rfl

theorem familyAt_base :
    familyAt P (boundary.reflexField (.adjoint)) (basePrime p hp) = packageFamily P := by
  rw [familyAt, dif_pos ⟨rfl, HEq.rfl⟩]
  rfl

/-- **The modular model-geometry boundary carrying the three actual generic
objects.**

At the modular reflex prime it attaches the actual Hodge-cover, adjoint and
toric-target generic Shimura schemes of the package, and its Deligne
functoriality is built from the actual finite morphisms between them.

Its test class is `smoothTestClass`, so every extension property stated through
this boundary is the smooth-test-class restriction of [Va3, 3.2.3 3)]; the
source's healthy-regular class is not yet formalized (audit item 6b). -/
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

/-- At the adjoint datum the boundary attaches the **actual adjoint object**,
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

/-- **The cover-to-adjoint comparison of this boundary is not an
isomorphism.**

If Deligne functoriality along a finite map from the Hodge-cover quadruple to
the adjoint quadruple were an isomorphism at this boundary, the actual quotient
morphism of the package would be one, which it is not.  At the index-blind
boundary the same comparison *is* an isomorphism
(`StandardModularGenericBoundary.boundaryOfGeneric_functoriality_hom_isIso`);
that is precisely the artefact this reconstruction removes. -/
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

/-- **There is no finite map of modular Shimura quadruples from the adjoint
datum to the Hodge-cover datum.**

This is why the boundary above needs no morphism in that direction, and hence
why it can carry the actual adjoint object without inventing data. -/
theorem isEmpty_finiteShimuraQuadrupleMap_adjoint_cover
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (boundary.reflexField (.adjoint))}
    {v₂ : ReflexPrimeDatum (boundary.reflexField (.cover))} :
    IsEmpty (FiniteShimuraQuadrupleMap boundary G₁ G₂ (.adjoint) (.cover) H₁ H₂ v₁ v₂) :=
  ⟨fun f => f.tripleMap.pairMap.mapsDatum⟩

end StandardModularActualGenericBoundary
end VasiuICM
