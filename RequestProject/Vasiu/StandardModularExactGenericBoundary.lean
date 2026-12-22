import RequestProject.Vasiu.StandardModularFixedModelBoundary
import RequestProject.Vasiu.StandardModularExactGenericObjects

/-!
# A datum-sensitive modular model-geometry boundary

Informal source references.

* `Va3_src/Va3_2003.tex`, §2.4 (finite maps of Shimura quadruples) and
  §3.2.7(3) (the toric-part replacement).
* `De2, Cor. 5.4` as cited by `ModelGeometryBoundary.finiteMapFunctoriality`.

`StandardModularHeckeBoundaryLevelAudit` proves that the boundary of the
prime-to-`p` production is **index blind**: it attaches one and the same
generic object to the Hodge-cover, adjoint and toric-target indices, so that its
Deligne functoriality is an isomorphism *by construction*.

This module builds a boundary in which that is no longer so for the toric
target:

* `modularFamily` — the actual datum-indexed family of generic Shimura schemes
  at the modular reflex prime: the fine level-three modular scheme at the
  Hodge-cover (and, provisionally, the adjoint) datum, and the actual
  class-set disjoint union `targetGenericObject` at the toric-target datum;
* `exactModularBoundary` — the resulting actual `ModelGeometryBoundary`;
* `exactModularBoundary_target`, `exactModularBoundary_cover` — it does attach
  the two *different* actual objects at the two indices;
* `exactModularBoundary_functoriality_isIso` — its Deligne functoriality is an
  isomorphism, but now **because** the comparison morphisms of the family are
  isomorphisms, which for the toric target is the proved class-set theorem
  `targetToCoverHom_isIso`, not an identification of indices.

What is *not* claimed.  The adjoint datum still receives the Hodge-cover
object: constructing the actual `PGL₂` generic Shimura variety at the image
level, and the deck transformation group of the corresponding quotient map,
is the remaining item and is documented in
`MODULAR_GENERIC_RECONSTRUCTION_ROUND3_REPORT.md`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularExactGenericBoundary

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericObjects

/-! ## Families of generic Shimura schemes with actual comparison isomorphisms -/

/-- A datum-indexed family of generic Shimura schemes over one arithmetic base,
together with actual comparison isomorphisms over that base.

Unlike a constant family, the objects at different data may genuinely differ;
what is required is that the comparisons *are* actual morphisms over the base
which happen to be isomorphisms, and this has to be proved. -/
structure GSVFamily (E : ReflexNumberField) (w : ReflexPrimeDatum E) where
  /-- The generic Shimura scheme attached to each datum. -/
  obj : boundary.Datum → GenericShimuraVariety E w
  /-- Each of them carries the smooth healthy-regular class of the base. -/
  testClass_eq : ∀ X, (obj X).testClass =
    ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing
  /-- The actual comparison isomorphisms. -/
  iso : ∀ X Y, (obj X).carrier ≅ (obj Y).carrier
  /-- They are morphisms over the arithmetic base. -/
  iso_over : ∀ X Y, (iso X Y).hom ≫ (obj Y).structureMorphism = (obj X).structureMorphism

/-- Transport of a family along an equality of reflex fields and primes. -/
def GSVFamily.transport {E F : ReflexNumberField} (h : E = F) {w : ReflexPrimeDatum E}
    {u : ReflexPrimeDatum F} (hw : HEq w u) (P : GSVFamily F u) : GSVFamily E w := by
  subst h
  cases hw
  exact P

@[simp] theorem GSVFamily.transport_rfl {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    (P : GSVFamily E w) : GSVFamily.transport rfl HEq.rfl P = P := rfl

/-- The constant family at one generic Shimura scheme. -/
def constantFamily {E : ReflexNumberField} {w : ReflexPrimeDatum E}
    (V : GenericShimuraVariety E w)
    (hV : V.testClass = ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing) :
    GSVFamily E w where
  obj _ := V
  testClass_eq _ := hV
  iso _ _ := Iso.refl _
  iso_over _ _ := Category.id_comp _

/-! ## The actual modular family -/

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

/-- **The actual generic Shimura scheme attached to each modular datum.**

The toric-target datum receives the actual class-set disjoint union; the
Hodge-cover datum receives the actual fine level-three modular scheme.  The
adjoint datum provisionally receives the cover object. -/
def objOfDatum : boundary.Datum →
    GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp)
  | .cover => coverGenericObject p hp
  | .adjoint => coverGenericObject p hp
  | .target => targetGenericObject p hp

@[simp] theorem objOfDatum_cover :
    objOfDatum p hp .cover = coverGenericObject p hp := rfl

@[simp] theorem objOfDatum_target :
    objOfDatum p hp .target = targetGenericObject p hp := rfl

/-- The actual comparison isomorphism of each modular datum object with the
Hodge-cover object.  At the toric target it is the proved class-set
isomorphism. -/
def objIsoCover : (X : boundary.Datum) →
    (objOfDatum p hp X).carrier ≅ (coverGenericObject p hp).carrier
  | .cover => Iso.refl _
  | .adjoint => Iso.refl _
  | .target => targetToCoverIso p hp hp5

theorem objIsoCover_over (X : boundary.Datum) :
    (objIsoCover p hp hp5 X).hom ≫ (coverGenericObject p hp).structureMorphism =
      (objOfDatum p hp X).structureMorphism := by
  cases X
  · exact Category.id_comp _
  · exact Category.id_comp _
  · exact targetToCoverHom_over p hp

/-- **The actual modular family of generic Shimura schemes.** -/
def modularFamily : GSVFamily (boundary.reflexField (.adjoint)) (basePrime p hp) where
  obj := objOfDatum p hp
  testClass_eq X := by cases X <;> rfl
  iso X Y := (objIsoCover p hp hp5 X).trans (objIsoCover p hp hp5 Y).symm
  iso_over X Y := by
    have hY : (objIsoCover p hp hp5 Y).inv ≫ (objOfDatum p hp Y).structureMorphism =
        (coverGenericObject p hp).structureMorphism := by
      rw [← objIsoCover_over p hp hp5 Y, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    show ((objIsoCover p hp hp5 X).hom ≫ (objIsoCover p hp hp5 Y).inv) ≫
      (objOfDatum p hp Y).structureMorphism = _
    rw [Category.assoc, hY]
    exact objIsoCover_over p hp hp5 X

/-! ## The datum-sensitive interpretation -/

open Classical in
/-- The actual interpretation of generic Shimura varieties: the modular family
at the modular reflex prime, the arithmetic base elsewhere. -/
def familyAt (E : ReflexNumberField) (w : ReflexPrimeDatum E) : GSVFamily E w :=
  if h : E = boundary.reflexField (.adjoint) ∧ HEq w (basePrime p hp) then
    GSVFamily.transport h.1 h.2 (modularFamily p hp hp5)
  else constantFamily (pointVariety E w) rfl

theorem familyAt_base :
    familyAt p hp hp5 (boundary.reflexField (.adjoint)) (basePrime p hp) =
      modularFamily p hp hp5 := by
  rw [familyAt, dif_pos ⟨rfl, HEq.rfl⟩]
  rfl

/-! ## Base-change maps from comparison isomorphisms -/

/-- **Deligne functoriality from an actual isomorphism over the base.**

Given two generic Shimura schemes over the same arithmetic base and an actual
isomorphism between them over that base, the comparison morphism into the
pullback along the identity base map is an isomorphism. -/
def isoBaseChangeMap {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    (A B : GenericShimuraVariety E v) (φ : B.carrier ≅ A.carrier)
    (hφ : φ.hom ≫ A.structureMorphism = B.structureMorphism) :
    GenericShimuraBaseChangeMap A B (𝟙 (ICMGeometry.genericBase v.localRing)) where
  hom := pullback.lift φ.hom B.structureMorphism (by simpa using! hφ)
  commutes := by simp
  integral := by
    haveI : IsIso (pullback.lift (f := A.structureMorphism)
        (g := 𝟙 (ICMGeometry.genericBase v.localRing)) φ.hom B.structureMorphism
        (by simpa using! hφ)) := by
      have hinv : φ.inv ≫ B.structureMorphism = A.structureMorphism := by
        rw [← hφ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      refine ⟨pullback.fst A.structureMorphism (𝟙 _) ≫ φ.inv, ?_, ?_⟩
      · simp
      · apply pullback.hom_ext
        · simp
        · simp only [Category.assoc, limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app,
            Category.id_comp]
          rw [hinv]
          simpa using! pullback.condition (f := A.structureMorphism)
            (g := 𝟙 (ICMGeometry.genericBase v.localRing))
    infer_instance

theorem isoBaseChangeMap_hom_isIso {E : ReflexNumberField} {v : ReflexPrimeDatum E}
    (A B : GenericShimuraVariety E v) (φ : B.carrier ≅ A.carrier)
    (hφ : φ.hom ≫ A.structureMorphism = B.structureMorphism) :
    IsIso (isoBaseChangeMap A B φ hφ).hom := by
  have hinv : φ.inv ≫ B.structureMorphism = A.structureMorphism := by
    rw [← hφ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  refine ⟨pullback.fst A.structureMorphism (𝟙 _) ≫ φ.inv, ?_, ?_⟩
  · show pullback.lift φ.hom B.structureMorphism _ ≫ _ = _
    simp
  · show (pullback.fst A.structureMorphism (𝟙 _) ≫ φ.inv) ≫
      pullback.lift φ.hom B.structureMorphism _ = _
    apply pullback.hom_ext
    · simp
    · simp only [Category.assoc, limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app,
        Category.id_comp]
      rw [hinv]
      simpa using! pullback.condition (f := A.structureMorphism)
        (g := 𝟙 (ICMGeometry.genericBase v.localRing))

/-- Deligne functoriality of a family, over a lying-over relation of primes of
one reflex field. -/
def familyBaseChangeMap {E : ReflexNumberField}
    (P : (u : ReflexPrimeDatum E) → GSVFamily E u) (X Y : boundary.Datum)
    {v w : ReflexPrimeDatum E} (h : E.field ≤ E.field) (hlo : v.LiesOver h w) :
    GenericShimuraBaseChangeMap ((P v).obj X) ((P w).obj Y)
      (Spec.map (CommRingCat.ofHom (ReflexPrimeDatum.fractionRingHom hlo))) := by
  have he : v = w := primeDatum_eq_of_liesOver h hlo
  subst he
  exact transportBaseChangeMap (specMap_fractionRingHom_self hlo).symm
    (isoBaseChangeMap ((P v).obj X) ((P v).obj Y) ((P v).iso Y X)
      ((P v).iso_over Y X))

theorem familyBaseChangeMap_hom_isIso {E : ReflexNumberField}
    (P : (u : ReflexPrimeDatum E) → GSVFamily E u) (X Y : boundary.Datum)
    {v w : ReflexPrimeDatum E} (h : E.field ≤ E.field) (hlo : v.LiesOver h w) :
    IsIso (familyBaseChangeMap P X Y h hlo).hom := by
  have he : v = w := primeDatum_eq_of_liesOver h hlo
  subst he
  exact transportBaseChangeMap_hom_isIso _ _
    (isoBaseChangeMap_hom_isIso ((P v).obj X) ((P v).obj Y) ((P v).iso Y X)
      ((P v).iso_over Y X))

/-! ## The datum-sensitive boundary -/

/-- **The datum-sensitive modular model-geometry boundary.**

Its generic Shimura variety at the modular reflex prime depends on the Shimura
datum: the actual toric-target object at `.target`, the actual fine level-three
cover object at `.cover`.  Its Deligne functoriality is built from the actual
comparison isomorphisms of `modularFamily`, whose toric component is the proved
class-set isomorphism. -/
def exactModularBoundary : ModelGeometryBoundary.{0} boundary where
  healthyRegularTestClass := fun _ w =>
    ICMGeometry.HealthyRegularTestClass.smoothTestClass w.localRing
  genericShimuraVariety := fun _ _ X E w => (familyAt p hp hp5 E w).obj X
  genericShimuraVariety_testClass := fun _ _ X E w => (familyAt p hp hp5 E w).testClass_eq X
  finiteMapFunctoriality := fun {_ _ X₁ X₂ _ _ _ _} f =>
    familyBaseChangeMap (fun u => familyAt p hp hp5 _ u) X₂ X₁
      f.targetReflexField_le_source f.sourcePrime_liesOver_target

/-- At the toric-target index the boundary attaches the actual toric-target
object. -/
theorem exactModularBoundary_target
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) :
    (exactModularBoundary p hp hp5).genericShimuraVariety G H (.target)
        (boundary.reflexField (.adjoint)) (basePrime p hp) =
      targetGenericObject p hp := by
  show (familyAt p hp hp5 _ _).obj (.target) = _
  rw [familyAt_base]
  rfl

/-- At the Hodge-cover index the boundary attaches the actual fine level-three
cover object. -/
theorem exactModularBoundary_cover
    (G : AffineGroupHopf.{0, 0} ℚ) (H : FiniteAdelicLevel G) :
    (exactModularBoundary p hp hp5).genericShimuraVariety G H (.cover)
        (boundary.reflexField (.adjoint)) (basePrime p hp) =
      coverGenericObject p hp := by
  show (familyAt p hp hp5 _ _).obj (.cover) = _
  rw [familyAt_base]
  rfl

/-- **Deligne functoriality at the datum-sensitive boundary is an
isomorphism** — not because the two indices are identified, but because the
comparison morphisms of the modular family are isomorphisms; at the toric
target that is the class-set theorem. -/
theorem exactModularBoundary_functoriality_isIso
    {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} {X₁ X₂ : boundary.Datum}
    {H₁ : FiniteAdelicLevel G₁} {H₂ : FiniteAdelicLevel G₂}
    {v₁ : ReflexPrimeDatum (boundary.reflexField X₁)}
    {v₂ : ReflexPrimeDatum (boundary.reflexField X₂)}
    (f : FiniteShimuraQuadrupleMap boundary G₁ G₂ X₁ X₂ H₁ H₂ v₁ v₂) :
    IsIso ((exactModularBoundary p hp hp5).finiteMapFunctoriality f).hom :=
  familyBaseChangeMap_hom_isIso _ _ _ _ _

end StandardModularExactGenericBoundary
end VasiuICM
