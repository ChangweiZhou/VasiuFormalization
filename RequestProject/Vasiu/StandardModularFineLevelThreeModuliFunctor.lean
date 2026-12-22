import RequestProject.Vasiu.StandardModularFineLevelThreeZariskiDescent

/-!
# The moduli functor and the functor of points of the fine level-three scheme

`StandardModularFineLevelThreeModuliEquivalence` constructs, for every
`ℚ`-algebra `A`, a bijection

`moduliEquiv A : (MarkedLevelThree A) / MarkedIso ≃ (CoordinateRing →ₐ[ℚ] A)`

and proves it compatible with arbitrary base change.  This module upgrades that
family of bijections to an actual **natural isomorphism of functors** on the
category `CommAlgCat ℚ` of commutative `ℚ`-algebras:

* `moduliFunctor`: the set-valued moduli functor sending `A` to the set of
  elliptic curves over `A` with an ordered full level-three basis, up to
  isomorphism of marked curves, and a `ℚ`-algebra map to base change of the
  family together with its two marked sections;
* `moduliFunctorNatIso : moduliFunctor ≅ coyoneda.obj (op (CommAlgCat.of ℚ
  CoordinateRing))`: the moduli functor **is** the functor of points of the
  fixed fine level-three scheme;
* `moduliFunctor_zariski_sheaf`: the moduli functor is a Zariski sheaf on
  affines — a compatible family of marked level-three families over a cover of
  `A` by localizations `A[1/a]` descends to a unique class over `A`.  This
  consumes the descent results of
  `RequestProject/Vasiu/StandardModularFineLevelThreeZariskiDescent.lean`.

The classifying direction is the map constructed from the family itself
(`classify`), and the inverse direction pulls back the fixed universal marked
family `universalMarked`; no classifying datum, normalization or isomorphism to
the universal family is supplied by the caller.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

open LevelThreeNormalForm WeierstrassCurve CategoryTheory Opposite

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

/-! ## Base change of an isomorphism of marked families -/

section MapData

variable {A A' A'' : Type*} [CommRing A] [CommRing A'] [CommRing A'']

/-- Base change carries isomorphic marked families to isomorphic marked
families. -/
theorem MarkedIso.mapData (φ : A →+* A') {M M' : MarkedLevelThree A}
    (h : MarkedIso M M') : MarkedIso (M.mapData φ) (M'.mapData φ) := by
  obtain ⟨V, hW, h1x, h1y, h2x, h2y⟩ := h
  refine ⟨VariableChange.map V φ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [MarkedLevelThree.mapData_W, MarkedLevelThree.mapData_W,
      map_variableChange, hW]
  · rw [MarkedLevelThree.mapData_x₁, MarkedLevelThree.mapData_x₁, vcX_map, h1x]
  · rw [MarkedLevelThree.mapData_x₁, MarkedLevelThree.mapData_y₁,
      MarkedLevelThree.mapData_y₁, vcY_map, h1y]
  · rw [MarkedLevelThree.mapData_x₂, MarkedLevelThree.mapData_x₂, vcX_map, h2x]
  · rw [MarkedLevelThree.mapData_x₂, MarkedLevelThree.mapData_y₂,
      MarkedLevelThree.mapData_y₂, vcY_map, h2y]

/-- Base change along the identity is the identity. -/
theorem MarkedLevelThree.mapData_id (M : MarkedLevelThree A) :
    M.mapData (RingHom.id A) = M := rfl

/-- Base change is functorial. -/
theorem MarkedLevelThree.mapData_comp (M : MarkedLevelThree A) (φ : A →+* A')
    (ψ : A' →+* A'') : (M.mapData φ).mapData ψ = M.mapData (ψ.comp φ) := rfl

end MapData

/-! ## The moduli functor -/

/-- **The moduli functor of elliptic curves with an ordered full level-three
basis.**  It sends a commutative `ℚ`-algebra `A` to the set of marked
level-three families over `A` modulo isomorphisms of marked families, and a
`ℚ`-algebra map to base change of the curve together with its two marked
sections. -/
def moduliFunctor : CommAlgCat.{0} ℚ ⥤ Type where
  obj A := Quotient (markedSetoid A)
  -- Mathlib v4.31: morphisms in `Type` are a structure, built with `TypeCat.ofHom`.
  map {A B} f := TypeCat.ofHom <|
    Quotient.map (fun M : MarkedLevelThree A => M.mapData (f.hom : A →+* B))
      fun _ _ h => MarkedIso.mapData _ h
  map_id A := by
    ext q
    refine Quotient.inductionOn q fun M => ?_
    rfl
  map_comp {A B C} f g := by
    ext q
    refine Quotient.inductionOn q fun M => ?_
    rfl

@[simp] theorem moduliFunctor_obj (A : CommAlgCat.{0} ℚ) :
    moduliFunctor.obj A = Quotient (markedSetoid A) := rfl

@[simp] theorem moduliFunctor_map_mk {A B : CommAlgCat.{0} ℚ} (f : A ⟶ B)
    (M : MarkedLevelThree A) :
    moduliFunctor.map f (Quotient.mk (markedSetoid A) M)
      = Quotient.mk (markedSetoid B) (M.mapData (f.hom : A →+* B)) := rfl

/-! ## The functor of points of the fine level-three scheme -/

/-- The fixed fine level-three coordinate ring as an object of the category of
commutative `ℚ`-algebras. -/
abbrev coordinateAlgObj : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ CoordinateRing

/-- **The functor of points of the fixed fine level-three scheme** on
commutative `ℚ`-algebras. -/
abbrev pointsFunctor : CommAlgCat.{0} ℚ ⥤ Type :=
  coyoneda.obj (op coordinateAlgObj)

/-- The moduli bijection, valued in the morphisms of the category of
`ℚ`-algebras. -/
def moduliEquivHom (A : CommAlgCat.{0} ℚ) :
    Quotient (markedSetoid A) ≃ (coordinateAlgObj ⟶ A) :=
  (moduliEquiv A).trans
    { toFun := CommAlgCat.ofHom
      invFun := CommAlgCat.Hom.hom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

@[simp] theorem moduliEquivHom_mk (A : CommAlgCat.{0} ℚ) (M : MarkedLevelThree A) :
    moduliEquivHom A (Quotient.mk (markedSetoid A) M)
      = CommAlgCat.ofHom (classify M) := rfl

/-- **The functor-of-points universal property of the fixed fine level-three
scheme.**  The moduli functor of elliptic curves with an ordered full
level-three basis is naturally isomorphic to the functor of points of the fixed
scheme: the fine level-three scheme represents the moduli functor.

Forwards the natural isomorphism classifies a marked family by the map
constructed from the family itself; backwards it pulls back the fixed universal
marked family `universalMarked` with its two universal sections. -/
def moduliFunctorNatIso : moduliFunctor ≅ pointsFunctor :=
  NatIso.ofComponents (fun A => (moduliEquivHom A).toIso) (by
    intro A B f
    ext q
    refine Quotient.inductionOn q fun M => ?_
    show CommAlgCat.ofHom (classify (M.mapData (f.hom : A →+* B)))
      = CommAlgCat.ofHom (classify M) ≫ f
    rw [classify_mapData M f.hom]
    rfl)

@[simp] theorem moduliFunctorNatIso_hom_app_mk (A : CommAlgCat.{0} ℚ)
    (M : MarkedLevelThree A) :
    moduliFunctorNatIso.hom.app A (Quotient.mk (markedSetoid A) M)
      = CommAlgCat.ofHom (classify M) := rfl

@[simp] theorem moduliFunctorNatIso_inv_app (A : CommAlgCat.{0} ℚ)
    (psi : coordinateAlgObj ⟶ A) :
    moduliFunctorNatIso.inv.app A psi
      = Quotient.mk (markedSetoid A)
          (universalMarked.mapData (psi.hom : CoordinateRing →+* A)) := rfl

/-! ## The moduli functor is a Zariski sheaf on affines -/

section Sheaf

variable {A : Type} [CommRing A] [Algebra ℚ A]

/-- A member of a Zariski cover of `A`, as an object of the category of
commutative `ℚ`-algebras. -/
abbrev awayObj (x : A) : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ (Localization.Away x)

/-- The restriction morphism of a Zariski cover. -/
def awayHom (x : A) : CommAlgCat.of ℚ A ⟶ awayObj x := CommAlgCat.ofHom (toAwayₐ x)

/-- The first transition morphism of a Zariski cover. -/
def awayRightHom (x y : A) : awayObj x ⟶ awayObj (x * y) :=
  CommAlgCat.ofHom (awayToAwayRightₐ x y)

/-- The second transition morphism of a Zariski cover. -/
def awayLeftHom (x y : A) : awayObj x ⟶ awayObj (y * x) :=
  CommAlgCat.ofHom (awayToAwayLeftₐ x y)

@[simp] theorem moduliFunctor_map_awayHom (x : A) (M : MarkedLevelThree A) :
    moduliFunctor.map (awayHom x) (Quotient.mk (markedSetoid A) M)
      = Quotient.mk (markedSetoid (Localization.Away x))
          (M.mapData (algebraMap A (Localization.Away x))) := rfl

/-- **The moduli functor of marked level-three families is a Zariski sheaf on
affines.**  Given a family of elements of `A` generating the unit ideal and, for
each of them, a marked level-three family over the localization `A[1/a]`, such
that the two restrictions to each overlap `A[1/ab]` are isomorphic, there is a
marked level-three family over `A` restricting to all of them, and its
isomorphism class is unique.

Equivalently, through `moduliFunctorNatIso`, the functor of points of the fixed
fine level-three scheme has the same property; the descent step is
`exists_markedLevelThree_glue` and the uniqueness step is
`markedIso_of_localIso`. -/
theorem moduliFunctor_zariski_sheaf (s : Set A) (hs : Ideal.span s = ⊤)
    (x : ∀ a : s, moduliFunctor.obj (awayObj (a : A)))
    (hx : ∀ a d : s, moduliFunctor.map (awayRightHom (a : A) (d : A)) (x a)
      = moduliFunctor.map (awayLeftHom (d : A) (a : A)) (x d)) :
    ∃! y : moduliFunctor.obj (CommAlgCat.of ℚ A),
      ∀ a : s, moduliFunctor.map (awayHom (a : A)) y = x a := by
  set M : ∀ a : s, MarkedLevelThree (Localization.Away (a : A)) := fun a => (x a).out
  have hMx : ∀ a : s, Quotient.mk (markedSetoid (Localization.Away (a : A))) (M a) = x a :=
    fun a => Quotient.out_eq (x a)
  have hcompat : ∀ a d : s,
      MarkedIso ((M a).mapData (IsLocalization.Away.awayToAwayRight
          (S := Localization.Away (a : A)) (P := Localization.Away ((a : A) * (d : A)))
          (a : A) (d : A)))
        ((M d).mapData (IsLocalization.Away.awayToAwayLeft
          (S := Localization.Away (d : A)) (P := Localization.Away ((a : A) * (d : A)))
          (d : A) (a : A))) := by
    intro a d
    have h := hx a d
    rw [← hMx a, ← hMx d] at h
    exact Quotient.exact h
  obtain ⟨N, hN⟩ := exists_markedLevelThree_glue s hs M hcompat
  refine ⟨Quotient.mk (markedSetoid A) N, ?_, ?_⟩
  · intro a
    rw [moduliFunctor_map_awayHom, ← hMx a]
    exact Quotient.sound (hN a)
  · intro y hy
    refine Quotient.inductionOn y (motive := fun y =>
      (∀ a : s, moduliFunctor.map (awayHom (a : A)) y = x a) →
        y = Quotient.mk (markedSetoid A) N) ?_ hy
    intro N' hN'
    refine Quotient.sound (markedIso_of_localIso s hs ?_)
    intro a
    refine MarkedIso.trans ?_ (MarkedIso.symm (hN a))
    have heq : Quotient.mk (markedSetoid (Localization.Away (a : A)))
          (N'.mapData (algebraMap A (Localization.Away (a : A))))
        = Quotient.mk (markedSetoid (Localization.Away (a : A))) (M a) := by
      rw [← moduliFunctor_map_awayHom, hN' a, ← hMx a]
    exact Quotient.exact heq

end Sheaf

end

end StandardModularFineLevelThreeScheme
end VasiuICM
