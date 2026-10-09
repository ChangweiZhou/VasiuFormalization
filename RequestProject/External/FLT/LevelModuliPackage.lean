import Mathlib.Algebra.Algebra.Hom

/-!
# Level moduli data and their affine representing packages

Adapted from the Anthropic FLT snapshot
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`, files

* `Definitions/Def_ModularCurve_LevelModuliPackage.lean`
  (`ModularCurve.LevelModuliDatum`, `LevelModuliDatum.ProblemAut`),
* `Definitions/Def_ModularCurve_LevelModuliPackageAbs.lean`
  (`ModularCurve.LevelModuliPackageAbs`, `classify`, `map_classify`,
  `classify_unique`).

See `third_party/fermats-last-theorem` for the licence and provenance of the
upstream work.  The donor files are the two-module minimal dependency closure of
`ModularCurve.LevelModuliPackageAbs` (169 lines upstream, `import Mathlib`
only); they are reproduced here with the donor's genuine representability
property, adapted to this project's Lean 4.28 / Mathlib v4.28.0 toolchain and
placed in this project's namespace.  Modified 2026-10-09: narrowed the Mathlib import to the algebra-hom interface; definitions and proofs retained.
Only the level-moduli core is ported: the
semilinear twist apparatus of the donor file, which this project does not use,
is omitted.

## Why this closure

[Va3, 3.2.3 2)] needs a *moduli-theoretic* description of the finite levels of
the tower, so that the transition morphisms of the tower are the level-forgetting
morphisms of a representable moduli problem rather than arbitrary categorical
choices.  `LevelModuliPackageAbs A D` is exactly that: an `A`-algebra `B₀`
together with a universal point of the moduli datum `D` over `B₀` which
represents `D` on all `A`-algebras.  The consumers are in
`RequestProject/Concrete/LevelModuliTower.lean`.
-/

set_option autoImplicit false

universe u

namespace VasiuICM
namespace LevelModuli

/-- **A level moduli datum over `A`** (donor: `ModularCurve.LevelModuliDatum`):
a functor `T ↦ Pt T` on `A`-algebras together with a distinguished coordinate
`jOf` compatible with the functoriality.  For the modular tower, `Pt T` is the
set of elliptic curves over `T` with a level structure of the given level. -/
structure LevelModuliDatum (A : Type u) [CommRing A] where
  /-- The points of the moduli problem over an `A`-algebra `T`. -/
  Pt : (T : Type u) → [CommRing T] → [Algebra A T] → Type u
  /-- Functoriality of the moduli problem along `A`-algebra maps. -/
  map : {T T' : Type u} → [CommRing T] → [Algebra A T] → [CommRing T'] → [Algebra A T'] →
    (T →ₐ[A] T') → Pt T → Pt T'
  /-- The identity acts as the identity. -/
  map_id : ∀ (T : Type u) [CommRing T] [Algebra A T] (x : Pt T), map (AlgHom.id A T) x = x
  /-- Functoriality is compatible with composition. -/
  map_comp : ∀ {T T' T'' : Type u} [CommRing T] [Algebra A T] [CommRing T'] [Algebra A T']
    [CommRing T''] [Algebra A T''] (f : T →ₐ[A] T') (g : T' →ₐ[A] T'') (x : Pt T),
    map (g.comp f) x = map g (map f x)
  /-- The distinguished coordinate (the `j`-invariant of the underlying curve). -/
  jOf : {T : Type u} → [CommRing T] → [Algebra A T] → Pt T → T
  /-- The distinguished coordinate is natural. -/
  jOf_map : ∀ {T T' : Type u} [CommRing T] [Algebra A T] [CommRing T'] [Algebra A T']
    (f : T →ₐ[A] T') (x : Pt T), jOf (map f x) = f (jOf x)

namespace LevelModuliDatum

variable {A : Type u} [CommRing A]

/-- **An automorphism of the moduli problem** (donor:
`LevelModuliDatum.ProblemAut`): a natural self-map of the points functor fixing
the distinguished coordinate.  For the modular tower these are the level
relabellings, i.e. the source of the Hecke/deck symmetries of [Va3, 3.2.3 1)]. -/
structure ProblemAut (D : LevelModuliDatum.{u} A) where
  /-- The natural self-map on points. -/
  act : {T : Type u} → [CommRing T] → [Algebra A T] → D.Pt T → D.Pt T
  /-- Naturality. -/
  act_map : ∀ {T T' : Type u} [CommRing T] [Algebra A T] [CommRing T'] [Algebra A T']
    (f : T →ₐ[A] T') (x : D.Pt T), act (D.map f x) = D.map f (act x)
  /-- The distinguished coordinate is preserved. -/
  jOf_act : ∀ {T : Type u} [CommRing T] [Algebra A T] (x : D.Pt T), D.jOf (act x) = D.jOf x

/-- The identity automorphism of a moduli problem. -/
def ProblemAut.id (D : LevelModuliDatum.{u} A) : ProblemAut D where
  act x := x
  act_map _ _ := rfl
  jOf_act _ := rfl

/-- Composition of automorphisms of a moduli problem. -/
def ProblemAut.comp {D : LevelModuliDatum.{u} A} (σ τ : ProblemAut D) : ProblemAut D where
  act x := σ.act (τ.act x)
  act_map f x := by rw [τ.act_map, σ.act_map]
  jOf_act x := by rw [σ.jOf_act, τ.jOf_act]

end LevelModuliDatum

/-- **An affine representing package for a level moduli datum** (donor:
`ModularCurve.LevelModuliPackageAbs`): an `A`-algebra `B₀` with a universal
point, representing the moduli problem on all `A`-algebras.  This is the
genuine representability property, not a coordinate presentation. -/
structure LevelModuliPackageAbs (A : Type u) [CommRing A] (D : LevelModuliDatum.{u} A) where
  /-- The representing `A`-algebra: the coordinate ring of the finite level. -/
  B₀ : Type u
  /-- Its ring structure. -/
  [instCommRing : CommRing B₀]
  /-- Its `A`-algebra structure. -/
  [instAlgebra : Algebra A B₀]
  /-- The universal point of the moduli problem. -/
  univ : D.Pt B₀
  /-- Representability: every point over an `A`-algebra `T` is the image of the
  universal point under a unique `A`-algebra map. -/
  represents : ∀ (T : Type u) [CommRing T] [Algebra A T] (x : D.Pt T),
    ∃! φ : B₀ →ₐ[A] T, D.map φ univ = x

attribute [instance] LevelModuliPackageAbs.instCommRing LevelModuliPackageAbs.instAlgebra

namespace LevelModuliPackageAbs

variable {A : Type u} [CommRing A] {D : LevelModuliDatum.{u} A} (P : LevelModuliPackageAbs A D)

/-- The distinguished coordinate of the universal point. -/
def j₀ : P.B₀ := D.jOf P.univ

/-- The classifying map of a point (donor: `LevelModuliPackageAbs.classify`). -/
noncomputable def classify {T : Type u} [CommRing T] [Algebra A T] (x : D.Pt T) : P.B₀ →ₐ[A] T :=
  (P.represents T x).choose

/-- The classifying map does classify the point. -/
theorem map_classify {T : Type u} [CommRing T] [Algebra A T] (x : D.Pt T) :
    D.map (P.classify x) P.univ = x :=
  (P.represents T x).choose_spec.1

/-- The classifying map is the unique map doing so. -/
theorem classify_unique {T : Type u} [CommRing T] [Algebra A T] (x : D.Pt T) (φ : P.B₀ →ₐ[A] T)
    (h : D.map φ P.univ = x) : φ = P.classify x :=
  (P.represents T x).unique h (P.map_classify x) ▸ rfl

/-- **Two `A`-algebra maps out of the representing algebra which carry the
universal point to the same point are equal.**  This is the cancellation law
that makes all the tower identities below formal. -/
theorem algHom_ext {T : Type u} [CommRing T] [Algebra A T] (φ ψ : P.B₀ →ₐ[A] T)
    (h : D.map φ P.univ = D.map ψ P.univ) : φ = ψ :=
  (P.classify_unique (D.map ψ P.univ) φ h).trans
    (P.classify_unique (D.map ψ P.univ) ψ rfl).symm

end LevelModuliPackageAbs

end LevelModuli
end VasiuICM

