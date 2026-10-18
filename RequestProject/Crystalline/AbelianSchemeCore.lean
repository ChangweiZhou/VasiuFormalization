import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.IsAlgClosed.Basic
import RequestProject.Crystalline.TorsionScheme

/-!
# The actual abelian-scheme core

This module supplies the source-minimal carrier of an **abelian scheme** over a
base scheme, in the sense used by Va3, §5.1.2 (the abelian scheme `(A, p_A)`
over `V` obtained from the moduli setting) and consumed by §5.2 (crystalline
machinery) and §5.4 (local deformation).

An `AbelianSchemeCore S` is an actual commutative group scheme over `S`
(see `RequestProject/Crystalline/GroupSchemeOver.lean`) whose actual structure
morphism is smooth and proper in Mathlib's sense
(`AlgebraicGeometry.Smooth`, `AlgebraicGeometry.IsProper`) and has
geometrically connected fibres.  "Is an abelian scheme" is therefore *not* a
free predicate: all of the data are actual scheme morphisms and all of the
geometric conditions are actual Mathlib morphism classes, except for geometric
connectedness of the fibres, which Mathlib does not provide and which is
isolated here as the single predicate `HasGeometricallyConnectedFibres`,
indexed by the actual structure morphism.

## Main declarations

* `VasiuICM.HasGeometricallyConnectedFibres` — the only externally isolated
  geometric condition (Mathlib has no geometric-connectedness API for
  morphisms of schemes).
* `VasiuICM.AbelianSchemeCore` — the abelian-scheme carrier.
* `VasiuICM.AbelianSchemeCore.torsion` — the actual torsion group scheme `A[n]`.
* `VasiuICM.IsFiniteLocallyFreeMorphism` — the finite-locally-free carrier
  (finite + flat + locally of finite presentation) used for `A[p^n]`.
* `VasiuICM.AbelianSchemeTorsionFiniteFlatTheorem` — the exact theorem boundary
  isolated in §7 of the round: the statement, about the actually constructed
  scheme `A[p^n] ⟶ S`, that `A[p^n]` is finite locally free over `S`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace VasiuICM

/-- **Geometrically connected fibres.**

For a morphism of schemes `f : X ⟶ S` this says that for every algebraically
closed field `K` and every `K`-point `s : Spec K ⟶ S` of the base, the actual
fibre `X ×_S Spec K` is a connected topological space.

Mathlib (as pinned by this project) has no predicate for geometric connectedness
of the fibres of a morphism of schemes, so this is the one condition of the
abelian-scheme package that has to be isolated here; it is nevertheless indexed
by the *actual* structure morphism and stated with the *actual* fibre product,
not as a free predicate on an abstract object. -/
def HasGeometricallyConnectedFibres {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ S),
    ConnectedSpace ((Limits.pullback f s : Scheme.{u}) : Type u)

/-- **Actual abelian-scheme core over `S`.**

The underlying object is an actual commutative group scheme over `S`; the
geometric hypotheses are the actual Mathlib morphism classes `Smooth` and
`IsProper` for the actual structure morphism, together with geometric
connectedness of the fibres.

This is the carrier of the abelian scheme `A` of Va3, §5.1.2, whose `p`-power
torsion (§5.2.2) is constructed in
`RequestProject/Crystalline/PDivisibleTower.lean`. -/
structure AbelianSchemeCore (S : Scheme.{u}) extends CommGroupSchemeOver S where
  /-- The structure morphism is smooth. -/
  smooth_hom : Smooth toCommGroupSchemeOver.hom
  /-- The structure morphism is proper. -/
  isProper_hom : IsProper toCommGroupSchemeOver.hom
  /-- The geometric fibres are connected. -/
  connected_fibres : HasGeometricallyConnectedFibres toCommGroupSchemeOver.hom

namespace AbelianSchemeCore

variable {S T : Scheme.{u}} (A : AbelianSchemeCore S)

instance : Smooth A.hom := A.smooth_hom
instance : IsProper A.hom := A.isProper_hom

/-- The structure morphism of an abelian scheme is locally of finite
presentation; this is an actual consequence of smoothness in Mathlib. -/
example : LocallyOfFinitePresentation A.hom := inferInstance

/-- The structure morphism of an abelian scheme is separated; this is an actual
consequence of properness in Mathlib.  It is what makes the torsion inclusions
closed immersions. -/
example : IsSeparated A.hom := inferInstance

/-- **The actual `n`-torsion group scheme `A[n]`** of an abelian scheme: the
actual kernel of multiplication by `n`, as constructed in
`RequestProject/Crystalline/TorsionScheme.lean`. -/
def torsion (n : ℕ) : CommGroupSchemeOver S := A.toCommGroupSchemeOver.torsion n

@[simp] lemma torsion_carrier (n : ℕ) :
    (A.torsion n).carrier = A.toCommGroupSchemeOver.torsionCarrier n := rfl

@[simp] lemma torsion_hom (n : ℕ) :
    (A.torsion n).hom = A.toCommGroupSchemeOver.torsionStruct n := rfl

/-- The actual inclusion `A[n] ⟶ A`. -/
def torsionIncl (n : ℕ) : (A.torsion n).carrier ⟶ A.carrier :=
  A.toCommGroupSchemeOver.torsionIncl n

/-- **The inclusion `A[n] ⟶ A` is an actual closed immersion**, because the
structure morphism of an abelian scheme is proper, hence separated. -/
instance isClosedImmersion_torsionIncl (n : ℕ) : IsClosedImmersion (A.torsionIncl n) :=
  A.toCommGroupSchemeOver.isClosedImmersion_torsionIncl n

end AbelianSchemeCore

/-! ### The finite-locally-free boundary -/

/-- **Finite locally free morphism**, spelled out with the actual Mathlib
morphism classes available in this project: finite, flat and locally of finite
presentation.  (Mathlib has no `IsFiniteLocallyFree` class for morphisms of
schemes; this conjunction is the standard characterisation.) -/
def IsFiniteLocallyFreeMorphism {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f

/-- **The broad finite-flat statement of the previous round — superseded.**

*Status after `M-CRYS 2`*: this statement is no longer a boundary of the Vasiu
pathway.  It is now a **theorem** given the single sharp classical input
`VasiuICM.AbelianSchemeCore.IsogenyTheorem A p` (flatness and local
quasi-finiteness of the actual morphism `[p] : A ⟶ A`), see
`VasiuICM.AbelianSchemeCore.torsionFiniteFlat_of_isogeny` in
`RequestProject/Crystalline/AbelianIsogeny.lean`, and the construction of the
`p`-divisible group of an abelian scheme does not refer to it (this is enforced
by `RequestProject/Audit/AbelianToPDivisibleGuards.lean`).  It is kept only as a
convenient packaging of the conclusion.

**The exact theorem boundary isolated by §7 of the previous round.**

For an abelian scheme `A/S` and a prime `p`, the statement that every actually
constructed torsion scheme `A[p^n]` is finite locally free over `S`.

This is a *statement about the actual constructed scheme* `A[p^n] ⟶ S`; it is
not assumed anywhere (no axiom is introduced), but is carried as an explicit
hypothesis by the constructions that need it.  The rank `p^{2gn}` is
deliberately deferred, since relative-dimension infrastructure for abelian
schemes is not available. -/
def AbelianSchemeTorsionFiniteFlatTheorem {S : Scheme.{u}} (A : AbelianSchemeCore S)
    (p : ℕ) : Prop :=
  p.Prime → ∀ n : ℕ, IsFiniteLocallyFreeMorphism (A.torsion (p ^ n)).hom

end VasiuICM
