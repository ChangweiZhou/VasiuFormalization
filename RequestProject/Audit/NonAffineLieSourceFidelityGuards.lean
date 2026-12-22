import RequestProject.Crystalline.MessingDieudonneCrystal
import RequestProject.Crystalline.LieTangentVectorGroup
import RequestProject.Crystalline.LieTangentAffineComparison

/-!
# Source-fidelity guards for the non-affine Lie repair (round M-CRYS 5D)

These guards add no mathematics.  They fail the build if the repair of round
M-CRYS 5D is undone, i.e. if the source-facing path

```text
MessingVectorExtension A  →  Va3.Lie.LieTangent  →  dMessing X = Lie(X.E)^∨
```

reverts to the affine, global-sections construction.

What is guarded (§16 of the round instructions):

1. **`dMessing` must not mention `IsAffine`.**  The carrier of Va3 §5.2.2 must
   be formable for a Messing extension whose total space carries no affineness
   instance (hostile test A).
2. **The source-facing `Lie` must not use `Γ(G, O_G)`.**  The transitive
   project-internal dependency closure of the source-facing declarations must
   contain neither the coordinate-ring augmented algebra
   `Va3.Lie.AffineCoords.coordAug` nor anything built from it
   (`lieOfCoordinateRing`, `lieOfAffine`).
3. **`MessingCarrierExistsStatement` must not mention the affineness
   boundary.**  `UniversalVectorExtensionTotalSpaceAffine` must be unreachable
   from the source-facing existence statement (hostile test E).
4. **The finite-level quarantine must hold**: the tower, the arbitrary Lie
   datum and the crystal datum must stay off the source path.
5. **`Hom`-Witt must not return** to the source path.
6. **The intrinsic Lie must remain an actual `R`-module** and must remain
   functorial without affineness hypotheses.
7. **The affine comparison must stay available** (hostile test C): the actual
   comparison map `Va3.Lie.lieTangentToCoordinateRing` from the intrinsic Lie
   algebra to the coordinate-ring `I/I²` Lie algebra must elaborate, and the
   remaining statement that it is an isomorphism for affine `G` must stay
   isolated as a `Prop`, off the source-facing path.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace NonAffineLieGuards

open VasiuICM Messing Va3.Lie

/-! ## 1. Type-level guards -/

section TypeLevel

variable {R : CommRingCat.{u}}

/-- Guard (hostile test A): the carrier of Va3 §5.2.2 is formable for a Messing
extension of an arbitrary commutative group scheme, with **no** `IsAffine`
instance anywhere in sight. -/
example {A : CommGroupSchemeOver (Spec R)} (X : MessingVectorExtension A) : Type u :=
  dMessing X

/-- Guard: the carrier is an actual `R`-module, still without affineness. -/
example {A : CommGroupSchemeOver (Spec R)} (X : MessingVectorExtension A) :
    Module R (dMessing X) :=
  inferInstance

/-- Guard (§10 of the round): the intrinsic Lie algebra elaborates for an actual
abelian scheme — a group scheme which is smooth and *proper*, hence in positive
relative dimension **not** affine — with no `IsAffine A.carrier` instance. -/
example (A : AbelianSchemeCore (Spec R)) : Module R (LieTangent R A.toCommGroupSchemeOver) :=
  inferInstance

/-- Guard (§10, hostile test A): and so does the source-facing carrier of a
Messing extension of an actual abelian scheme. -/
example (A : AbelianSchemeCore (Spec R))
    (X : MessingVectorExtension A.toCommGroupSchemeOver) :
    Module R (dMessingAbelian A X) :=
  inferInstance

/-- Guard (§6): functoriality of the intrinsic Lie needs no affineness. -/
example {G H : CommGroupSchemeOver (Spec R)} (f : G.overObj ⟶ H.overObj) [IsMonHom f] :
    LieTangent R G →ₗ[R] LieTangent R H :=
  lieTangentMap f

/-- Guard (§9, non-vacuity): the intrinsic Lie algebra of the additive group
`𝔾ₐ = V(O)` over `Spec R` is `R` itself. -/
example (R : CommRingCat.{u}) :
    LieTangent R (VectorGroup.affineSpaceGroup PUnit.{u + 1} (Spec R)) ≃ₗ[R] R :=
  lieTangentGaEquiv R

/-- Guard (§8, hostile test C): the actual comparison map from the intrinsic
tangent Lie algebra to the coordinate-ring `I/I²` Lie algebra elaborates. -/
example {G : CommGroupSchemeOver (Spec R)} (v : LieTangent R G) :
    AffineCoords.lieOfCoordinateRing R G :=
  lieTangentToCoordinateRing v

/-- Guard (§8): the remaining content of the affine comparison — that the map
above is an isomorphism — is isolated as a `Prop`, and is *not* assumed. -/
example (R : CommRingCat.{u}) (G : CommGroupSchemeOver (Spec R)) [IsAffine G.carrier] :
    Prop :=
  LieTangentAffineComparisonStatement R G

/-- Guard (§14): the universal-property category is a category of *morphisms of
extensions* — a total-space homomorphism over `A` automatically induces a unique
map of kernels. -/
example {A : CommGroupSchemeOver (Spec R)} (X Y : MessingVectorExtension A)
    (f : X.E.overObj ⟶ Y.E.overObj) (hf : f ≫ Y.proj = X.proj) :
    ∃! g : X.ker.overObj ⟶ Y.ker.overObj, g ≫ Y.incl = X.incl ≫ f :=
  X.existsUnique_kerMap Y f hf

/-- Guard (§12): the corrected source-facing existence boundary is exactly
Messing's existence statement, with no affineness clause. -/
example (A : CommGroupSchemeOver (Spec R)) :
    MessingCarrierExistsStatement A = MessingUniversalVectorExtensionExistsStatement A :=
  messingCarrierExistsStatement_eq A

end TypeLevel

end NonAffineLieGuards
end Dieudonne
end Va3

end

/-! ## 2. Structural guards, checked against the environment -/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of
this project (names under `Va3`, `VasiuICM` or `RequestProject`). -/
private partial def nonAffineGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then nonAffineGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => nonAffineGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        nonAffineGuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guard (1): `dMessing` must not mention `IsAffine`.** -/

run_cmd do
  let env ← getEnv
  let forbidsAffine (n : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "non-affine Lie guard: the declaration {n} has disappeared"
    if ((toString ci.type).splitOn "IsAffine").length > 1 then
      throwError "non-affine Lie guard: the type of {n} mentions `IsAffine` again — \
        the affineness boundary retracted in round M-CRYS 5D is back"
  forbidsAffine ``Va3.Dieudonne.Messing.dMessing
  forbidsAffine ``Va3.Dieudonne.Messing.dMessingAbelian
  forbidsAffine ``Va3.Dieudonne.Messing.dMessingOfHom
  forbidsAffine ``Va3.Dieudonne.Messing.dMessing_unique
  forbidsAffine ``Va3.Dieudonne.Messing.MessingCarrierExistsStatement
  forbidsAffine ``Va3.Dieudonne.Messing.AbelianSchemeMessingCarrierExistsStatement
  forbidsAffine ``Va3.Lie.LieTangent
  forbidsAffine ``Va3.Lie.lieTangentMap

/-! **Guards (2)–(5): the source-facing path uses the intrinsic Lie only.**

The transitive project-internal dependency closure of the source-facing
declarations must contain none of:

* the coordinate-ring (global sections) construction,
* the retracted affineness boundary,
* the quarantined pre-5C architecture,
* the `Hom`-into-Witt candidate. -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``Va3.Dieudonne.Messing.dMessing,
     ``Va3.Dieudonne.Messing.dMessingAbelian,
     ``Va3.Dieudonne.Messing.dMessing_unique,
     ``Va3.Dieudonne.Messing.dMessingOfHom,
     ``Va3.Dieudonne.Messing.dMessingMapOfPullbackDatum,
     ``Va3.Dieudonne.Messing.MessingCarrierExistsStatement,
     ``Va3.Dieudonne.Messing.AbelianSchemeMessingCarrierExistsStatement,
     ``Va3.Lie.LieTangent,
     ``Va3.Lie.lieTangentMap]
  let closure := nonAffineGuardClosure env roots {}
  let forbidden : List Name :=
    [``Va3.Lie.AffineCoords.coordAug,
     ``Va3.Lie.AffineCoords.coordAlgebra,
     ``Va3.Lie.AffineCoords.lieOfCoordinateRing,
     ``Va3.Lie.AffineCoords.omegaOfCoordinateRing,
     ``Va3.Lie.lieOfAffine,
     ``Va3.Lie.omegaOfAffine,
     ``Va3.Dieudonne.Messing.UniversalVectorExtensionTotalSpaceAffine,
     ``Va3.Dieudonne.Messing.Quarantine.LieAlgebraDatum,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorExtensionTower,
     ``Va3.Dieudonne.Messing.Quarantine.MessingDieudonneCrystalData,
     ``Va3.Dieudonne.homWittCandidateModule,
     ``Va3.Dieudonne.perfectFieldHomWittCandidateModule]
  for n in forbidden do
    if closure.contains n then
      throwError "non-affine Lie guard: the source-facing path now depends on {n}"

/-! **Guard (2', hostile test B): the intrinsic Lie is built from dual numbers,
not from global sections.**  Its dependency closure must contain the
dual-number point `Va3.Lie.dPt` and the zero section `Va3.Lie.zeroSec`. -/

run_cmd do
  let env ← getEnv
  let closure := nonAffineGuardClosure env [``Va3.Lie.LieTangent] {}
  for n in [``Va3.Lie.dPt, ``Va3.Lie.zeroSec, ``Va3.Lie.tDiag] do
    unless closure.contains n do
      throwError "non-affine Lie guard: the intrinsic Lie no longer depends on {n} — \
        it is no longer the dual-number construction at the identity"
