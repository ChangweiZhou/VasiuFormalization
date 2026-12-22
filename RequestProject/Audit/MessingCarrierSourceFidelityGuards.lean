import RequestProject.Crystalline.MessingDieudonneCrystal
import RequestProject.Crystalline.MessingHomWittComparison

/-!
# Source-fidelity guards for the Messing carrier (round M-CRYS 5C)

These guards fail the build if the repairs of round M-CRYS 5C are undone.  They
add no mathematics; they are hostile tests and machine-checked structural
assertions about the source-facing path

```text
MessingVectorExtension A  →  Va3.Lie.lieOfAffine  →  dMessing X = Lie(X.E)^∨
```

of `RequestProject/Crystalline/MessingVectorExtension.lean` and
`RequestProject/Crystalline/MessingDieudonneCarrier.lean`.

What is guarded (the list of §11 of the round instructions):

1. **The arbitrary vector-group class must not come back.**  The type of
   `MessingVectorExtension` must take no predicate argument
   (`Vec : CommGroupSchemeOver S → Prop`), i.e. must mention no `Prop`-valued
   parameter, and its kernel condition must be the intrinsic
   `VasiuICM.IsVectorGroupLocally`.
2. **`LieAlgebraDatum` must not come back**, and neither may the quarantined
   crystal datum or the finite-level tower: the transitive project-internal
   dependency closure of the source-facing declarations must contain none of
   them.
3. **The affine `Lie` must keep its affineness restriction**: the type of
   `Va3.Lie.lieOfAffine` (and of `Va3.Lie.omegaOfAffine`) must still mention
   `IsAffine`, because those are the *affine-coordinate* constructions.
   Conversely — this is the M-CRYS 5D correction, which supersedes the 5C form
   of this guard — `Va3.Dieudonne.Messing.dMessing` must **not** mention
   `IsAffine` any more: the source-facing carrier is built from the intrinsic
   `Va3.Lie.LieTangent`.  See
   `RequestProject/Audit/NonAffineLieSourceFidelityGuards.lean` for the full
   set of non-affineness guards.
4. **A categorical `Epi` must not silently supply Messing exactness**: the
   fppf fields must still be present, and the hostile tests
   `flat_of_categorical_upgrade` / `surjective_of_categorical_upgrade` record
   that any blanket upgrade functor would prove flatness and surjectivity of
   *every* categorical vector extension.
5. **The `Hom`-into-Witt candidate must not be consumed by the source path**:
   the same dependency closure must not contain the candidate module.
6. **Globally free vector groups must not be identified with locally free
   ones**: only `IsVectorGroup → IsVectorGroupLocally` is available, the
   converse being the unproved `LocallyFreeVectorGroupsAreFree`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Va3
namespace Dieudonne
namespace MessingCarrierGuards

open VasiuICM Messing

/-! ## 1. Type-level guards on the source-facing objects -/

section TypeLevel

variable {S : Scheme.{u}} {R : CommRingCat.{u}}

/-- Guard: the source-facing extension notion is indexed by the actual group
scheme alone — there is no class parameter to instantiate. -/
example (A : CommGroupSchemeOver S) : Type (u + 1) := MessingVectorExtension A

/-- Guard: the kernel condition of a Messing extension is the intrinsic
locally free vector-group class, not a caller-supplied predicate. -/
example {A : CommGroupSchemeOver S} (X : MessingVectorExtension A) :
    IsVectorGroupLocally X.ker :=
  X.ker_vec

/-- Guard: the projection of a Messing extension is an actual fppf cover —
flat, surjective and locally of finite presentation. -/
example {A : CommGroupSchemeOver S} (X : MessingVectorExtension A) :
    Flat X.proj.left ∧ Surjective X.proj.left ∧ LocallyOfFinitePresentation X.proj.left :=
  X.proj_isFppfCover

/-- Guard (M-CRYS 5D): the source-facing carrier is the dual of the *intrinsic*
Lie algebra of the total space, and is formed with **no** affineness instance
in scope. -/
example {A : CommGroupSchemeOver (Spec R)} (X : MessingVectorExtension A) : Type u :=
  dMessing X

/-- Guard: the carrier is an actual `R`-module, again with no affineness. -/
noncomputable example {A : CommGroupSchemeOver (Spec R)} (X : MessingVectorExtension A) :
    Module R (dMessing X) :=
  inferInstance

/-- Guard: the remaining source-facing existence boundary is a single `Prop`
about the actual abelian scheme. -/
example (A : AbelianSchemeCore (Spec R)) : Prop :=
  AbelianSchemeMessingCarrierExistsStatement A

/-- Guard: the affineness of the total space of the universal extension is
isolated as an optional property of the actual extension — it is *retracted*
as a source requirement in round M-CRYS 5D and must not appear on the
source-facing existence boundary. -/
example {A : CommGroupSchemeOver (Spec R)} (X : MessingVectorExtension A) : Prop :=
  UniversalVectorExtensionTotalSpaceAffine X

/-- Guard: only the free ⇒ locally free direction is available for vector
groups; the converse is the unproved `LocallyFreeVectorGroupsAreFree`. -/
example {G : CommGroupSchemeOver S} (hG : IsVectorGroup G) : IsVectorGroupLocally G :=
  isVectorGroupLocally_of_isVectorGroup hG

/-- Guard: a blanket upgrade from categorical to Messing extensions would prove
that every categorical vector extension has flat projection. -/
example
    (F : ∀ A : CommGroupSchemeOver S, VectorExtension IsVectorGroupLocally A →
      MessingVectorExtension A)
    (hF : ∀ (A : CommGroupSchemeOver S) (X : VectorExtension IsVectorGroupLocally A),
      (F A X).toVectorExtension = X)
    (A : CommGroupSchemeOver S) (X : VectorExtension IsVectorGroupLocally A) :
    Flat X.proj.left :=
  flat_of_categorical_upgrade F hF A X

end TypeLevel

end MessingCarrierGuards
end Dieudonne
end Va3

/-! ## 2. Structural guards, checked against the environment

The checks below run at elaboration time and abort the build with an explicit
message if the structural invariants of the source-facing path are lost. -/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of
this project (names under `Va3`, `VasiuICM` or `RequestProject`).  Restricting
the traversal keeps the closure small and is harmless here: every forbidden
name is a project name, and project declarations can only be reached through
project declarations. -/
private partial def messingGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then messingGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => messingGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        messingGuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guard (3): the affine `Lie` keeps its affineness restriction, and the
carrier keeps its fppf / locally-free structure.**  The check below fails the
build if the type of one of these declarations stops mentioning the indicated
notion. -/

run_cmd do
  let env ← getEnv
  let mentions (n : Name) (needle : String) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "Messing carrier guard: the declaration {n} has disappeared"
    unless ((toString ci.type).splitOn needle).length > 1 do
      throwError "Messing carrier guard: the type of {n} no longer mentions `{needle}`"
  let avoids (n : Name) (needle : String) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "Messing carrier guard: the declaration {n} has disappeared"
    if ((toString ci.type).splitOn needle).length > 1 then
      throwError "Messing carrier guard: the type of {n} mentions `{needle}` again"
  mentions ``Va3.Lie.lieOfAffine "IsAffine"
  mentions ``Va3.Lie.omegaOfAffine "IsAffine"
  avoids ``Va3.Dieudonne.Messing.dMessing "IsAffine"
  mentions ``Va3.Dieudonne.Messing.dMessing "MessingVectorExtension"
  mentions ``Va3.Dieudonne.Messing.MessingVectorExtension.proj_flat "Flat"
  mentions ``Va3.Dieudonne.Messing.MessingVectorExtension.proj_surjective "Surjective"
  mentions ``Va3.Dieudonne.Messing.MessingVectorExtension.proj_locallyOfFinitePresentation
    "LocallyOfFinitePresentation"
  mentions ``Va3.Dieudonne.Messing.MessingVectorExtension.toVectorExtension
    "IsVectorGroupLocally"

/-! **Guard (1): no arbitrary vector-group class parameter.**  A parameter
`Vec : CommGroupSchemeOver S → Prop` would make `Prop` occur in the type of
`MessingVectorExtension`; the guard fails if it ever does. -/

run_cmd do
  let env ← getEnv
  let some ci := env.find? ``Va3.Dieudonne.Messing.MessingVectorExtension
    | throwError "Messing carrier guard: MessingVectorExtension has disappeared"
  if ((toString ci.type).splitOn "Prop").length > 1 then
    throwError "Messing carrier guard: MessingVectorExtension has acquired a \
      `Prop`-valued parameter — the arbitrary vector-group class is back"

/-! **Guards (2) and (5): the quarantine holds.**

The transitive project-internal dependency closure of the source-facing
declarations must contain neither the quarantined pre-5C architecture
(`LieAlgebraDatum`, `UniversalVectorExtensionTower`,
`MessingDieudonneCrystalData`) nor the `Hom`-into-Witt candidate module. -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``Va3.Dieudonne.Messing.dMessing,
     ``Va3.Dieudonne.Messing.dMessingAbelian,
     ``Va3.Dieudonne.Messing.dMessing_unique,
     ``Va3.Dieudonne.Messing.dMessingOfHom,
     ``Va3.Dieudonne.Messing.MessingVectorExtension,
     ``Va3.Dieudonne.Messing.IsUniversalMessingVectorExtension,
     ``Va3.Dieudonne.Messing.MessingCarrierExistsStatement,
     ``Va3.Dieudonne.Messing.AbelianSchemeMessingCarrierExistsStatement]
  let closure := messingGuardClosure env roots {}
  let forbidden : List Name :=
    [``Va3.Dieudonne.Messing.Quarantine.LieAlgebraDatum,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorExtensionTower,
     ``Va3.Dieudonne.Messing.Quarantine.MessingDieudonneCrystalData,
     ``Va3.Dieudonne.homWittCandidateModule,
     ``Va3.Dieudonne.perfectFieldHomWittCandidateModule]
  for n in forbidden do
    if closure.contains n then
      throwError "Messing carrier guard: the source-facing path now depends on {n}"
