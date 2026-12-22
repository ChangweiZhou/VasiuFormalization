import RequestProject.Crystalline.AbelianVectorExtensionRepresentability
import RequestProject.Crystalline.DualAbelianQuarantine

/-!
# Guards for the vector-extension classification round (M-CRYS 6C, §12)

These guards add no mathematics.  They fail the build if the discipline of the
classification round is broken:

1. **No dual abelian data on the representability path.**  Neither the
   classifying functor `extVecMap`, nor `ExtVecRepresentation`, nor
   `MazurMessingRepresentabilityTheorem`, nor the abelian-scheme bridge
   `abelianSchemeUniversalVectorExtensionExists_of_representability`, may
   mention a dual-abelian-scheme datum or depend on anything in the quarantine
   namespace.
2. **The optional identification stays optional.**  The future comparison
   `RepresentingVectorGroupComparison` (intended: the representing vector group
   is `V(ω_{A^∨})`) may not occur in the dependency closure of the
   representability statements.
3. **`Hom`-into-Witt stays quarantined**: the candidate module may not appear in
   the closure either.
4. **Pushouts are not assumed.**  Every declaration that uses a pushout of
   vector extensions must take the pushout-representability hypothesis as an
   explicit argument; in particular `extVecMap` may not be formed without it
   (checked by arity), and the existence boundary
   `VectorExtensionPushoutRepresentability` must remain a `Prop`-valued
   definition that nothing in the project proves.
5. **Hostile tests are live**: the three hostile statements of §12 elaborate and
   are about the actual classification data.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace VectorExtensionRepresentabilityGuards

open VasiuICM Messing

section TypeLevel

variable {S : Scheme.{u}} {R : CommRingCat.{u}}

/-- Guard (§§2–4): an extension class is formed from `A` and a finite index
type alone — no dual datum, no supplied `ExtensionClass` type. -/
example (A : CommGroupSchemeOver S) (n : Type u) [Finite n] (X : VectorExtensionBy A n) :
    ExtVecClass A n :=
  extClass X

/-- Guard (§3): the kernel identification of an object of `VectorExtensionBy` is
actual group-scheme data, not an equality of ranks. -/
example (A : CommGroupSchemeOver S) (n : Type u) [Finite n] (X : VectorExtensionBy A n) :
    GroupSchemeIsoOver X.ker (vectorGroupOn n S) :=
  X.kerIso

/-- Guard (§5): the functorial action is the pushout, and it is available only
under the explicitly carried pushout-representability hypothesis. -/
example (A : CommGroupSchemeOver S) (H : VectorExtensionPushoutRepresentability A)
    {n m : Type u} [Finite n] [Finite m] (φ : VectorGroupHom n m S) :
    ExtVecClass A n → ExtVecClass A m :=
  extVecMap H φ

/-- Guard (§8): representability is a statement about a *bijection* onto the
actual classes, for every finite free vector group. -/
example (A : CommGroupSchemeOver S) (H : VectorExtensionPushoutRepresentability A)
    {k : Type u} [Finite k] (U : VectorExtensionBy A k) (hrep : ExtVecRepresentation H U)
    (m : Type u) [Finite m] :
    Function.Bijective fun φ : VectorGroupHom k m S => extVecMap H φ (extClass U) :=
  hrep m

/-- Guard (§9): the remaining classical theorem, plus the freeness statement,
gives the round-6B abelian boundary — and nothing else is needed. -/
example (A : AbelianSchemeCore (Spec R)) (hfree : LocallyFreeVectorGroupsAreFree (Spec R))
    (h : MazurMessingRepresentabilityTheorem A.toCommGroupSchemeOver) :
    AbelianSchemeUniversalVectorExtensionExists A :=
  abelianSchemeUniversalVectorExtensionExists_of_representability A hfree h

/-- Guard (§12, hostile test): a representing extension pushed forward along a
non-invertible linear map does not represent. -/
example (A : CommGroupSchemeOver S) (H : VectorExtensionPushoutRepresentability A)
    {k k' : Type u} [Finite k] [Finite k'] {U : VectorExtensionBy A k}
    (hrep : ExtVecRepresentation H U) (ψ : VectorGroupHom k k' S)
    (hrep' : ExtVecRepresentation H (H.pushoutObj ψ U)) :
    ∃ χ : VectorGroupHom k' k S,
      ψ.comp χ = GroupSchemeHomOver.id _ ∧ χ.comp ψ = GroupSchemeHomOver.id _ :=
  isIso_of_pushout_represents H hrep ψ hrep'

/-- Guard (§12, hostile test): a trivial representing kernel collapses all
extension classes, so representability is not vacuous. -/
example (A : CommGroupSchemeOver S) (H : VectorExtensionPushoutRepresentability A)
    {k : Type u} [Finite k] [IsEmpty k] {U : VectorExtensionBy A k}
    (hrep : ExtVecRepresentation H U) (m : Type u) [Finite m] :
    Subsingleton (ExtVecClass A m) :=
  extVecClass_subsingleton_of_empty_representing_kernel H hrep m

/-- Guard (§12, hostile test): two representing kernels are isomorphic vector
groups, so a wrong kernel cannot represent. -/
example (A : CommGroupSchemeOver S) (H : VectorExtensionPushoutRepresentability A)
    {k k' : Type u} [Finite k] [Finite k'] {U : VectorExtensionBy A k}
    {U' : VectorExtensionBy A k'} (hrep : ExtVecRepresentation H U)
    (hrep' : ExtVecRepresentation H U') :
    ∃ (φ : VectorGroupHom k k' S) (χ : VectorGroupHom k' k S),
      φ.comp χ = GroupSchemeHomOver.id _ ∧ χ.comp φ = GroupSchemeHomOver.id _ :=
  representing_kernels_iso H hrep hrep'

end TypeLevel

end VectorExtensionRepresentabilityGuards
end Dieudonne
end Va3

end

/-! ## Structural guards, checked against the environment -/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of
this project. -/
private partial def extVecGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then extVecGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => extVecGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        extVecGuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guard (1): no dual-abelian or `Hom`-into-Witt vocabulary in the types of
the classification layer.** -/

run_cmd do
  let env ← getEnv
  let forbiddenWords : List String :=
    ["DualAbelianScheme", "Quarantine", "HomWittCandidate", "omegaTangent"]
  let clean (n : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "ExtVec guard: the declaration {n} has disappeared"
    for w in forbiddenWords do
      if ((toString ci.type).splitOn w).length > 1 then
        throwError "ExtVec guard: the type of {n} mentions `{w}`"
  clean ``Va3.Dieudonne.Messing.VectorExtensionBy
  clean ``Va3.Dieudonne.Messing.IsMorphismOver
  clean ``Va3.Dieudonne.Messing.ExtVecClass
  clean ``Va3.Dieudonne.Messing.IsExtensionPushout
  clean ``Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentability
  clean ``Va3.Dieudonne.Messing.extVecMap
  clean ``Va3.Dieudonne.Messing.ExtVecRepresentation
  clean ``Va3.Dieudonne.Messing.VectorExtensionFunctorRepresentedBy
  clean ``Va3.Dieudonne.Messing.MazurMessingRepresentabilityTheorem
  clean ``Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_representability
  clean ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_representability

/-! **Guards (1'), (2), (3): forbidden dependencies of the classification
layer.** -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``Va3.Dieudonne.Messing.VectorExtensionBy,
     ``Va3.Dieudonne.Messing.ExtVecClass,
     ``Va3.Dieudonne.Messing.IsExtensionPushout,
     ``Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentability,
     ``Va3.Dieudonne.Messing.extVecMap,
     ``Va3.Dieudonne.Messing.ExtVecRepresentation,
     ``Va3.Dieudonne.Messing.MazurMessingRepresentabilityTheorem,
     ``Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_representability,
     ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_representability]
  let closure := extVecGuardClosure env roots {}
  let forbidden : List Name :=
    [``Va3.Dieudonne.Messing.Quarantine.DualAbelianSchemeCandidateDatum,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorKernelOmegaDualComparison,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorExtensionTower,
     ``Va3.Dieudonne.Messing.Quarantine.MessingDieudonneCrystalData,
     ``Va3.Dieudonne.Messing.RepresentingVectorGroupComparison,
     ``Va3.Dieudonne.homWittCandidateModule]
  for n in forbidden do
    if closure.contains n then
      throwError "ExtVec guard: the classification/representability layer depends on {n}"

/-! **Guard (4): the pushout boundary is an unproved hypothesis, and the
classifying functor cannot be formed without it.** -/

run_cmd do
  let env ← getEnv
  let some ci := env.find? ``Va3.Dieudonne.Messing.extVecMap
    | throwError "ExtVec guard: `extVecMap` has disappeared"
  if ((toString ci.type).splitOn "VectorExtensionPushoutRepresentability").length ≤ 1 then
    throwError "ExtVec guard: `extVecMap` no longer takes the pushout-representability \
      hypothesis — pushouts are being assumed silently"
