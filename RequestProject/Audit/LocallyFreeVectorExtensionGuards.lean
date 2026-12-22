import RequestProject.Crystalline.AbelianVectorExtensionRepresentability
import RequestProject.Crystalline.DualAbelianQuarantine

/-!
# Guards for the locally free classification round (M-CRYS 6D, §8)

These guards add no mathematics.  They fail the build if the discipline of
round M-CRYS 6D is broken:

1. **No global-freeness bridge on the corrected path.**  Neither the type nor
   the dependency closure of the corrected source-facing bridge
   `abelianSchemeUniversalVectorExtensionExists_of_representabilityLocallyFree`
   (nor of `messingUniversalVectorExtensionExists_of_representabilityLocallyFree`,
   `isUniversal_of_extVecRepresentationLocallyFree`,
   `MazurMessingRepresentabilityTheoremLocallyFree`) may mention
   `LocallyFreeVectorGroupsAreFree`.  A hostile declaration that reintroduces
   `hfree : LocallyFreeVectorGroupsAreFree S` into the corrected bridge makes
   this guard fail.
2. **The classification really is indexed by the actual source category.**  The
   objects of the corrected classification are `LocallyFreeVectorGroup`s, i.e.
   actual group schemes carrying `IsVectorGroupLocally`; the guard checks that
   `LocallyFreeVectorGroup` occurs in the types of the corrected statements and
   that the carrier of the structure is an actual `CommGroupSchemeOver` with an
   actual `IsVectorGroupLocally` field.
3. **The finite free category is not relabelled as the full one.**  The
   corrected statements may not be indexed by a finite index type: neither
   `vectorGroupOn` nor `affineSpaceGroup` may occur in the types of
   `ExtVecRepresentationLocallyFree`,
   `VectorExtensionPushoutRepresentabilityLocallyFree` or
   `MazurMessingRepresentabilityTheoremLocallyFree`.
4. **Pushouts are still not assumed**: the corrected classifying functor
   `extVecMapLF` must keep taking the (locally free) pushout-representability
   hypothesis as an explicit argument.
5. **No dual-abelian / `Hom`-into-Witt / `ω_{A^∨}` material** enters the
   dependency closure of the corrected path.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace LocallyFreeVectorExtensionGuards

open VasiuICM Messing

section TypeLevel

variable {S : Scheme.{u}} {R : CommRingCat.{u}}

/-- Guard (2): an object of the classification category is an actual group
scheme together with an actual `IsVectorGroupLocally` proof. -/
example (K : LocallyFreeVectorGroup S) : IsVectorGroupLocally K.toGroup :=
  K.isVectorGroupLocally

/-- Guard (2): morphisms are actual homomorphisms of group schemes, not
matrices and not module maps. -/
example (K V : LocallyFreeVectorGroup S) (φ : LocallyFreeVectorGroupHom K V) :
    GroupSchemeHomOver K.toGroup V.toGroup := φ

/-- Guard (2): the kernel identification of an object of
`VectorExtensionByGroup` is actual group-scheme data. -/
example (A : CommGroupSchemeOver S) (K : LocallyFreeVectorGroup S)
    (X : VectorExtensionByGroup A K) : GroupSchemeIsoOver X.ker K.toGroup :=
  X.kerIso

/-- Guard (2): **every** Messing extension is an object of the corrected
classification, through its own kernel — this is what makes the global-freeness
bridge unnecessary. -/
example (A : CommGroupSchemeOver S) (Y : MessingVectorExtension A) :
    VectorExtensionByGroup A ⟨Y.ker, Y.ker_isVectorGroupLocally⟩ :=
  Y.toByGroup

/-- Guard (4): the corrected functorial action is the pushout, available only
under the explicitly carried locally free pushout hypothesis. -/
example (A : CommGroupSchemeOver S)
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    {K V : LocallyFreeVectorGroup S} (φ : LocallyFreeVectorGroupHom K V) :
    ExtVecClassLF A K → ExtVecClassLF A V :=
  extVecMapLF H φ

/-- Guard (2)/(3): representability is a bijection onto the actual classes for
**every** locally free vector group, not only for the free ones. -/
example (A : CommGroupSchemeOver S)
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    {K : LocallyFreeVectorGroup S} (U : VectorExtensionByGroup A K)
    (hrep : ExtVecRepresentationLocallyFree H U) (V : LocallyFreeVectorGroup S) :
    Function.Bijective
      fun φ : LocallyFreeVectorGroupHom K V => extVecMapLF H φ (extClassLF U) :=
  hrep V

/-- Guard (1): the corrected abelian bridge takes the corrected representability
theorem and **nothing else** — in particular no freeness hypothesis. -/
example (A : AbelianSchemeCore (Spec R))
    (h : MazurMessingRepresentabilityTheoremLocallyFree A.toCommGroupSchemeOver) :
    AbelianSchemeUniversalVectorExtensionExists A :=
  abelianSchemeUniversalVectorExtensionExists_of_representabilityLocallyFree A h

/-- Guard (§10): the finite free development of round 6C is retained, as a
specialization of the corrected one. -/
example (A : CommGroupSchemeOver S)
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A) {k : Type u} [Finite k]
    (U : VectorExtensionBy A k) (hrep : ExtVecRepresentationLocallyFree H U.toByGroup) :
    ExtVecRepresentation H.toFinFree U :=
  extVecRepresentation_of_locallyFree H U hrep

end TypeLevel

end LocallyFreeVectorExtensionGuards
end Dieudonne
end Va3

end

/-! ## Structural guards, checked against the environment -/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of
this project. -/
private partial def lfVecGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then lfVecGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => lfVecGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        lfVecGuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guard (1): the corrected path never mentions the global-freeness
statement, and (3) it is not the finite free category in disguise.** -/

run_cmd do
  let env ← getEnv
  let checkType (n : Name) (words : List String) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "locally free guard: the declaration {n} has disappeared"
    for w in words do
      if ((toString ci.type).splitOn w).length > 1 then
        throwError "locally free guard: the type of {n} mentions `{w}`"
  -- (1) no global-freeness bridge anywhere on the corrected path
  let freeness := ["LocallyFreeVectorGroupsAreFree"]
  checkType ``Va3.Dieudonne.Messing.VectorExtensionByGroup freeness
  checkType ``Va3.Dieudonne.Messing.IsMorphismOverLF freeness
  checkType ``Va3.Dieudonne.Messing.ExtVecClassLF freeness
  checkType ``Va3.Dieudonne.Messing.IsExtensionPushoutLF freeness
  checkType ``Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentabilityLocallyFree freeness
  checkType ``Va3.Dieudonne.Messing.extVecMapLF freeness
  checkType ``Va3.Dieudonne.Messing.ExtVecRepresentationLocallyFree freeness
  checkType ``Va3.Dieudonne.Messing.MazurMessingRepresentabilityTheoremLocallyFree freeness
  checkType ``Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree freeness
  checkType
    ``Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_representabilityLocallyFree
    freeness
  checkType
    ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_representabilityLocallyFree
    freeness
  -- (3) the corrected statements are not indexed by finite free vector groups
  let free := ["vectorGroupOn", "affineSpaceGroup"]
  checkType ``Va3.Dieudonne.Messing.LocallyFreeVectorGroup free
  checkType ``Va3.Dieudonne.Messing.VectorExtensionByGroup free
  checkType ``Va3.Dieudonne.Messing.ExtVecRepresentationLocallyFree free
  checkType ``Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentabilityLocallyFree free
  checkType ``Va3.Dieudonne.Messing.MazurMessingRepresentabilityTheoremLocallyFree free
  checkType
    ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_representabilityLocallyFree
    free

/-! **Guard (1'), (5): forbidden dependencies of the corrected path.** -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``Va3.Dieudonne.Messing.LocallyFreeVectorGroup,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup,
     ``Va3.Dieudonne.Messing.ExtVecClassLF,
     ``Va3.Dieudonne.Messing.IsExtensionPushoutLF,
     ``Va3.Dieudonne.Messing.VectorExtensionPushoutRepresentabilityLocallyFree,
     ``Va3.Dieudonne.Messing.extVecMapLF,
     ``Va3.Dieudonne.Messing.ExtVecRepresentationLocallyFree,
     ``Va3.Dieudonne.Messing.MazurMessingRepresentabilityTheoremLocallyFree,
     ``Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree,
     ``Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_representabilityLocallyFree,
     ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_representabilityLocallyFree]
  let closure := lfVecGuardClosure env roots {}
  let forbidden : List Name :=
    [``Va3.Dieudonne.Messing.LocallyFreeVectorGroupsAreFree,
     ``Va3.Dieudonne.Messing.Quarantine.DualAbelianSchemeCandidateDatum,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorKernelOmegaDualComparison,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorExtensionTower,
     ``Va3.Dieudonne.Messing.Quarantine.MessingDieudonneCrystalData,
     ``Va3.Dieudonne.Messing.RepresentingVectorGroupComparison,
     ``Va3.Dieudonne.homWittCandidateModule]
  for n in forbidden do
    if closure.contains n then
      throwError "locally free guard: the corrected representability layer depends on {n}"

/-! **Guard (4): the corrected classifying functor still carries the pushout
hypothesis, and the corrected representability statement still quantifies over
the actual locally free objects.** -/

run_cmd do
  let env ← getEnv
  let some ci := env.find? ``Va3.Dieudonne.Messing.extVecMapLF
    | throwError "locally free guard: `extVecMapLF` has disappeared"
  if ((toString ci.type).splitOn "VectorExtensionPushoutRepresentabilityLocallyFree").length ≤ 1
    then
    throwError "locally free guard: `extVecMapLF` no longer takes the pushout-representability \
      hypothesis — pushouts are being assumed silently"
  let some cr := env.find? ``Va3.Dieudonne.Messing.ExtVecRepresentationLocallyFree
    | throwError "locally free guard: `ExtVecRepresentationLocallyFree` has disappeared"
  if ((toString cr.type).splitOn "LocallyFreeVectorGroup").length ≤ 1 then
    throwError "locally free guard: `ExtVecRepresentationLocallyFree` no longer quantifies over \
      actual locally free vector groups"
