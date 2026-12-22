import RequestProject.Crystalline.LinearVectorExtensionRepresentability
import RequestProject.Crystalline.VectorGroupFrobeniusTest
import RequestProject.Crystalline.DualAbelianQuarantine

/-!
# Guards for the source-correct (linear) vector-extension round (M-CRYS 6D, §12)

These guards add no mathematics.  They fail the build if the discipline of the
round is broken:

1. **The source-correct category is actually used.**  The kernel identification
   of a `Va3.Dieudonne.Messing.LinearVectorExtensionBy` is an actual **linear**
   isomorphism of `O_S`-module objects, morphisms lie over **linear** maps of
   vector groups, and representability is a bijection from the *linear* maps.
   Textual guards fail if any of the source-facing types stops mentioning the
   linear morphisms of vector groups.
2. **The Frobenius separation stays live.**  `VasiuICM.VectorGroup.not_isLinear_frob`
   — the theorem that makes the whole round necessary, i.e. that a homomorphism
   of the underlying group schemes of vector groups need not be linear — must
   remain in the environment.
3. **Pushouts are not assumed.**  The classifying functor `linExtVecMap` must
   take the linear pushout-representability hypothesis as an explicit argument.
4. **The comparison with the group-only boundary stays conditional.**  The
   theorem deriving the round-6B group-only existence statement from the linear
   one must carry all four hypotheses — linearisability of Messing extensions,
   automatic linearity of induced kernel maps, freeness of locally free vector
   groups, and the linear Mazur–Messing theorem — as explicit arguments.
5. **No dual-abelian data, no `Hom`-into-Witt candidate, no `ω_{A^∨}`
   comparison** may appear in the dependency closure of the linear layer.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace LinearVectorExtensionGuards

open VasiuICM Messing

section TypeLevel

variable {S : Scheme.{u}} {R : CommRingCat.{u}}

/-- Guard (§§8–11): the kernel identification of an object of the source-correct
category is an actual **linear** isomorphism of vector groups, not merely an
isomorphism of group schemes. -/
example (A : CommGroupSchemeOver S) (n : Type u) [Finite n] (X : LinearVectorExtensionBy A n) :
    LinearVectorGroupIsoOver X.ker (linVectorGroupOn n S) :=
  X.kerIso

/-- Guard (§11): the functorial action is the pushout along a **linear** map,
and it is available only under the explicitly carried linear
pushout-representability hypothesis. -/
example (A : CommGroupSchemeOver S) (H : LinearVectorExtensionPushoutRepresentability A)
    {n m : Type u} [Finite n] [Finite m] (φ : LinearVectorGroupHom n m S) :
    LinearExtVecClass A n → LinearExtVecClass A m :=
  linExtVecMap H φ

/-- Guard (§11): representability is a bijection from the **linear** maps of
vector groups onto the actual classes. -/
example (A : CommGroupSchemeOver S) (H : LinearVectorExtensionPushoutRepresentability A)
    {k : Type u} [Finite k] (U : LinearVectorExtensionBy A k)
    (hrep : LinearExtVecRepresentation H U) (m : Type u) [Finite m] :
    Function.Bijective fun φ : LinearVectorGroupHom k m S =>
      linExtVecMap H φ (linExtClass U) :=
  hrep m

/-- Guard (§13): the remaining classical theorem of the source-correct category,
plus the linear freeness statement, gives the existence of a universal linear
Messing vector extension — and nothing else is needed. -/
example (A : CommGroupSchemeOver S) (hfree : LocallyFreeLinearVectorGroupsAreFree S)
    (h : MazurMessingLinearRepresentabilityTheorem A) :
    LinearMessingUniversalVectorExtensionExistsStatement A :=
  linearMessingUniversalVectorExtensionExists_of_representability hfree h

/-- Guard (§14): the passage to the group-only boundary of round M-CRYS 6B is
conditional on the two isolated comparison statements. -/
example (A : AbelianSchemeCore (Spec R))
    (hlin : MessingVectorExtensionsAreLinear A.toCommGroupSchemeOver)
    (hker : KernelMapsOfLinearExtensionsAreLinear A.toCommGroupSchemeOver)
    (hfree : LocallyFreeLinearVectorGroupsAreFree (Spec R))
    (h : MazurMessingLinearRepresentabilityTheorem A.toCommGroupSchemeOver) :
    AbelianSchemeUniversalVectorExtensionExists A :=
  abelianSchemeUniversalVectorExtensionExists_of_linearRepresentability A hlin hker hfree h

/-- Guard (§12, hostile test): two representing kernels of the source-correct
category are isomorphic **as `O_S`-modules**. -/
example (A : CommGroupSchemeOver S) (H : LinearVectorExtensionPushoutRepresentability A)
    {k k' : Type u} [Finite k] [Finite k'] {U : LinearVectorExtensionBy A k}
    {U' : LinearVectorExtensionBy A k'} (hrep : LinearExtVecRepresentation H U)
    (hrep' : LinearExtVecRepresentation H U') :
    ∃ (φ : LinearVectorGroupHom k k' S) (χ : LinearVectorGroupHom k' k S),
      φ.comp χ = LinearVectorGroupHomOver.id _ ∧
        χ.comp φ = LinearVectorGroupHomOver.id _ :=
  linear_representing_kernels_iso H hrep hrep'

/-- Guard (§12, hostile test): a representing extension pushed forward along a
non-invertible linear map does not represent. -/
example (A : CommGroupSchemeOver S) (H : LinearVectorExtensionPushoutRepresentability A)
    {k k' : Type u} [Finite k] [Finite k'] {U : LinearVectorExtensionBy A k}
    (hrep : LinearExtVecRepresentation H U) (ψ : LinearVectorGroupHom k k' S)
    (hrep' : LinearExtVecRepresentation H (H.pushoutObj ψ U)) :
    ∃ χ : LinearVectorGroupHom k' k S,
      ψ.comp χ = LinearVectorGroupHomOver.id _ ∧
        χ.comp ψ = LinearVectorGroupHomOver.id _ :=
  linear_isIso_of_pushout_represents H hrep ψ hrep'

/-- Guard (§12, hostile test): a trivial representing kernel would collapse all
classes of the source-correct category. -/
example (A : CommGroupSchemeOver S) (H : LinearVectorExtensionPushoutRepresentability A)
    {k : Type u} [Finite k] [IsEmpty k] {U : LinearVectorExtensionBy A k}
    (hrep : LinearExtVecRepresentation H U) (m : Type u) [Finite m] :
    Subsingleton (LinearExtVecClass A m) :=
  linearExtVecClass_subsingleton_of_empty_representing_kernel H hrep m

/-- Guard (§15): the pushout along a linear **isomorphism** is available with no
hypothesis at all — it is not routed through the pushout boundary. -/
example (A : CommGroupSchemeOver S) {n m : Type u} [Finite n] [Finite m]
    (X : LinearVectorExtensionBy A n)
    (e : LinearVectorGroupIsoOver (linVectorGroupOn n S) (linVectorGroupOn m S)) :
    IsLinearExtensionPushout e.toLinearVectorGroupHomOver X (linTransport X e) (𝟙 _) :=
  isLinearExtensionPushout_linTransport X e

/-- Guard (§15): transport of classes along a linear isomorphism is a bijection,
again with no hypothesis. -/
example (A : CommGroupSchemeOver S) {n m : Type u} [Finite n] [Finite m]
    (e : LinearVectorGroupIsoOver (linVectorGroupOn n S) (linVectorGroupOn m S)) :
    Function.Bijective (linExtClassTransport (A := A) e) :=
  linExtClassTransport_bijective e

end TypeLevel

end LinearVectorExtensionGuards
end Dieudonne
end Va3

end

/-! ## Structural guards, checked against the environment -/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of
this project. -/
private partial def linVecGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then linVecGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => linVecGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        linVecGuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guard (1): the source-facing declarations really live in the linear
category.** -/

run_cmd do
  let env ← getEnv
  let linear (n : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "Linear ExtVec guard: the declaration {n} has disappeared"
    let printed := toString ci.type ++
      (match (ci.value? (allowOpaque := true)) with | some v => toString v | none => "")
    if (printed.splitOn "LinearVectorGroupHom").length ≤ 1 then
      throwError "Linear ExtVec guard: {n} no longer mentions the linear morphisms of \
        vector groups — the group-only category is creeping back in"
  linear ``Va3.Dieudonne.Messing.IsLinearMorphismOver
  linear ``Va3.Dieudonne.Messing.IsLinearExtensionPushout
  linear ``Va3.Dieudonne.Messing.LinearVectorExtensionPushoutRepresentability
  linear ``Va3.Dieudonne.Messing.linExtVecMap
  linear ``Va3.Dieudonne.Messing.LinearExtVecRepresentation
  linear ``Va3.Dieudonne.Messing.KernelMapsOfLinearExtensionsAreLinear
  let some kerIso := env.find? ``Va3.Dieudonne.Messing.LinearVectorExtensionBy.kerIso
    | throwError "Linear ExtVec guard: the kernel identification has disappeared"
  if ((toString kerIso.type).splitOn "LinearVectorGroupIsoOver").length ≤ 1 then
    throwError "Linear ExtVec guard: the kernel identification of \
      `LinearVectorExtensionBy` is no longer a linear isomorphism"

/-! **Guard (2): the Frobenius separation, which is what makes the round
necessary, is still in the environment.** -/

run_cmd do
  let env ← getEnv
  if (env.find? ``VasiuICM.VectorGroup.not_isLinear_frob).isNone then
    throwError "Linear ExtVec guard: `VectorGroup.not_isLinear_frob` has disappeared — \
      the justification of the source-correct category is gone"

/-! **Guard (3): pushouts are not assumed silently.** -/

run_cmd do
  let env ← getEnv
  let some ci := env.find? ``Va3.Dieudonne.Messing.linExtVecMap
    | throwError "Linear ExtVec guard: `linExtVecMap` has disappeared"
  if ((toString ci.type).splitOn "LinearVectorExtensionPushoutRepresentability").length ≤ 1 then
    throwError "Linear ExtVec guard: `linExtVecMap` no longer takes the linear \
      pushout-representability hypothesis — pushouts are being assumed silently"

/-! **Guard (4): the comparison with the group-only boundary stays
conditional.** -/

run_cmd do
  let env ← getEnv
  let needed : List String :=
    ["MessingVectorExtensionsAreLinear", "KernelMapsOfLinearExtensionsAreLinear",
     "LocallyFreeLinearVectorGroupsAreFree", "MazurMessingLinearRepresentabilityTheorem"]
  for n in [``Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_linearRepresentability,
      ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_linearRepresentability]
      do
    let some ci := env.find? n
      | throwError "Linear ExtVec guard: the declaration {n} has disappeared"
    for w in needed do
      if ((toString ci.type).splitOn w).length ≤ 1 then
        throwError "Linear ExtVec guard: {n} no longer carries the hypothesis `{w}`"

/-! **Guard (5): forbidden dependencies of the linear layer.** -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``Va3.Dieudonne.Messing.LinearVectorExtensionBy,
     ``Va3.Dieudonne.Messing.LinearExtVecClass,
     ``Va3.Dieudonne.Messing.IsLinearExtensionPushout,
     ``Va3.Dieudonne.Messing.LinearVectorExtensionPushoutRepresentability,
     ``Va3.Dieudonne.Messing.linExtVecMap,
     ``Va3.Dieudonne.Messing.LinearExtVecRepresentation,
     ``Va3.Dieudonne.Messing.MazurMessingLinearRepresentabilityTheorem,
     ``Va3.Dieudonne.Messing.linearMessingUniversalVectorExtensionExists_of_representability,
     ``Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_linearRepresentability]
  let closure := linVecGuardClosure env roots {}
  let forbidden : List Name :=
    [``Va3.Dieudonne.Messing.Quarantine.DualAbelianSchemeCandidateDatum,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorKernelOmegaDualComparison,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorExtensionTower,
     ``Va3.Dieudonne.Messing.Quarantine.MessingDieudonneCrystalData,
     ``Va3.Dieudonne.Messing.RepresentingVectorGroupComparison,
     ``Va3.Dieudonne.homWittCandidateModule]
  for n in forbidden do
    if closure.contains n then
      throwError "Linear ExtVec guard: the source-correct layer depends on {n}"
