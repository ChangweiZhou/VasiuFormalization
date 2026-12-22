import RequestProject.Audit.AbelianUVEGuards

/-!
# Intrinsic-UVE guards (round M-CRYS 6B, §10)

These guards add no mathematics.  They fail the build if the source-fidelity
correction of round M-CRYS 6B is undone, i.e. if the under-determined
"dual abelian scheme" datum returns to the source path.  Concretely they fail if:

1. the source-facing existence statement
   `Va3.Dieudonne.Messing.AbelianSchemeUniversalVectorExtensionExists` mentions a
   dual-abelian-scheme datum (of either the round-6A name or the quarantined 6B
   name), or depends on anything in the quarantine namespace;
2. `Va3.Dieudonne.Messing.dMessingAbelianUVE` mentions or depends on such a
   datum;
3. `Va3.Dieudonne.Messing.universalVectorExtension` takes a dual-datum argument
   (checked both textually on its type and by arity: it must take exactly the
   two explicit arguments `A` and `h`, besides the implicit base ring);
4. a canonical-vector-kernel clause is required for existence (the existence
   statement may not mention one, and must be *definitionally* the intrinsic
   Messing boundary);
5. the source-facing dual Lie sequence
   `intrinsicDualLieSequence_of_abelianUVE` identifies the universal kernel with
   `ω_{A^∨}`: it may not mention any dual abelian scheme, while the version that
   does — `Quarantine.hodgeSequence_of_dualComparison` — must carry the separate
   duality comparison premise
   `Quarantine.UniversalVectorKernelOmegaDualComparison` in its type.

The no-affineness, no-`Hom`-into-Witt and no-UVE-tower guards of the previous
rounds are retained in `RequestProject/Audit/AbelianUVEGuards.lean`, which this
module imports.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace AbelianUVEIntrinsicGuards

open VasiuICM Messing Va3.Lie

section TypeLevel

variable {R : CommRingCat.{u}}

/-- Guard (6B §1): the source-facing existence statement is *the* Messing
carrier boundary, with no dual datum and no extra clause — checked by `rfl`. -/
example (A : AbelianSchemeCore (Spec R)) :
    AbelianSchemeUniversalVectorExtensionExists A
      = MessingCarrierExistsStatement A.toCommGroupSchemeOver := rfl

/-- Guard (6B §2): `E(A)` is produced from `A` and the intrinsic existence proof
alone. -/
example (A : AbelianSchemeCore (Spec R)) (h : AbelianSchemeUniversalVectorExtensionExists A) :
    MessingVectorExtension A.toCommGroupSchemeOver :=
  universalVectorExtension A h

/-- Guard (6B §§3–4): the carrier and the universal kernel module are formed
from `A` and `h` only. -/
example (A : AbelianSchemeCore (Spec R)) (h : AbelianSchemeUniversalVectorExtensionExists A) :
    Type u × Type u :=
  (dMessingAbelianUVE A h, universalVectorKernelModule A h)

/-- Guard (6B §9, hostile test): a candidate dual datum exists for *every*
abelian scheme, and in particular `A` is a candidate dual of itself — so the
quarantined datum carries no duality information and could not have pinned the
kernel down. -/
example (A : AbelianSchemeCore (Spec R)) :
    Quarantine.DualAbelianSchemeCandidateExists A :=
  Quarantine.dualAbelianSchemeCandidateExists A

/-- Guard (6B §9, hostile test): the source-facing existence statement is one
and the same proposition for all candidate data — it has no slot to inspect one
in. -/
example (A : AbelianSchemeCore (Spec R))
    (_D₁ _D₂ : Quarantine.DualAbelianSchemeCandidateDatum A) :
    AbelianSchemeUniversalVectorExtensionExists A
      ↔ AbelianSchemeUniversalVectorExtensionExists A :=
  Iff.rfl

end TypeLevel

end AbelianUVEIntrinsicGuards
end Dieudonne
end Va3

end

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of
this project. -/
private partial def intrinsicUVEClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then intrinsicUVEClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => intrinsicUVEClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        intrinsicUVEClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-- The source-facing declarations of round M-CRYS 6B: none of them may see a
dual abelian scheme, of either the retracted or the quarantined kind. -/
private def intrinsicUVESourceFacing : List Name :=
  [``Va3.Dieudonne.Messing.AbelianSchemeUniversalVectorExtensionExists,
   ``Va3.Dieudonne.Messing.universalVectorExtension,
   ``Va3.Dieudonne.Messing.isUniversal_universalVectorExtension,
   ``Va3.Dieudonne.Messing.universalVectorKernel,
   ``Va3.Dieudonne.Messing.universalVectorKernelModule,
   ``Va3.Dieudonne.Messing.isVectorGroupLocally_universalVectorKernel,
   ``Va3.Dieudonne.Messing.dMessingAbelianUVE,
   ``Va3.Dieudonne.Messing.dMessingAbelianUVE_unique,
   ``Va3.Dieudonne.Messing.UniversalVectorExtensionBaseChangeStatement,
   ``Va3.Dieudonne.Messing.dMessingAbelianUVE_baseChange,
   ``Va3.Dieudonne.Messing.intrinsicDualLieSequence_of_abelianUVE]

/-! **Guards (1), (2), (5): no dual datum on the source path, textually.** -/

run_cmd do
  let env ← getEnv
  let forbiddenText : List String :=
    ["DualAbelianSchemeDatum", "DualAbelianSchemeCandidateDatum",
     "HasCanonicalVectorKernel", "HasCandidateVectorKernel",
     "canonicalVectorKernelModule", "candidateOmega"]
  for n in intrinsicUVESourceFacing do
    let some ci := env.find? n
      | throwError "intrinsic UVE guard: the source-facing declaration {n} has disappeared"
    let body := match (ci.value? (allowOpaque := true)) with | some v => toString v | none => ""
    let full := toString ci.type ++ body
    for s in forbiddenText do
      if (full.splitOn s).length > 1 then
        throwError "intrinsic UVE guard: the source-facing declaration {n} mentions {s} — \
          the under-determined dual-abelian-scheme architecture retracted in round \
          M-CRYS 6B has returned to the source path"

/-! **Guards (1), (2), (5): no dual datum on the source path, structurally.**

Nothing in the quarantine namespace, and no comparison-only declaration, may
enter the transitive dependency closure of the source-facing layer. -/

run_cmd do
  let env ← getEnv
  let closure := intrinsicUVEClosure env intrinsicUVESourceFacing {}
  for n in closure.toList do
    if (`Va3.Dieudonne.Messing.Quarantine).isPrefixOf n then
      throwError "intrinsic UVE guard: the source-facing universal-extension layer depends \
        on the quarantined declaration {n}"

/-! **Guard (3): `universalVectorExtension` takes no dual-datum argument.**

Its type must be `∀ {R} (A) (h), MessingVectorExtension …`: exactly two explicit
arguments after the implicit base ring. -/

run_cmd do
  let env ← getEnv
  let some ci := env.find? ``Va3.Dieudonne.Messing.universalVectorExtension
    | throwError "intrinsic UVE guard: `universalVectorExtension` has disappeared"
  let rec countExplicit : Expr → Nat
    | .forallE _ _ b bi => (if bi.isExplicit then 1 else 0) + countExplicit b
    | _ => 0
  let n := countExplicit ci.type
  unless n = 2 do
    throwError "intrinsic UVE guard: `universalVectorExtension` takes {n} explicit \
      arguments; it must take exactly two, the abelian scheme `A` and the intrinsic \
      existence proof `h` — a dual presentation argument has been reintroduced"

/-! **Guard (4): existence does not require a canonical-kernel clause.**

The existence statement must unfold to the intrinsic Messing boundary; this is
checked by elaborating the `rfl` proof of the definitional equality. -/

run_cmd do
  let env ← getEnv
  let some _ := env.find? ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_eq
    | throwError "intrinsic UVE guard: the identification of the abelian-facing existence \
        name with the intrinsic Messing boundary has disappeared"
  let some ci := env.find? ``Va3.Dieudonne.Messing.AbelianSchemeUniversalVectorExtensionExists
    | throwError "intrinsic UVE guard: the existence boundary has disappeared"
  let body := match (ci.value? (allowOpaque := true)) with | some v => toString v | none => ""
  if ((toString ci.type ++ body).splitOn "IsVectorGroup").length > 1 then
    throwError "intrinsic UVE guard: the existence boundary constrains the kernel by hand; \
      the kernel condition must come from `MessingVectorExtension` itself"

/-! **Guard (5): the duality comparison is separate and premised.** -/

run_cmd do
  let env ← getEnv
  let some ci := env.find? ``Va3.Dieudonne.Messing.Quarantine.hodgeSequence_of_dualComparison
    | throwError "intrinsic UVE guard: the comparison form of the Hodge sequence has \
        disappeared"
  unless ((toString ci.type).splitOn "UniversalVectorKernelOmegaDualComparison").length > 1 do
    throwError "intrinsic UVE guard: the Hodge sequence with `Lie(A^∨)` as its terminal \
      term no longer carries the separate duality-comparison premise"
  let some cc := env.find? ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorKernelOmegaDualComparison
    | throwError "intrinsic UVE guard: the kernel/omega duality comparison target has \
        disappeared"
  let closure := intrinsicUVEClosure env
    [``Va3.Dieudonne.Messing.universalVectorExtension,
     ``Va3.Dieudonne.Messing.universalVectorKernel] {}
  if closure.contains cc.name then
    throwError "intrinsic UVE guard: the duality comparison is being used to construct \
      `E(A)` or its kernel; it is comparison-only"
