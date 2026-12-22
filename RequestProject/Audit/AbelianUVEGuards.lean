import RequestProject.Crystalline.DualAbelianQuarantine

/-!
# Guards for the abelian-scheme universal vector extension
(rounds M-CRYS 6A / 6B)

These guards add no mathematics.  They fail the build if the discipline of the
universal-vector-extension rounds is broken:

1. **No affineness** (6A §6).  None of the declarations of the
   universal-vector-extension layer — the existence boundary, the extension
   itself, its universality and kernel clauses, the carrier, the base-change
   comparison, the dual Lie sequence — may mention `IsAffine`.  In particular the
   retracted predicate
   `Va3.Dieudonne.Messing.UniversalVectorExtensionTotalSpaceAffine` may not
   reappear in their transitive dependency closure.
2. **No arbitrary `Vec`, no `Hom`-into-Witt candidate, no quarantined
   universal-extension tower** (6A §5).  The extension produced is a
   `MessingVectorExtension`, whose kernel class is the intrinsic
   `VasiuICM.IsVectorGroupLocally`; the quarantined class-parameter architecture
   must stay unreachable.
3. **Base change is isolated** (6A §8).  The existence boundary may not depend on
   the base-change statement.

Guards (3) and (4) of round M-CRYS 6A — which *required* the existence boundary
to mention `DualAbelianSchemeDatum` and `HasCanonicalVectorKernel` — have been
**retracted** by round M-CRYS 6B: the datum was not a dual abelian scheme, and
the source-facing existence theorem must be intrinsic in `A`.  The replacement
guards, which now forbid exactly what the retracted ones demanded, are in
`RequestProject/Audit/AbelianUVEIntrinsicGuards.lean`.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace AbelianUVEGuards

open VasiuICM Messing Va3.Lie

/-! ## 1. Type-level guards -/

section TypeLevel

variable {R : CommRingCat.{u}}

/-- Guard (§6, hostile test): the actual universal vector extension of an actual
abelian scheme is formed with **no** `IsAffine` instance anywhere in scope —
neither on `A.carrier` nor on the total space `E(A).carrier` — and with no dual
datum. -/
example (A : AbelianSchemeCore (Spec R)) (h : AbelianSchemeUniversalVectorExtensionExists A) :
    MessingVectorExtension A.toCommGroupSchemeOver :=
  universalVectorExtension A h

/-- Guard (§7): the carrier `D_Messing(A) = Lie(E(A))^∨` is an actual
`R`-module, again with no affineness. -/
example (A : AbelianSchemeCore (Spec R)) (h : AbelianSchemeUniversalVectorExtensionExists A) :
    Module R (dMessingAbelianUVE A h) :=
  inferInstance

/-- Guard (6B §4): the kernel of the produced extension is an actual vector
group, as a property of the object. -/
example (A : AbelianSchemeCore (Spec R)) (h : AbelianSchemeUniversalVectorExtensionExists A) :
    IsVectorGroupLocally (universalVectorKernel A h) :=
  isVectorGroupLocally_universalVectorKernel A h

/-- Guard (§5): the projection of the produced extension is an actual fppf
cover — the exactness is a property of the actual object, not an extra
hypothesis. -/
example (A : AbelianSchemeCore (Spec R)) (h : AbelianSchemeUniversalVectorExtensionExists A) :
    IsFppfCoverMorphism (universalVectorExtension A h).proj.left :=
  isFppfCover_proj_universalVectorExtension A h

/-- Guard (6B §7): the source-facing sequence is typed on the actual objects
`ω_A`, `D_Messing(A)` and `Lie(ker E(A))^∨` — no dual abelian scheme. -/
example (A : AbelianSchemeCore (Spec R)) (h : AbelianSchemeUniversalVectorExtensionExists A) :
    Prop :=
  ∃ (inj : omegaTangent R A.toCommGroupSchemeOver →ₗ[R] dMessingAbelianUVE A h)
    (pr : dMessingAbelianUVE A h →ₗ[R] Module.Dual R (universalVectorKernelModule A h)),
    Function.Injective inj ∧ Function.Exact inj pr ∧ Function.Surjective pr

end TypeLevel

end AbelianUVEGuards
end Dieudonne
end Va3

end

/-! ## 2. Structural guards, checked against the environment -/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of
this project. -/
private partial def abelianUVEGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then abelianUVEGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => abelianUVEGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        abelianUVEGuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guard (1): the universal-extension layer must not mention `IsAffine`.** -/

run_cmd do
  let env ← getEnv
  let forbidsAffine (n : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "abelian UVE guard: the declaration {n} has disappeared"
    if ((toString ci.type).splitOn "IsAffine").length > 1 then
      throwError "abelian UVE guard: the type of {n} mentions `IsAffine` — the affineness \
        requirement retracted in round M-CRYS 5D has returned"
  forbidsAffine ``Va3.Dieudonne.Messing.AbelianSchemeUniversalVectorExtensionExists
  forbidsAffine ``Va3.Dieudonne.Messing.universalVectorExtension
  forbidsAffine ``Va3.Dieudonne.Messing.isUniversal_universalVectorExtension
  forbidsAffine ``Va3.Dieudonne.Messing.universalVectorKernel
  forbidsAffine ``Va3.Dieudonne.Messing.universalVectorKernelModule
  forbidsAffine ``Va3.Dieudonne.Messing.isVectorGroupLocally_universalVectorKernel
  forbidsAffine ``Va3.Dieudonne.Messing.dMessingAbelianUVE
  forbidsAffine ``Va3.Dieudonne.Messing.UniversalVectorExtensionBaseChangeStatement
  forbidsAffine ``Va3.Dieudonne.Messing.dMessingAbelianUVE_baseChange
  forbidsAffine ``Va3.Dieudonne.Messing.LieOfExtensionExactStatement
  forbidsAffine ``Va3.Dieudonne.Messing.intrinsicDualLieSequence_of_abelianUVE
  forbidsAffine ``Va3.Dieudonne.Messing.Quarantine.DualAbelianSchemeCandidateDatum
  forbidsAffine ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorKernelOmegaDualComparison
  forbidsAffine ``Va3.Dieudonne.Messing.Quarantine.hodgeSequence_of_dualComparison
  forbidsAffine ``Va3.Lie.omegaTangent

/-! **Guards (1'), (2): forbidden dependencies of the universal-extension
layer.** -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``Va3.Dieudonne.Messing.AbelianSchemeUniversalVectorExtensionExists,
     ``Va3.Dieudonne.Messing.universalVectorExtension,
     ``Va3.Dieudonne.Messing.universalVectorKernel,
     ``Va3.Dieudonne.Messing.dMessingAbelianUVE,
     ``Va3.Dieudonne.Messing.dMessingAbelianUVE_baseChange,
     ``Va3.Dieudonne.Messing.intrinsicDualLieSequence_of_abelianUVE,
     ``Va3.Dieudonne.Messing.Quarantine.hodgeSequence_of_dualComparison,
     ``Va3.Lie.omegaTangent]
  let closure := abelianUVEGuardClosure env roots {}
  let forbidden : List Name :=
    [``Va3.Dieudonne.Messing.UniversalVectorExtensionTotalSpaceAffine,
     ``Va3.Lie.lieOfAffine,
     ``Va3.Lie.omegaOfAffine,
     ``Va3.Lie.AffineCoords.coordAug,
     ``Va3.Lie.AffineCoords.lieOfCoordinateRing,
     ``Va3.Dieudonne.Messing.Quarantine.LieAlgebraDatum,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorExtensionTower,
     ``Va3.Dieudonne.Messing.Quarantine.MessingDieudonneCrystalData,
     ``Va3.Dieudonne.homWittCandidateModule]
  for n in forbidden do
    if closure.contains n then
      throwError "abelian UVE guard: the universal-extension layer depends on {n}"

/-! **Guard (3): base change is isolated from existence.** -/

run_cmd do
  let env ← getEnv
  let closure := abelianUVEGuardClosure env
    [``Va3.Dieudonne.Messing.AbelianSchemeUniversalVectorExtensionExists] {}
  if closure.contains ``Va3.Dieudonne.Messing.UniversalVectorExtensionBaseChangeStatement then
    throwError "abelian UVE guard: the base-change statement has been folded into the \
      existence boundary"
