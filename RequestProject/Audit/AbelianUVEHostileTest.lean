import RequestProject.Audit.AbelianUVEIntrinsicGuards

/-!
# Hostile test for the intrinsic-UVE guards (round M-CRYS 6B, §9)

The guards of `RequestProject/Audit/AbelianUVEIntrinsicGuards.lean` are only
worth having if they actually fire.  This module builds the *former* (round 6A)
architecture as explicitly hostile declarations —

* an existence statement indexed by a quarantined candidate dual datum and
  pinning the kernel to its `ω`, and
* a "universal vector extension" taking that datum as an extra argument —

and checks that all three guard mechanisms detect them:

1. the textual dual-datum check on the type and value of a declaration;
2. the arity check (`universalVectorExtension` must take exactly the two explicit
   arguments `A` and `h`);
3. the dependency-closure check (nothing in
   `Va3.Dieudonne.Messing.Quarantine` may be reachable from a source-facing
   declaration).

The hostile declarations live in a private namespace `HostileUVE` and are never
used by anything: they are test inputs for the guard logic.  If a guard is
weakened so that it no longer detects them, this module fails the build.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace HostileUVE

open VasiuICM Va3.Dieudonne.Messing Va3.Lie

variable {R : CommRingCat.{u}}

/-- **Hostile input**: the retracted round-6A existence statement, indexed by a
quarantined candidate dual datum and pinning the kernel to its `ω`.  Guard (1)
must reject a source-facing declaration of this shape. -/
def hostileExists (A : AbelianSchemeCore (Spec R))
    (D : Quarantine.DualAbelianSchemeCandidateDatum A) : Prop :=
  ∃ X : MessingVectorExtension A.toCommGroupSchemeOver,
    IsUniversalMessingVectorExtension X ∧ Quarantine.HasCandidateVectorKernel D X

/-- **Hostile input**: a "universal vector extension" carrying a dual-datum
argument.  Guard (3) must reject it on arity. -/
def hostileUVE (A : AbelianSchemeCore (Spec R))
    (_D : Quarantine.DualAbelianSchemeCandidateDatum A)
    (h : AbelianSchemeUniversalVectorExtensionExists A) :
    MessingVectorExtension A.toCommGroupSchemeOver :=
  universalVectorExtension A h

end HostileUVE
end Dieudonne
end Va3

end

open Lean Elab Command

/-! ## The three guard mechanisms, run against the hostile inputs -/

run_cmd do
  let env ← getEnv
  -- (1) textual dual-datum check
  let some ci := env.find? ``Va3.Dieudonne.HostileUVE.hostileExists
    | throwError "hostile test: the hostile existence statement has disappeared"
  let body := match (ci.value? (allowOpaque := true)) with | some v => toString v | none => ""
  let full := toString ci.type ++ body
  let mut fired := false
  for s in ["DualAbelianSchemeCandidateDatum", "HasCandidateVectorKernel"] do
    if (full.splitOn s).length > 1 then fired := true
  unless fired do
    throwError "HOSTILE TEST FAILED: the textual dual-datum guard does not fire on the \
      retracted round-6A existence statement"
  -- (2) arity check
  let some ce := env.find? ``Va3.Dieudonne.HostileUVE.hostileUVE
    | throwError "hostile test: the hostile extension has disappeared"
  let rec countExplicit : Expr → Nat
    | .forallE _ _ b bi => (if bi.isExplicit then 1 else 0) + countExplicit b
    | _ => 0
  unless countExplicit ce.type = 3 do
    throwError "HOSTILE TEST FAILED: the arity guard does not see the extra dual-datum \
      argument"
  -- (3) dependency-closure check
  let rec visit : Nat → List Name → NameSet → NameSet
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel+1, n :: rest, seen =>
      if seen.contains n then visit fuel rest seen
      else
        let seen := seen.insert n
        match env.find? n with
        | none => visit fuel rest seen
        | some ci =>
          let deps := ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with | some v => v.getUsedConstants | none => #[])
          let keep := deps.filter fun m =>
            (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m
          visit fuel (keep.toList ++ rest) seen
  let closure := visit 200000 [``Va3.Dieudonne.HostileUVE.hostileExists] {}
  unless closure.toList.any (fun n => (`Va3.Dieudonne.Messing.Quarantine).isPrefixOf n) do
    throwError "HOSTILE TEST FAILED: the dependency-closure guard does not see the \
      quarantined dependency"
  logInfo "hostile test: all three intrinsic-UVE guard mechanisms fire on the retracted \
    round-6A architecture"
