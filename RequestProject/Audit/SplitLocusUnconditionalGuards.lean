import RequestProject.Crystalline.FlatFppfLocalOnSource

/-!
# Hostile-audit guards for round M-CRYS 6L

These guards add no mathematics.  They fail the build if the discipline of round
M-CRYS 6L is broken.

1. **The split locus is unconditional.**  Neither the split contracted-product
   data `VectorExtensionByGroup.Splitting.inputs` nor the three split-locus
   theorems may mention either fppf-local-on-source statement
   (`FlatIsFppfLocalOnSource`, Stacks 02VL, or
   `LocallyOfFinitePresentationIsFppfLocalOnSource`, Stacks 02VM), and their
   dependency closures may not contain either of them.
2. **The auxiliary input is the minimal one**: `ContractedProductQuotient.Inputs`
   has exactly the two fields asserting flatness and local finite presentation of
   the actual descended projection.
3. **The split-locus proof is the intended one**: `Splitting.inputs` goes through
   the identification of the descended projection with the actual first
   projection of `A ×_S V`.
4. **The general formulations are still available**, both with Stacks 02VL and
   02VM assumed and with only 02VM assumed.
5. **No nonstandard axioms** in the round-6L cone.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory CartesianMonoidalCategory
open Lean Elab Command

noncomputable section

namespace Va3
namespace Dieudonne
namespace SplitLocusUnconditionalGuards

open Messing

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S} {K V : LocallyFreeVectorGroup S}
variable {X : VectorExtensionByGroup A K}

/-- Guard (2): the auxiliary input asserts flatness of the actual descended
projection. -/
example {φ : LocallyFreeVectorGroupHom K V} {D : ContractedProductQuotient X φ}
    (I : D.Inputs) : Flat D.projQ.left := I.proj_flat

/-- Guard (2): and its local finite presentation. -/
example {φ : LocallyFreeVectorGroupHom K V} {D : ContractedProductQuotient X φ}
    (I : D.Inputs) : LocallyOfFinitePresentation D.projQ.left := I.proj_lfp

/-- Guard (1): the split contracted-product data is available from the splitting
and the homomorphism alone. -/
example (σ : X.Splitting) (φ : LocallyFreeVectorGroupHom K V) :
    (σ.contractedProductQuotient φ).Inputs := σ.inputs φ

/-- Guard (3): the descended projection of the split contracted product is the
actual first projection. -/
example (σ : X.Splitting) (φ : LocallyFreeVectorGroupHom K V) :
    (σ.contractedProductQuotient φ).projQ = fst A.overObj V.toGroup.overObj :=
  σ.projQ_eq φ

/-- Guard (4): the general formulation with both descent facts assumed. -/
example {φ : LocallyFreeVectorGroupHom K V} (D : ContractedProductQuotient X φ)
    (hq : LocallyOfFinitePresentation D.q.left) (hVflat : Flat V.toGroup.hom)
    (hVlfp : LocallyOfFinitePresentation V.toGroup.hom)
    (hFlat : FlatIsFppfLocalOnSource.{u})
    (hLfp : LocallyOfFinitePresentationIsFppfLocalOnSource.{u}) : D.Inputs :=
  .of_fppfLocalOnSource D hq hVflat hVlfp hFlat hLfp

/-- Guard (4): and the general formulation with Stacks 02VL discharged. -/
example {φ : LocallyFreeVectorGroupHom K V} (D : ContractedProductQuotient X φ)
    (hq : LocallyOfFinitePresentation D.q.left) (hVflat : Flat V.toGroup.hom)
    (hVlfp : LocallyOfFinitePresentation V.toGroup.hom)
    (hLfp : LocallyOfFinitePresentationIsFppfLocalOnSource.{u}) : D.Inputs :=
  .of_lfpLocalOnSource D hq hVflat hVlfp hLfp

end SplitLocusUnconditionalGuards
end Dieudonne
end Va3

end

/-! Guard (1): no fppf-local-on-source statement occurs in the types of the
split-locus declarations. -/
run_cmd do
  let env ← getEnv
  let forbidden := ["FlatIsFppfLocalOnSource", "LocallyOfFinitePresentationIsFppfLocalOnSource"]
  for n in
      [``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.inputs,
       ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.projQ_eq,
       ``Va3.Dieudonne.Messing.contractedProductQuotients_of_split,
       ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree_of_split,
       ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentability_of_split] do
    let some ci := env.find? n
      | throwError "6L guard: the declaration {n} has disappeared"
    for w in forbidden do
      if ((toString ci.type).splitOn w).length > 1 then
        throwError "6L guard: the type of {n} mentions `{w}`"

/-! Guard (1): and neither occurs anywhere in their dependency closures. -/
run_cmd do
  let env ← getEnv
  let forbidden : List Name :=
    [``Va3.Dieudonne.Messing.FlatIsFppfLocalOnSource,
     ``Va3.Dieudonne.Messing.LocallyOfFinitePresentationIsFppfLocalOnSource]
  let rec visit (seen : NameSet) (todo : List Name) : CommandElabM NameSet := do
    match todo with
    | [] => return seen
    | n :: rest =>
      if seen.contains n then visit seen rest
      else
        let seen := seen.insert n
        if forbidden.contains n then
          throwError "6L guard: the dependency closure contains `{n}`"
        match env.find? n with
        | none => visit seen rest
        | some ci =>
          let used := ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with | some v => v.getUsedConstants | none => #[])
          visit seen (used.toList ++ rest)
  let _ ← visit {}
    [``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.inputs,
     ``Va3.Dieudonne.Messing.contractedProductQuotients_of_split,
     ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree_of_split,
     ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentability_of_split]

/-! Guard (3): the split-locus input really is proved through the identification
of the descended projection with the first projection. -/
run_cmd do
  let env ← getEnv
  let n := ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.inputs
  let m := ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.projQ_eq
  let some ci := env.find? n
    | throwError "6L guard: the declaration {n} has disappeared"
  let used := ci.type.getUsedConstants ++
    (match (ci.value? (allowOpaque := true)) with | some v => v.getUsedConstants | none => #[])
  unless used.contains m do
    throwError "6L guard: {n} no longer uses {m}"

/-! Guard (5): no nonstandard axioms in the round-6L cone. -/
run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let required : List Name :=
    [``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.projQ_eq,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.inputs,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.Inputs.of_fppfLocalOnSource,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.Inputs.of_lfpLocalOnSource,
     ``Va3.Dieudonne.Messing.contractedProductQuotients_of_split,
     ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree_of_split,
     ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentability_of_split]
  for declName in required do
    let axioms ← Lean.collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "6L guard: `{declName}` depends on the nonstandard axiom `{ax}`"
