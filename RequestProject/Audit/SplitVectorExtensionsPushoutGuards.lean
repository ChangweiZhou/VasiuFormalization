import RequestProject.Crystalline.SplitVectorExtensionsPushout

/-!
# Hostile-audit guards for round M-CRYS 6H-2

These guards add no mathematics.  They fail the build if the discipline of round
M-CRYS 6H-2 is broken.

1. **The split-locus hypothesis is about bare sections**: it is satisfied by an
   actual `Splitting`, whose only clause is that it is a section of the actual
   projection; no group-homomorphism condition may creep in.
2. **The conclusions are the actual round-6D and round-6C boundaries**, not
   restated weakenings, and they are obtained through the actual round-6E input.
3. **The triviality criterion is a genuine biconditional**, and both of its sides
   are inhabited on the trivial extension, so it is not vacuous.
4. **The comparison morphism of a homomorphic splitting is an actual isomorphism**
   with an actual two-sided inverse.
5. **No effectivity input in the `HomSplitting` cone**: the triviality criterion
   may not depend on the contracted product, on the round-6E input, or on the two
   fppf-local-on-source statements.
6. **No nonstandard axioms** in the round-6H-2 headline cone.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace SplitVectorExtensionsPushoutGuards

open Messing

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S} {K : LocallyFreeVectorGroup S}
variable {X : VectorExtensionByGroup A K}

/-- Guard (1): the split-locus hypothesis quantifies over actual extensions and
asks for actual scheme-theoretic splittings. -/
example (h : SplitVectorExtensions A) : Nonempty X.Splitting := h K X

/-- Guard (1): a splitting's only clause is that it is a section. -/
example (σ : X.Splitting) : σ.sec ≫ X.proj = 𝟙 A.overObj := σ.sec_comp_proj

/-- Guard (2): the conclusion is the actual round-6E input, from splitness alone
(round 6L: no fppf-local-on-source hypothesis). -/
example (hsplit : SplitVectorExtensions A) :
    ContractedProductQuotients A :=
  contractedProductQuotients_of_split hsplit

/-- Guard (2): and the actual round-6D pushout boundary. -/
example (hsplit : SplitVectorExtensions A) :
    VectorExtensionPushoutRepresentabilityLocallyFree A :=
  vectorExtensionPushoutRepresentabilityLocallyFree_of_split hsplit

/-- Guard (2): and the actual round-6C finite-free boundary. -/
example (hsplit : SplitVectorExtensions A) :
    VectorExtensionPushoutRepresentability A :=
  vectorExtensionPushoutRepresentability_of_split hsplit

/-- Guard (2): the contracted product of a split extension is again split, by an
actual section of the actual descended projection. -/
example {V : LocallyFreeVectorGroup S} (σ : X.Splitting)
    (φ : LocallyFreeVectorGroupHom K V)
    (I : (σ.contractedProductQuotient φ).Inputs) :
    ((σ.contractedProductQuotient φ).extension I).Splitting :=
  σ.extensionSplitting φ I

/-- Guard (2): the descended projection really is the actual first projection. -/
example {V : LocallyFreeVectorGroup S} (σ : X.Splitting)
    (φ : LocallyFreeVectorGroupHom K V) :
    (σ.contractedProductQuotient φ).projQ = fst A.overObj V.toGroup.overObj :=
  σ.projQ_eq φ

/-- Guard (3): the triviality criterion is an actual biconditional about the
actual class in `Ext(A, K)`. -/
example : extClassLF X = extClassLF (VectorExtensionByGroup.trivialExtension A K) ↔
    Nonempty X.HomSplitting :=
  VectorExtensionByGroup.extClassLF_eq_trivial_iff_nonempty_homSplitting

/-- Guard (3): the right-hand side is inhabited on the trivial extension, so the
criterion is not vacuous. -/
example : (VectorExtensionByGroup.trivialExtension A K).HomSplitting :=
  VectorExtensionByGroup.trivialExtension.homSplitting A K

/-- Guard (3): a homomorphic splitting really is a splitting whose section is a
homomorphism. -/
example (tau : X.HomSplitting) : IsMonHom tau.sec := tau.sec_isMonHom

/-- Guard (4): the comparison morphism is an actual morphism of `Over S` out of
the actual total space of the trivial extension. -/
example (tau : X.HomSplitting) :
    (VectorExtensionByGroup.trivialExtension A K).E.overObj ⟶ X.E.overObj := tau.toIso

/-- Guard (4): with an actual inverse, in both directions. -/
example (tau : X.HomSplitting) : tau.toIso ≫ tau.invHom = 𝟙 _ := tau.toIso_comp_invHom

/-- Guard (4): and in the other direction. -/
example (tau : X.HomSplitting) : tau.invHom ≫ tau.toIso = 𝟙 _ := tau.invHom_comp_toIso

/-- Guard (4): the comparison morphism is a morphism of extensions over the
identity of `K`. -/
example (tau : X.HomSplitting) :
    IsMorphismOverLF K.idHom (VectorExtensionByGroup.trivialExtension A K) X tau.toIso :=
  tau.isMorphismOverLF_toIso

end SplitVectorExtensionsPushoutGuards
end Dieudonne
end Va3

end

/-! ## Structural guards, checked against the environment -/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of
this project. -/
private partial def sixH2GuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then sixH2GuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => sixH2GuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        sixH2GuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guard (5): no effectivity or descent input in the `HomSplitting` cone.** -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``Va3.Dieudonne.Messing.VectorExtensionByGroup.extClassLF_eq_trivial_iff_nonempty_homSplitting,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.HomSplitting.isoByLF_trivialExtension,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.HomSplitting.isIso_toIso]
  let closure := sixH2GuardClosure env roots {}
  let forbidden : List Name :=
    [``Va3.Dieudonne.Messing.ContractedProductQuotients,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient,
     ``Va3.Dieudonne.Messing.FlatIsFppfLocalOnSource,
     ``Va3.Dieudonne.Messing.LocallyOfFinitePresentationIsFppfLocalOnSource,
     ``Va3.Dieudonne.Messing.LocallyFreeVectorGroupsAreFree]
  for n in forbidden do
    if closure.contains n then
      throwError "6H-2 guard: the triviality criterion depends on {n}"

/-! **Guard (2): the split-locus pushout theorem really goes through the round-6H
construction and the round-6E packaging.** -/

run_cmd do
  let env ← getEnv
  let usesConstant (n m : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "6H-2 guard: the declaration {n} has disappeared"
    let used :=
      ci.type.getUsedConstants ++
        (match (ci.value? (allowOpaque := true)) with
          | some v => v.getUsedConstants
          | none => #[])
    unless used.contains m do
      throwError "6H-2 guard: {n} no longer uses {m}"
  usesConstant ``Va3.Dieudonne.Messing.contractedProductQuotients_of_split
    ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.contractedProductQuotient
  usesConstant ``Va3.Dieudonne.Messing.contractedProductQuotients_of_split
    ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.inputs
  usesConstant ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree_of_split
    ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree

/-! **Guard (6): no nonstandard axioms in the round-6H-2 headline cone.** -/

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let required : List Name :=
    [``Va3.Dieudonne.Messing.SplitVectorExtensions,
     ``Va3.Dieudonne.Messing.contractedProductQuotients_of_split,
     ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree_of_split,
     ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentability_of_split,
     ``Va3.Dieudonne.Messing.splitVectorExtensions_of_extClassLF_trivial,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.trivialExtension_isSplit,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.projQ_eq,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.extensionSplitting,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.trivialExtension_inclK,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.trivialExtension.homSplitting,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.HomSplitting.isMorphismOverLF_toIso,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.HomSplitting.extClassLF_eq,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.nonempty_homSplitting_of_isoByLF,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.extClassLF_eq_trivial_iff_nonempty_homSplitting]
  for declName in required do
    let axioms ← Lean.collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "6H-2 guard: `{declName}` depends on the nonstandard axiom `{ax}`"
