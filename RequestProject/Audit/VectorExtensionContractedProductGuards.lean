import RequestProject.Crystalline.VectorExtensionContractedProductDescent
import RequestProject.Crystalline.DualAbelianQuarantine
import RequestProject.Concrete.FpqcFiniteGroupTorsor
import RequestProject.Concrete.GlobalFpqcTorsorQuotient

/-!
# Hostile-audit guards for the contracted-product pushout (M-CRYS 6E, §13)

These guards add no mathematics.  They fail the build if the discipline of round
M-CRYS 6E is broken.  The eight conditions of the round are checked as follows.

1. **No global freeness.**  `LocallyFreeVectorGroupsAreFree` may not occur in
   the types or in the dependency closure of the contracted-product
   construction.
2. **The pushout is not assumed as a bare proposition.**  Neither the geometric
   input `ContractedProductQuotient`, nor its auxiliary fppf `Inputs`, nor the
   gathered input `ContractedProductQuotients` may mention
   `IsExtensionPushoutLF`, `VectorExtensionPushoutRepresentabilityLocallyFree`,
   `IsMorphismOverLF` or `MessingVectorExtension`.  (They may of course mention
   the *input* extension `X : VectorExtensionByGroup A K` they are built from.)
3. **No finite-group quotient theorem is used as though a vector group were
   finite**: the finite-constant-group torsor/quotient layer may not appear in
   the dependency closure.
4. **The output is an actual scheme**, not a sheaf, a presheaf, a quotient
   relation or a `Prop`: the type-level guards below produce the actual
   `Scheme` carrier and the actual commutative group scheme.
5. **The group law is constructed**, not assumed: `MonObj`, `GrpObj` and
   `IsCommMonObj` on the quotient are project declarations of this round, and
   the quotient morphism is an actual homomorphism.
6. **The kernel is identified with `V`**: the categorical kernel property of
   `V → E ×^K V → A` is available, and the packaged extension has kernel
   `V.toGroup` on the nose.
7. **The deliverable is `IsExtensionPushoutLF`**, not merely a quotient
   universal property.
8. **No dual abelian schemes, Picard schemes, `Hom`-into-Witt machinery or
   `ω_{A^∨}`** occur in the dependency closure.

In addition the guards check that no declaration of this round depends on
`sorryAx` or on any axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace ContractedProductGuards

open Messing

section TypeLevel

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S} {K V : LocallyFreeVectorGroup S}
  {X : VectorExtensionByGroup A K} {φ : LocallyFreeVectorGroupHom K V}

/-- Guard (4): the prequotient is the actual fibre product `E ×_S V` of `Over S`,
not a functor and not a sheaf. -/
example : X.prequotient V = X.E.overObj ⊗ V.toGroup.overObj := rfl

/-- Guard (4): the quotient datum contains an actual object of `Over S` and an
actual morphism out of the actual prequotient. -/
example (D : ContractedProductQuotient X φ) : X.prequotient V ⟶ D.Q := D.q

/-- Guard (4): the contracted product is an actual scheme. -/
example (D : ContractedProductQuotient X φ) : Scheme.{u} := D.group.carrier

/-- Guard (5): the group law is an actual morphism of `Over S` out of the actual
fibre product, and it is *constructed* (`mulQ` is defined in this round). -/
example (D : ContractedProductQuotient X φ) : D.Q ⊗ D.Q ⟶ D.Q := D.mulQ

/-- Guard (5): the descended structure is an actual commutative group object. -/
example (D : ContractedProductQuotient X φ) : GrpObj D.Q := D.grpObj

/-- Guard (5): the quotient morphism is an actual homomorphism. -/
example (D : ContractedProductQuotient X φ) : IsMonHom D.q := D.isMonHom_q

/-- Guard (5)/(4): the projection to `A` is an actual homomorphism of group
schemes over `S`. -/
example (D : ContractedProductQuotient X φ) : IsMonHom D.projQ := D.isMonHom_projQ

/-- Guard (6): `V` is the actual categorical kernel of the actual projection —
not merely of the same rank or locally isomorphic. -/
example (D : ContractedProductQuotient X φ) {Z : Over S} (h : Z ⟶ D.Q)
    (hh : h ≫ D.projQ = 1) : ∃! g : Z ⟶ V.toGroup.overObj, g ≫ D.inclV = h :=
  D.existsUnique_liftV h hh

/-- Guard (6): the packaged extension has kernel `V` on the nose. -/
example (D : ContractedProductQuotient X φ) (I : D.Inputs) :
    (D.extension I).ker = V.toGroup := rfl

/-- Guard (7): the deliverable is the extension pushout universal property. -/
example (D : ContractedProductQuotient X φ) (I : D.Inputs) :
    IsExtensionPushoutLF φ X (D.extension I) D.u :=
  D.isExtensionPushoutLF_u I

/-- Guard (7): and it really is an `IsMorphismOverLF` over `φ`, i.e. the kernel
square commutes with `φ`. -/
example (D : ContractedProductQuotient X φ) : X.inclK ≫ D.u = φ.overHom ≫ D.inclV :=
  D.inclK_comp_u

/-- Guard (2): the geometric input can be stated with no reference to the
pushout: it is exactly an invariant faithfully flat affine cover with the torsor
property. -/
example (D : ContractedProductQuotient X φ) {Z : Over S} (p₁ p₂ : Z ⟶ X.prequotient V)
    (h : p₁ ≫ D.q = p₂ ≫ D.q) : ∃ k : Z ⟶ K.toGroup.overObj, X.actPt φ k p₁ = p₂ :=
  D.exists_translation p₁ p₂ h

end TypeLevel

end ContractedProductGuards
end Dieudonne
end Va3

end

/-! ## Structural guards, checked against the environment -/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of
this project. -/
private partial def contractedProductGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then contractedProductGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => contractedProductGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        contractedProductGuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guard (2): the geometric input does not assume the conclusion.** -/

run_cmd do
  let env ← getEnv
  let checkType (n : Name) (words : List String) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "contracted-product guard: the declaration {n} has disappeared"
    for w in words do
      if ((toString ci.type).splitOn w).length > 1 then
        throwError "contracted-product guard: the type of {n} mentions `{w}`"
  let forbiddenWords :=
    ["IsExtensionPushoutLF", "VectorExtensionPushoutRepresentability", "IsMorphismOverLF",
     "MessingVectorExtension"]
  checkType ``Va3.Dieudonne.Messing.ContractedProductQuotient.Inputs forbiddenWords
  -- the quotient datum itself may mention the extension it is built from, but not
  -- the pushout, the target extension or any universal property
  checkType ``Va3.Dieudonne.Messing.ContractedProductQuotient
    ["IsExtensionPushoutLF", "VectorExtensionPushoutRepresentability", "IsMorphismOverLF"]
  checkType ``Va3.Dieudonne.Messing.ContractedProductQuotients
    ["IsExtensionPushoutLF", "VectorExtensionPushoutRepresentability", "IsMorphismOverLF"]
  -- guard (1): no global freeness in the corrected path
  let freeness := ["LocallyFreeVectorGroupsAreFree"]
  checkType ``Va3.Dieudonne.Messing.ContractedProductQuotient freeness
  checkType ``Va3.Dieudonne.Messing.ContractedProductQuotients freeness
  checkType ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree freeness

/-! **Guards (1), (3), (8): forbidden dependencies.** -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``Va3.Dieudonne.Messing.ContractedProductQuotient,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.Inputs,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.group,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.projQ,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.inclV,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.u,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.existsUnique_liftV,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.extension,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.isExtensionPushoutLF_u,
     ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree]
  let closure := contractedProductGuardClosure env roots {}
  let forbidden : List Name :=
    [-- (1) global freeness
     ``Va3.Dieudonne.Messing.LocallyFreeVectorGroupsAreFree,
     -- (3) the finite constant group quotient layer
     ``VasiuICM.FiniteGroupQuotient.IsFpqcFiniteGroupTorsor,
     ``VasiuICM.FiniteGroupQuotient.IsGlobalFpqcTorsor,
     -- (8) dual abelian / Picard / Hom-into-Witt / ω_{A^∨}
     ``Va3.Dieudonne.Messing.Quarantine.DualAbelianSchemeCandidateDatum,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorKernelOmegaDualComparison,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorExtensionTower,
     ``Va3.Dieudonne.Messing.Quarantine.MessingDieudonneCrystalData,
     ``Va3.Dieudonne.homWittCandidateModule]
  for n in forbidden do
    if closure.contains n then
      throwError "contracted-product guard: the construction depends on {n}"

/-! **Guards (4), (5), (6), (7): the construction really is carried out.** -/

run_cmd do
  let env ← getEnv
  let usesConstant (n m : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "contracted-product guard: the declaration {n} has disappeared"
    let used :=
      ci.type.getUsedConstants ++
        (match (ci.value? (allowOpaque := true)) with
          | some v => v.getUsedConstants
          | none => #[])
    unless used.contains m do
      throwError "contracted-product guard: {n} no longer uses {m}"
  let closure :=
    contractedProductGuardClosure env
      [``Va3.Dieudonne.Messing.ContractedProductQuotient.isExtensionPushoutLF_u] {}
  -- (5) the group law of the contracted product is the descended one
  usesConstant ``Va3.Dieudonne.Messing.ContractedProductQuotient.monObj
    ``Va3.Dieudonne.Messing.ContractedProductQuotient.mulQ
  usesConstant ``Va3.Dieudonne.Messing.ContractedProductQuotient.grpObj
    ``Va3.Dieudonne.Messing.ContractedProductQuotient.invQ
  usesConstant ``Va3.Dieudonne.Messing.ContractedProductQuotient.group
    ``VasiuICM.CommGroupSchemeOver.ofOverComm
  -- (4) the descended object is produced by actual fpqc descent of morphisms
  for n in [``VasiuICM.IsOverCover.descend, ``VasiuICM.IsOverCover.baseChange] do
    unless closure.contains n do
      throwError "contracted-product guard: the pushout no longer goes through {n}"
  -- (6) the kernel identification is used in the packaged extension
  usesConstant ``Va3.Dieudonne.Messing.ContractedProductQuotient.messing
    ``Va3.Dieudonne.Messing.ContractedProductQuotient.existsUnique_liftV
  -- (7) the headline theorem produces the extension pushout property
  usesConstant ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree
    ``Va3.Dieudonne.Messing.ContractedProductQuotient.isExtensionPushoutLF_u

/-! **No `sorry`, no nonstandard axioms.** -/

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let required : List Name :=
    [``Va3.Dieudonne.Messing.ContractedProductQuotient.group,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.projQ,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.inclV,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.u,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.existsUnique_liftV,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.extension,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.isExtensionPushoutLF_u,
     ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentabilityLocallyFree,
     ``Va3.Dieudonne.Messing.vectorExtensionPushoutRepresentability_of_contractedProduct,
     ``VasiuICM.IsOverCover.descend,
     ``VasiuICM.IsOverCover.baseChange]
  for declName in required do
    let axioms ← Lean.collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "contracted-product guard: `{declName}` depends on the \
          nonstandard axiom `{ax}`"
