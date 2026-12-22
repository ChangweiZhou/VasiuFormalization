import RequestProject.Crystalline.AbelianHomVectorGroupZero
import RequestProject.Crystalline.DualAbelianQuarantine

/-!
# Hostile-audit guards for round M-CRYS 6F (§12)

These guards add no mathematics.  They fail the build if the discipline of round
M-CRYS 6F is broken.  The conditions of §12 of the round brief are checked as follows.

1. **No blanket rigidity.**  `VectorExtensionHomRigidityLocallyFree` — and the round-6D
   theorems consuming it — may not occur in the types or in the dependency closure of
   the corrected forward theorem, of the short five lemma, of the kernel-map comparison
   or of the difference descent.
2. **No global freeness.**  `LocallyFreeVectorGroupsAreFree` may not occur either.
3. **No dual abelian scheme candidate data, no `Hom`-into-Witt, no `ω_{A^∨}`** in the
   dependency closure.
4. **No arbitrary `ExtensionClass` datum and no conclusion-equivalent hypothesis**: the
   corrected forward theorem mentions `IsUniversalMessingVectorExtension` exactly once
   (in its conclusion), so universality is not smuggled in as an input.
5. **The remaining classical boundary is the small one**: the statements
   `AbelianToLocallyFreeVectorGroupHomZero` and `ProperConstancyIntoVectorGroups` speak
   only of `A` and of locally free vector groups; they may not mention the total space
   of an extension in any form.
6. **The difference descent uses the actual projection and the actual kernel** of the
   extension, and it really goes through the fppf descent of morphisms.
7. **No `sorry`, no nonstandard axioms** anywhere in the headline cone.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace DifferenceDescentGuards

open Messing

section TypeLevel

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S} {K V : LocallyFreeVectorGroup S}

/-- Guard (6): the difference morphism is an actual morphism of `Over S` out of the
actual total space into the actual vector group. -/
example (Z : VectorExtensionByGroup A V) {U : VectorExtensionByGroup A K}
    (f g : U.E.overObj ⟶ Z.E.overObj) [IsMonHom f] [IsMonHom g]
    (hf : f ≫ Z.proj = U.proj) (hg : g ≫ Z.proj = U.proj) :
    U.E.overObj ⟶ V.toGroup.overObj :=
  diffHom Z f g hf hg

/-- Guard (6): the descended morphism is an actual morphism `A → V` of `Over S`, and it
really satisfies `proj ≫ dbar = d` for the actual projection of the extension. -/
example (X : VectorExtensionByGroup A K) (d : X.E.overObj ⟶ V.toGroup.overObj)
    [IsMonHom d] (hd : X.inclK ≫ d = 1) :
    X.proj ≫ descendedHom X d hd = d :=
  proj_comp_descendedHom X d hd

/-- Guard (5): the remaining classical input is a statement about `A` and locally free
vector groups only — no extension, no total space. -/
example : AbelianToLocallyFreeVectorGroupHomZero A ↔
    ∀ (V : LocallyFreeVectorGroup S) (h : A.overObj ⟶ V.toGroup.overObj),
      IsMonHom h → h = 1 := Iff.rfl

/-- Guard (5): and its geometric refinement carries no group structure at all. -/
example : ProperConstancyIntoVectorGroups A ↔
    ∀ (V : LocallyFreeVectorGroup S) (h : A.overObj ⟶ V.toGroup.overObj),
      ∃ σ : (𝟙_ (Over S)) ⟶ V.toGroup.overObj, h = toUnit A.overObj ≫ σ := Iff.rfl

/-- Guard (1): the short five lemma is an actual theorem, applicable with no rigidity
input whatsoever. -/
example : ExtensionShortFiveLemmaLocallyFree A := extensionShortFiveLemmaLocallyFree A

end TypeLevel

end DifferenceDescentGuards
end Dieudonne
end Va3

end

/-! ## Structural guards, checked against the environment -/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of this
project. -/
private partial def sixFGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then sixFGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => sixFGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        sixFGuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guards (1), (2), (4), (5): forbidden words in the headline types.** -/

run_cmd do
  let env ← getEnv
  let checkType (n : Name) (words : List String) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "6F guard: the declaration {n} has disappeared"
    for w in words do
      if ((toString ci.type).splitOn w).length > 1 then
        throwError "6F guard: the type of {n} mentions `{w}`"
  let forbiddenWords :=
    ["VectorExtensionHomRigidityLocallyFree", "LocallyFreeVectorGroupsAreFree",
     "DualAbelianSchemeCandidateDatum", "homWittCandidateModule",
     "UniversalVectorKernelOmegaDualComparison"]
  for n in [``Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree',
      ``Va3.Dieudonne.Messing.hom_unique_of_extVecRepresentationLocallyFree,
      ``Va3.Dieudonne.Messing.kerVectorGroupHomLF_eq_of_extVecRepresentationLocallyFree,
      ``Va3.Dieudonne.Messing.descendHom_of_trivial_on_kernel,
      ``Va3.Dieudonne.Messing.extensionShortFiveLemmaLocallyFree,
      ``Va3.Dieudonne.Messing.MazurMessingRepresentabilityTheoremLocallyFree',
      ``Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_representabilityLocallyFree',
      ``Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree_of_constancy] do
    checkType n forbiddenWords
  -- (5) the residual boundary statements do not mention any extension
  let boundaryWords :=
    ["VectorExtensionByGroup", "MessingVectorExtension", "IsExtensionPushoutLF",
     "ExtVecRepresentationLocallyFree"]
  checkType ``Va3.Dieudonne.Messing.AbelianToLocallyFreeVectorGroupHomZero boundaryWords
  checkType ``Va3.Dieudonne.Messing.ProperConstancyIntoVectorGroups boundaryWords
  -- (4) universality occurs exactly once in the forward theorem: as its conclusion
  let some ci := env.find?
      ``Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree'
    | throwError "6F guard: the corrected forward theorem has disappeared"
  unless ((toString ci.type).splitOn "IsUniversalMessingVectorExtension").length = 2 do
    throwError "6F guard: the corrected forward theorem mentions universality more than \
      once — a conclusion-equivalent hypothesis may have been smuggled in"

/-! **Guards (1), (2), (3): forbidden dependencies.** -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``Va3.Dieudonne.Messing.extensionShortFiveLemmaLocallyFree,
     ``Va3.Dieudonne.Messing.isoByLF_pushout_of_hom,
     ``Va3.Dieudonne.Messing.kerVectorGroupHomLF_eq_of_extVecRepresentationLocallyFree,
     ``Va3.Dieudonne.Messing.diffHom,
     ``Va3.Dieudonne.Messing.inclK_comp_diffHom,
     ``Va3.Dieudonne.Messing.descendHom_of_trivial_on_kernel,
     ``Va3.Dieudonne.Messing.hom_unique_of_extVecRepresentationLocallyFree,
     ``Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree',
     ``Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree_of_constancy,
     ``Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_representabilityLocallyFree',
     ``Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_constancy,
     ``VasiuICM.FpqcDescent.exists_descent_of_fppf]
  let closure := sixFGuardClosure env roots {}
  let forbidden : List Name :=
    [-- (1) blanket rigidity, and the round-6D theorems consuming it
     ``Va3.Dieudonne.Messing.VectorExtensionHomRigidityLocallyFree,
     ``Va3.Dieudonne.Messing.hom_unique_of_rigidityLF,
     ``Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree,
     ``Va3.Dieudonne.Messing.MazurMessingRepresentabilityTheoremLocallyFree,
     -- (2) global freeness
     ``Va3.Dieudonne.Messing.LocallyFreeVectorGroupsAreFree,
     -- (3) dual abelian / Picard / Hom-into-Witt / ω_{A^∨}
     ``Va3.Dieudonne.Messing.Quarantine.DualAbelianSchemeCandidateDatum,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorKernelOmegaDualComparison,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorExtensionTower,
     ``Va3.Dieudonne.Messing.Quarantine.MessingDieudonneCrystalData,
     ``Va3.Dieudonne.homWittCandidateModule]
  for n in forbidden do
    if closure.contains n then
      throwError "6F guard: the corrected cone depends on {n}"

/-! **Guard (6): the difference descent uses the actual projection, the actual kernel
inclusion and the actual fppf descent of morphisms.** -/

run_cmd do
  let env ← getEnv
  let usesConstant (n m : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "6F guard: the declaration {n} has disappeared"
    let used :=
      ci.type.getUsedConstants ++
        (match (ci.value? (allowOpaque := true)) with
          | some v => v.getUsedConstants
          | none => #[])
    unless used.contains m do
      throwError "6F guard: {n} no longer uses {m}"
  usesConstant ``Va3.Dieudonne.Messing.descendHom_of_trivial_on_kernel
    ``Va3.Dieudonne.Messing.VectorExtensionByGroup.inclK
  usesConstant ``Va3.Dieudonne.Messing.descendHom_of_trivial_on_kernel
    ``Va3.Dieudonne.Messing.VectorExtensionByGroup.proj
  let closure :=
    sixFGuardClosure env [``Va3.Dieudonne.Messing.descendHom_of_trivial_on_kernel] {}
  for n in [``VasiuICM.IsOverCoverFppf.descend, ``VasiuICM.FpqcDescent.exists_descent_of_fppf] do
    unless closure.contains n do
      throwError "6F guard: the difference descent no longer goes through {n}"
  -- the kernel-map comparison must use the injectivity of the representation
  usesConstant ``Va3.Dieudonne.Messing.kerVectorGroupHomLF_eq_of_extVecRepresentationLocallyFree
    ``Va3.Dieudonne.Messing.extVecMapLF_kerVectorGroupHomLF
  -- the short five lemma must be used by the pushout comparison bridge
  usesConstant ``Va3.Dieudonne.Messing.isoByLF_pushout_of_hom
    ``Va3.Dieudonne.Messing.isIso_of_isMorphismOverLF_id

/-! **No `sorry`, no nonstandard axioms in the headline cone.** -/

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let required : List Name :=
    [``VasiuICM.FpqcDescent.exists_descent_of_fppf,
     ``VasiuICM.IsOverCoverFppf.descend,
     ``Va3.Dieudonne.Messing.extensionShortFiveLemmaLocallyFree,
     ``Va3.Dieudonne.Messing.isoByLF_pushout_of_hom,
     ``Va3.Dieudonne.Messing.kerVectorGroupHomLF_eq_of_extVecRepresentationLocallyFree,
     ``Va3.Dieudonne.Messing.inclK_comp_diffHom,
     ``Va3.Dieudonne.Messing.descendHom_of_trivial_on_kernel,
     ``Va3.Dieudonne.Messing.hom_unique_of_extVecRepresentationLocallyFree,
     ``Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree',
     ``Va3.Dieudonne.Messing.messingUniversalVectorExtensionExists_of_representabilityLocallyFree',
     ``Va3.Dieudonne.Messing.abelianToLocallyFreeVectorGroupHomZero_of_constancy,
     ``Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree_of_constancy,
     ``Va3.Dieudonne.Messing.extVecRepresentationLocallyFree_of_isUniversal',
     ``Va3.Dieudonne.Messing.isUniversal_iff_extVecRepresentationLocallyFree]
  for declName in required do
    let axioms ← Lean.collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "6F guard: `{declName}` depends on the nonstandard axiom `{ax}`"
