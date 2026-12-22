import RequestProject.Crystalline.AbelianExtVecH1FreeModule
import RequestProject.Crystalline.DualAbelianQuarantine

/-!
# Hostile-audit guards for round M-CRYS 6G (§13)

These guards add no mathematics.  They fail the build if the discipline of round
M-CRYS 6G is broken.  The conditions of §13 of the round brief are checked as
follows.

1. **The representing object is an actual locally free vector group**, and in the
   constructed datum it is the actual group scheme `Spec Sym_R(N)` of an actual
   module — not an opaque carrier.
2. **The representing class is realized by an actual Messing vector extension**:
   the output of the round is an actual `VectorExtensionByGroup A K`, whose class
   is the universal class and whose classifying map is the given bijection.
3. **The classification interface uses the project's actual classifier**
   `ExtVecClassLF` (the quotient of actual Messing vector extensions by actual
   isomorphism of extensions), not an unrelated abstract `ExtensionClass`.
4. **No global-freeness bridge, no dual abelian scheme candidate, no
   `Hom`-into-Witt candidate, no `ω_{A^∨}` comparison, no Picard oracle** in the
   dependency closure of the headline theorems.
5. **No universal-extension hypothesis**: universality occurs exactly once in the
   final theorems, namely in their conclusion.
6. **No nonstandard axioms** in the headline cone.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace ExtVecH1Guards

open Messing

section TypeLevel

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S}
  {H : VectorExtensionPushoutRepresentabilityLocallyFree A} {K : LocallyFreeVectorGroup S}

/-- Guard (3): the classification interface is stated with the actual classifier
`ExtVecClassLF`, i.e. with actual isomorphism classes of actual Messing vector
extensions. -/
example (Θ : ExtVecNaturalRepresentationLF A H K) (V : LocallyFreeVectorGroup S) :
    LocallyFreeVectorGroupHom K V ≃ ExtVecClassLF A V := Θ.classify V

/-- Guard (2): the output of the Yoneda step is an *actual* extension of `A` by
the actual vector group `K`, not merely the existence of a class. -/
example (Θ : ExtVecNaturalRepresentationLF A H K) : VectorExtensionByGroup A K :=
  Θ.universalExtension

/-- Guard (2): and it is an actual Messing vector extension. -/
example (Θ : ExtVecNaturalRepresentationLF A H K) : MessingVectorExtension A :=
  Θ.universalExtension.toMessingVectorExtension

/-- Guard (2): the class of that actual extension is exactly the universal class,
and the classification is computed by pushing it forward. -/
example (Θ : ExtVecNaturalRepresentationLF A H K) (V : LocallyFreeVectorGroup S)
    (φ : LocallyFreeVectorGroupHom K V) :
    Θ.classify V φ = extVecMapLF H φ (extClassLF Θ.universalExtension) :=
  Θ.classify_eq V φ

end TypeLevel

section ConstructedObject

variable {R : CommRingCat.{u}} {A : CommGroupSchemeOver (Spec R)}

/-- Guard (1): the representing object of the constructed datum is an actual
finite locally free vector group over the actual base. -/
example (D : RelativeH1FreeModuleDatum A) : LocallyFreeVectorGroup (Spec R) := D.K

/-- Guard (1): it is the actual vector group of the actual module `N`, whose
carrier is the actual relative spectrum of the actual symmetric algebra
`Sym_R(N)` — no opaque carrier is introduced. -/
example (D : RelativeH1FreeModuleDatum A) :
    D.K.toGroup.carrier = Spec (ModuleVectorGroup.symRing R D.N) := rfl

/-- Guard (1): its structure morphism is `Spec` of the actual structural algebra
map of the symmetric algebra. -/
example (D : RelativeH1FreeModuleDatum A) :
    D.K.toGroup.hom = ModuleVectorGroup.vgStruct R D.N := rfl

/-- Guard (2): the universal object produced from the constructed datum is an
actual extension of `A` by that actual vector group. -/
example (D : RelativeH1FreeModuleDatum A) : VectorExtensionByGroup A D.K :=
  D.universalExtension

end ConstructedObject

end ExtVecH1Guards
end Dieudonne
end Va3

end

/-! ## Structural guards, checked against the environment -/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of
this project. -/
private partial def sixGGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then sixGGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => sixGGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        sixGGuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guards (4), (5): forbidden words in the headline types.** -/

run_cmd do
  let env ← getEnv
  let checkType (n : Name) (words : List String) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "6G guard: the declaration {n} has disappeared"
    for w in words do
      if ((toString ci.type).splitOn w).length > 1 then
        throwError "6G guard: the type of {n} mentions `{w}`"
  let forbiddenWords :=
    ["VectorExtensionHomRigidityLocallyFree", "LocallyFreeVectorGroupsAreFree",
     "DualAbelianSchemeCandidateDatum", "homWittCandidateModule",
     "UniversalVectorKernelOmegaDualComparison", "HasCandidateVectorKernel"]
  for n in [``Va3.Dieudonne.Messing.ExtVecNaturalRepresentationLF,
      ``Va3.Dieudonne.Messing.ExtVecNaturalRepresentationLF.classify_eq,
      ``Va3.Dieudonne.Messing.ExtVecNaturalRepresentationLF.extVecRepresentationLocallyFree_universalExtension,
      ``Va3.Dieudonne.Messing.RelativeH1ExtVecDatum,
      ``Va3.Dieudonne.Messing.RelativeH1FreeModuleDatum,
      ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_relativeH1Datum,
      ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1Classification,
      ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1FreeModule,
      ``VasiuICM.isVectorGroup_moduleVectorGroup,
      ``VasiuICM.locallyFreeVectorGroupOfBasis] do
    checkType n forbiddenWords
  -- (5) universality occurs exactly once in each final theorem: as its conclusion
  for n in [``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_relativeH1Datum,
      ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1FreeModule] do
    let some ci := env.find? n
      | throwError "6G guard: the declaration {n} has disappeared"
    unless ((toString ci.type).splitOn "UniversalVectorExtension").length = 2 do
      throwError "6G guard: {n} mentions universality more than once — a \
        conclusion-equivalent hypothesis may have been smuggled in"

/-! **Guard (4): forbidden dependencies.** -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``Va3.Dieudonne.Messing.ExtVecNaturalRepresentationLF.classify_eq,
     ``Va3.Dieudonne.Messing.ExtVecNaturalRepresentationLF.extVecRepresentationLocallyFree_universalExtension,
     ``Va3.Dieudonne.Messing.RelativeH1ExtVecDatum.isUniversal_universalExtension,
     ``Va3.Dieudonne.Messing.RelativeH1FreeModuleDatum.isUniversal_universalExtension,
     ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_relativeH1Datum,
     ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1Classification,
     ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1FreeModule,
     ``VasiuICM.moduleVectorGroup,
     ``VasiuICM.isVectorGroup_moduleVectorGroup,
     ``VasiuICM.locallyFreeVectorGroupOfBasis]
  let closure := sixGGuardClosure env roots {}
  let forbidden : List Name :=
    [-- blanket rigidity and the round-6D theorems consuming it
     ``Va3.Dieudonne.Messing.VectorExtensionHomRigidityLocallyFree,
     ``Va3.Dieudonne.Messing.hom_unique_of_rigidityLF,
     ``Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree,
     -- global freeness
     ``Va3.Dieudonne.Messing.LocallyFreeVectorGroupsAreFree,
     -- dual abelian / Picard / Hom-into-Witt / ω_{A^∨}
     ``Va3.Dieudonne.Messing.Quarantine.DualAbelianSchemeCandidateDatum,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorKernelOmegaDualComparison,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorExtensionTower,
     ``Va3.Dieudonne.Messing.Quarantine.MessingDieudonneCrystalData,
     ``Va3.Dieudonne.homWittCandidateModule]
  for n in forbidden do
    if closure.contains n then
      throwError "6G guard: the round-6G cone depends on {n}"

/-! **Guard (1)/(2): the constructed objects are the actual ones.** -/

run_cmd do
  let env ← getEnv
  let usesConstant (n m : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "6G guard: the declaration {n} has disappeared"
    let used :=
      ci.type.getUsedConstants ++
        (match (ci.value? (allowOpaque := true)) with
          | some v => v.getUsedConstants
          | none => #[])
    unless used.contains m do
      throwError "6G guard: {n} no longer uses {m}"
  -- the vector group is the actual relative spectrum of the actual symmetric algebra
  usesConstant ``VasiuICM.ModuleVectorGroup.symRing ``SymmetricAlgebra
  usesConstant ``VasiuICM.ModuleVectorGroup.vgOver ``VasiuICM.ModuleVectorGroup.vgStruct
  usesConstant ``VasiuICM.moduleVectorGroup ``VasiuICM.ModuleVectorGroup.vgOver
  -- the representing vector group of the constructed datum is that group scheme
  usesConstant ``VasiuICM.locallyFreeVectorGroupOfBasis ``VasiuICM.moduleVectorGroup
  -- the actual extension is obtained from the actual quotient classifier
  usesConstant ``Va3.Dieudonne.Messing.ExtVecNaturalRepresentationLF.universalExtension
    ``Quotient.out
  usesConstant ``Va3.Dieudonne.Messing.ExtVecNaturalRepresentationLF.universalClass
    ``Va3.Dieudonne.Messing.ExtVecClassLF
  -- universality is inherited from round 6F, no new uniqueness argument
  usesConstant ``Va3.Dieudonne.Messing.RelativeH1ExtVecDatum.isUniversal_universalExtension
    ``Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree'

/-! **Guard (6): no nonstandard axioms in the headline cone.** -/

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let required : List Name :=
    [``VasiuICM.ModuleVectorGroup.ptsEquiv,
     ``VasiuICM.ModuleVectorGroup.vgRepresentableBy,
     ``VasiuICM.moduleVectorGroup,
     ``VasiuICM.ModuleVectorGroup.affineSpaceGroupIso,
     ``VasiuICM.isVectorGroup_moduleVectorGroup,
     ``VasiuICM.locallyFreeVectorGroupOfBasis,
     ``Va3.Dieudonne.Messing.ExtVecNaturalRepresentationLF.classify_eq,
     ``Va3.Dieudonne.Messing.ExtVecNaturalRepresentationLF.extVecRepresentationLocallyFree_universalExtension,
     ``Va3.Dieudonne.Messing.RelativeH1ExtVecDatum.isUniversal_universalExtension,
     ``Va3.Dieudonne.Messing.RelativeH1FreeModuleDatum.isUniversal_universalExtension,
     ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_relativeH1Datum,
     ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1Classification,
     ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1FreeModule]
  for declName in required do
    let axioms ← Lean.collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "6G guard: `{declName}` depends on the nonstandard axiom `{ax}`"
