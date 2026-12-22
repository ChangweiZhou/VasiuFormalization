import RequestProject.Crystalline.AbelianExtVecH1ProjectiveModule
import RequestProject.Crystalline.DualAbelianQuarantine

/-!
# Hostile-audit guards for round M-CRYS 6G-R

These guards add no mathematics.  They fail the build if the discipline of round
M-CRYS 6G-R is broken.

1. **The base change of `V(M)` is an actual isomorphism of group schemes**, with
   an actual inverse morphism of schemes and actual compatibility with the group
   laws — not merely a natural bijection of points.
2. **The local vector-group structure of `V(M)` is proved for finite projective
   modules**, i.e. without a global basis.
3. **The corrected source-facing datum uses a finite projective module**, and
   its representing object is the actual group scheme `Spec Sym_R(N)`.
4. **The old finite free datum is a specialization**, not a parallel path.
5. **No nonstandard axioms** in the new headline cone.
6. **No forbidden dependencies** (global freeness bridge, blanket rigidity, dual
   abelian scheme candidate, `Hom`-into-Witt, `ω_{A^∨}`) in the new cone.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace ExtVecH1ProjectiveGuards

open Messing

section BaseChange

variable {R R' : CommRingCat.{u}} [Algebra R R']
variable {M : Type u} [AddCommGroup M] [Module R M]
variable {M' : Type u} [AddCommGroup M'] [Module R M'] [Module R' M'] [IsScalarTower R R' M']

/-- Guard (1): the base-change comparison is an actual isomorphism of commutative
group schemes over `Spec R'`. -/
example (jm : M →ₗ[R] M') (hbc : IsBaseChange R' jm) :
    GroupSchemeIsoOver ((moduleVectorGroup R M).baseChange (ModuleVectorGroup.specAlg R R'))
      (moduleVectorGroup R' M') :=
  ModuleVectorGroup.baseChangeIsoModule jm hbc

/-- Guard (1): its underlying morphism of carriers is an actual morphism of
schemes out of the actual fibre product. -/
example (jm : M →ₗ[R] M') (hbc : IsBaseChange R' jm) :
    Limits.pullback (moduleVectorGroup R M).hom (ModuleVectorGroup.specAlg R R')
      ⟶ Spec (ModuleVectorGroup.symRing R' M') :=
  (ModuleVectorGroup.baseChangeIsoModule jm hbc).toHom

/-- Guard (1): and it is an isomorphism of schemes. -/
example (jm : M →ₗ[R] M') (hbc : IsBaseChange R' jm) :
    IsIso (ModuleVectorGroup.baseChangeIsoModule jm hbc).toHom :=
  inferInstance

end BaseChange

section Projective

variable {R : CommRingCat.{u}} {A : CommGroupSchemeOver (Spec R)}

/-- Guard (2): local vector-group structure with no basis in sight. -/
example (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    IsVectorGroupLocally (moduleVectorGroup R M) :=
  isVectorGroupLocally_moduleVectorGroup R M

/-- Guard (3): the representing object of the corrected datum is an actual
locally free vector group. -/
example (D : RelativeH1ProjectiveModuleDatum A) : LocallyFreeVectorGroup (Spec R) := D.K

/-- Guard (3): it is the actual vector group of the actual finite projective
module `N`, whose carrier is the actual relative spectrum of the actual
symmetric algebra `Sym_R(N)`. -/
example (D : RelativeH1ProjectiveModuleDatum A) :
    D.K.toGroup.carrier = Spec (ModuleVectorGroup.symRing R D.N) := rfl

/-- Guard (3): its structure morphism is `Spec` of the actual structural algebra
map of the symmetric algebra. -/
example (D : RelativeH1ProjectiveModuleDatum A) :
    D.K.toGroup.hom = ModuleVectorGroup.vgStruct R D.N := rfl

/-- Guard (3): the universal object produced from the corrected datum is an
actual extension of `A` by that actual vector group. -/
example (D : RelativeH1ProjectiveModuleDatum A) : VectorExtensionByGroup A D.K :=
  D.universalExtension

/-- Guard (4): the old finite free datum is a specialization of the corrected
one, with the same representing vector group. -/
example (D : RelativeH1FreeModuleDatum A) : D.toProjectiveDatum.K = D.K := rfl

end Projective

end ExtVecH1ProjectiveGuards
end Dieudonne
end Va3

end

/-! ## Structural guards, checked against the environment -/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of
this project. -/
private partial def sixGRGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then sixGRGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => sixGRGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        sixGRGuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guard (6): forbidden dependencies in the round-6G-R cone.** -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``VasiuICM.ModuleVectorGroup.baseChangeIsoModule,
     ``VasiuICM.isVectorGroupLocally_moduleVectorGroup,
     ``VasiuICM.locallyFreeVectorGroupOfFiniteProjective,
     ``Va3.Dieudonne.Messing.RelativeH1ProjectiveModuleDatum.isUniversal_universalExtension,
     ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule]
  let closure := sixGRGuardClosure env roots {}
  let forbidden : List Name :=
    [``Va3.Dieudonne.Messing.VectorExtensionHomRigidityLocallyFree,
     ``Va3.Dieudonne.Messing.hom_unique_of_rigidityLF,
     ``Va3.Dieudonne.Messing.isUniversal_of_extVecRepresentationLocallyFree,
     ``Va3.Dieudonne.Messing.LocallyFreeVectorGroupsAreFree,
     ``Va3.Dieudonne.Messing.Quarantine.DualAbelianSchemeCandidateDatum,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorKernelOmegaDualComparison,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorExtensionTower,
     ``Va3.Dieudonne.Messing.Quarantine.MessingDieudonneCrystalData,
     ``Va3.Dieudonne.homWittCandidateModule]
  for n in forbidden do
    if closure.contains n then
      throwError "6G-R guard: the round-6G-R cone depends on {n}"

/-! **Guard (2)/(3): the constructed objects are the actual ones.** -/

run_cmd do
  let env ← getEnv
  let usesConstant (n m : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "6G-R guard: the declaration {n} has disappeared"
    let used :=
      ci.type.getUsedConstants ++
        (match (ci.value? (allowOpaque := true)) with
          | some v => v.getUsedConstants
          | none => #[])
    unless used.contains m do
      throwError "6G-R guard: {n} no longer uses {m}"
  -- the locally free vector group of a finite projective module is the actual `V(M)`
  usesConstant ``VasiuICM.locallyFreeVectorGroupOfFiniteProjective ``VasiuICM.moduleVectorGroup
  -- local freeness is proved through the actual base-change isomorphism
  usesConstant ``VasiuICM.ModuleVectorGroup.isVectorGroup_baseChange_away
    ``VasiuICM.isVectorGroup_baseChange_moduleVectorGroup
  usesConstant ``VasiuICM.isVectorGroup_baseChange_moduleVectorGroup
    ``VasiuICM.ModuleVectorGroup.baseChangeIsoModule
  -- the base-change isomorphism is built from the actual point comparison
  usesConstant ``VasiuICM.ModuleVectorGroup.baseChangeOverHom
    ``VasiuICM.ModuleVectorGroup.extPt
  -- the corrected datum represents by the actual vector group of the module
  usesConstant ``Va3.Dieudonne.Messing.RelativeH1ProjectiveModuleDatum.K
    ``VasiuICM.locallyFreeVectorGroupOfFiniteProjective

/-! **Guard (5): no nonstandard axioms in the new headline cone.** -/

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let required : List Name :=
    [``VasiuICM.ModuleVectorGroup.gammaOver_restrictBase,
     ``VasiuICM.ModuleVectorGroup.baseChangeIsoModule,
     ``VasiuICM.ModuleVectorGroup.localizationIsoModule,
     ``VasiuICM.exists_spanning_family_free_localizations,
     ``VasiuICM.isVectorGroupLocally_moduleVectorGroup,
     ``VasiuICM.locallyFreeVectorGroupOfFiniteProjective,
     ``Va3.Dieudonne.Messing.RelativeH1ProjectiveModuleDatum.isUniversal_universalExtension,
     ``Va3.Dieudonne.Messing.RelativeH1ProjectiveModuleDatum.mazurMessingRepresentabilityTheoremLocallyFree',
     ``Va3.Dieudonne.Messing.abelianSchemeUniversalVectorExtensionExists_of_h1ProjectiveModule]
  for declName in required do
    let axioms ← Lean.collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "6G-R guard: `{declName}` depends on the nonstandard axiom `{ax}`"
