import RequestProject.Crystalline.GaTorsorCechClass
import RequestProject.Crystalline.GaTorsorAffineDescent
import RequestProject.Crystalline.VectorExtensionUnderlyingTorsor
import RequestProject.Crystalline.DualAbelianQuarantine

/-!
# Hostile-audit guards for round M-CRYS 6S (§12)

These guards add no mathematics.  They fail the build if the discipline of round
M-CRYS 6S — *additive `G_a`-torsors and Čech `H¹` only* — is broken.  The
conditions of §12 of the round brief are checked as follows.

1. **No overclaimed classification.** No declaration of the round's dependency
   cone has a type mentioning the extension classifier `ExtVecClassLF`; in
   particular no theorem of the shape `ExtVecClassLF A Ga ≃ CechH1 …` is stated
   or proved.  The round produces the torsor layer only.
2. **No forbidden vocabulary.** The cone does not mention a higher direct image
   `R¹f_*O_A`, a dual abelian scheme, a Picard scheme, or `ω_{A^∨}`.
3. **No dependence on the quarantined candidate objects** of the earlier rounds.
4. **The objects are actual, not axiomatized.** The cocycle group is an actual
   `AddSubgroup`, `Ȟ¹` an actual quotient group, a torsor an actual scheme over
   `X` with an actual action and an actual comparison isomorphism, and the
   reconstructed affine torsor is an actual scheme obtained from the round-6Q
   effective affine descent theorem — with non-vacuity witnesses.
5. **No nonstandard axioms** in the round's endpoints.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace VasiuICM
namespace CechGa
namespace Guards

section Actual

variable {X : Scheme.{u}}

/-- Guard (4): the group of `1`-cocycles is an actual additive subgroup of the
actual (additively written) group of morphisms `U ×_X U ⟶ G`, not a `Type` with
axioms. -/
example (U : Over X) (G : CommGroupSchemeOver X) :
    AddSubgroup (Additive (U ⊗ U ⟶ G.overObj)) := Z1 U G

/-- Guard (4): `Ȟ¹(c, G)` is the actual quotient of the actual cocycle group by
the actual subgroup of coboundaries, and carries the actual quotient group
structure. -/
example (U : Over X) (G : CommGroupSchemeOver X) (z : Cech1CocycleGa U G) :
    CechH1 U G := cechClass U G z

example (U : Over X) (G : CommGroupSchemeOver X) : AddCommGroup (CechH1 U G) :=
  inferInstance

/-- Guard (4): the coboundary subgroup is the actual range of the actual
additive map `δ`. -/
example (U : Over X) (G : CommGroupSchemeOver X) :
    B1 U G = (delta U G).range := rfl

/-- Guard (4): a torsor carries an actual comparison morphism
`G ×_X T ⟶ T ×_X T` which is an actual isomorphism, not a pointwise
existential. -/
example (G : CommGroupSchemeOver X) (T : GaTorsor G) : IsIso T.compare :=
  inferInstance

/-- Guard (4), non-vacuity: the trivial torsor is an actual torsor. -/
example (G : CommGroupSchemeOver X) : GaTorsor G := GaTorsor.trivial G

end Actual

section Affine

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- Guard (4), non-vacuity: the zero cocycle is an actual cocycle, so the
reconstruction of §9 is applied to a nonempty set of data. -/
example : Affine.IsCocycle (0 : TensorProduct R S S) := Affine.isCocycle_zero

/-- Guard (4): the reconstruction produces an actual descent datum in the sense
of the round-6Q effective affine descent theorem, and no new effectivity
statement is introduced. -/
example {a : TensorProduct R S S} (h : Affine.IsCocycle a) :
    FlatDescent.AlgebraDescentDatum R S (Polynomial S) := Affine.descentDatum h

/-- Guard (4): the reconstructed torsor is an actual scheme with an actual
morphism to the actual base `Spec R`. -/
example {a : TensorProduct R S S} (h : Affine.IsCocycle a) :
    Affine.torsorScheme h ⟶ Spec (CommRingCat.of R) := Affine.torsorProj h

end Affine

end Guards
end CechGa
end VasiuICM

end

/-! ## Structural guards, checked against the environment -/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of
this project. -/
private partial def sixSGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then sixSGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => sixSGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        sixSGuardClosure env (keep.toList ++ rest) seen

open Lean in
/-- The endpoints of round M-CRYS 6S. -/
private def sixSRoots : List Name :=
  [``VasiuICM.CechGa.Z1,
   ``VasiuICM.CechGa.CechH1,
   ``VasiuICM.CechGa.cechClass_eq_iff,
   ``VasiuICM.CechGa.isCocycle_deltaHom,
   ``VasiuICM.CechGa.refineH1,
   ``VasiuICM.CechGa.refineH1_id,
   ``VasiuICM.CechGa.refineH1_comp,
   ``VasiuICM.CechGa.additiveGroupScheme,
   ``VasiuICM.CechGa.GaTorsor,
   ``VasiuICM.CechGa.GaTorsor.trivial,
   ``VasiuICM.CechGa.Trivialization.isCocycle_transition,
   ``VasiuICM.CechGa.Trivialization.cechClass,
   ``VasiuICM.CechGa.Trivialization.transition_twist,
   ``VasiuICM.CechGa.Trivialization.cechClass_twist,
   ``VasiuICM.CechGa.Affine.descentDatum,
   ``VasiuICM.CechGa.Affine.torsorScheme,
   ``VasiuICM.CechGa.Affine.torsorProj,
   ``VasiuICM.CechGa.Affine.trivializationIso,
   ``VasiuICM.CechGa.Affine.trivializationIso_inv_fst,
   ``VasiuICM.CechGa.Affine.torsorSchemeIsoOfCobound,
   ``VasiuICM.CechGa.Affine.torsorSchemeIsoOfCobound_hom_proj,
   ``VasiuICM.CechGa.Affine.transition_of_reconstructed,
   ``Va3.Dieudonne.Messing.VectorExtensionByGroup.underlyingAct,
   ``Va3.Dieudonne.Messing.VectorExtensionByGroup.isIso_underlyingCompare,
   ``Va3.Dieudonne.Messing.VectorExtensionByGroup.torsorDiff_cocycle,
   ``Va3.Dieudonne.Messing.VectorExtensionByGroup.torsorDiff_twist]

open Lean Elab Command

/-! **Guards (1), (2): no overclaimed conclusion, no forbidden vocabulary, in the
type of any declaration of the round's cone.** -/

run_cmd do
  let env ← getEnv
  let forbiddenWords : List String :=
    ["ExtVecClassLF", "ExtVecClass", "extClassLF",
     "higherDirectImage", "DualAbelianScheme", "PicardScheme",
     "OmegaDual", "omegaDual"]
  let closure := sixSGuardClosure env sixSRoots {}
  for n in closure.toList do
    let some ci := env.find? n | continue
    let t := toString ci.type
    for w in forbiddenWords do
      if (t.splitOn w).length > 1 then
        throwError "6S guard: the type of {n}, which lies in the round-6S cone, \
          mentions `{w}` — the round must stay in the torsor/Čech layer"

/-! **Guard (1): the round does not even state an equivalence between the
extension classifier and a Čech group.** -/

run_cmd do
  let env ← getEnv
  let modules : List Name :=
    [`RequestProject.Crystalline.CechH1VectorGroup,
     `RequestProject.Crystalline.AdditiveGaTorsor,
     `RequestProject.Crystalline.GaTorsorCechClass,
     `RequestProject.Crystalline.GaTorsorAffineDescent,
     `RequestProject.Crystalline.VectorExtensionUnderlyingTorsor]
  let idxs := modules.filterMap fun m => env.getModuleIdx? m
  unless idxs.length = modules.length do
    throwError "6S guard: one of the round-6S modules has disappeared"
  let mut bad : List Name := []
  for (n, _) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some i =>
      if idxs.contains i then
        let some ci := env.find? n | pure ()
        let t := toString ci.type
        if ((t.splitOn "ExtVecClass").length > 1) ||
            ((t.splitOn "DualAbelian").length > 1) ||
            ((t.splitOn "PicardScheme").length > 1) then
          bad := n :: bad
    | none => pure ()
  unless bad.isEmpty do
    throwError "6S guard: the round-6S modules state {bad} in forbidden vocabulary"

/-! **Guard (3): forbidden dependencies.** -/

run_cmd do
  let env ← getEnv
  let closure := sixSGuardClosure env sixSRoots {}
  let forbidden : List Name :=
    [``Va3.Dieudonne.Messing.ExtVecClassLF,
     ``Va3.Dieudonne.Messing.Quarantine.DualAbelianSchemeCandidateDatum,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorKernelOmegaDualComparison,
     ``Va3.Dieudonne.Messing.Quarantine.UniversalVectorExtensionTower,
     ``Va3.Dieudonne.homWittCandidateModule]
  for n in forbidden do
    if closure.contains n then
      throwError "6S guard: the round-6S cone depends on {n}"

/-! **Guard (4): the constructed objects are the actual ones, and the affine
reconstruction reuses the round-6Q descent theorem rather than a new
effectivity statement.** -/

run_cmd do
  let env ← getEnv
  let usesConstant (n m : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "6S guard: the declaration {n} has disappeared"
    let used :=
      ci.type.getUsedConstants ++
        (match (ci.value? (allowOpaque := true)) with
          | some v => v.getUsedConstants
          | none => #[])
    unless used.contains m do
      throwError "6S guard: {n} no longer uses {m}"
  -- `G_a` is the actual module vector group of round 6B, not an abstract sheaf
  usesConstant ``VasiuICM.CechGa.additiveGroupScheme ``VasiuICM.moduleVectorGroup
  -- the reconstructed torsor is the round-6Q descended scheme
  usesConstant ``VasiuICM.CechGa.Affine.torsorScheme
    ``VasiuICM.FlatDescent.AlgebraDescentDatum.descendedScheme
  usesConstant ``VasiuICM.CechGa.Affine.torsorProj
    ``VasiuICM.FlatDescent.AlgebraDescentDatum.descendedHom
  usesConstant ``VasiuICM.CechGa.Affine.trivializationIso
    ``VasiuICM.FlatDescent.AlgebraDescentDatum.baseChangeIso
  -- the underlying torsor of a vector extension is the round-6E comparison
  usesConstant ``Va3.Dieudonne.Messing.VectorExtensionByGroup.isIso_underlyingCompare
    ``Va3.Dieudonne.Messing.VectorExtensionByGroup.isIso_torsorCompare

/-! **Guard (5): no nonstandard axioms in the round's endpoints.** -/

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for declName in sixSRoots do
    let axioms ← Lean.collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "6S guard: `{declName}` depends on the nonstandard axiom `{ax}`"
