import RequestProject.Crystalline.ContractedProductSplit

/-!
# Hostile-audit guards for round M-CRYS 6H

These guards add no mathematics.  They fail the build if the discipline of round
M-CRYS 6H is broken.

1. **The splitting datum is a bare scheme-theoretic section** of the actual
   projection `E → A`: an actual morphism of `Over S`, with no group-homomorphism
   clause and no descent clause.
2. **The quotient is an actual scheme and the quotient morphism an actual
   morphism**: the produced object is an actual
   `Va3.Dieudonne.Messing.ContractedProductQuotient`, its quotient object is
   definitionally the actual fibre product `A ×_S V`, and its quotient morphism
   is definitionally the constructed `quotMap`.
3. **The cover property is proved, not assumed**: it comes from an actual
   isomorphism `E ×_S V ≅ K ×_S (A ×_S V)` with an actual two-sided inverse, and
   from the actual affineness/flatness/surjectivity of a locally free vector
   group over the base.
4. **No effectivity input in the cone**: neither the gathered round-6E input
   `ContractedProductQuotients` nor the two fppf-local-on-source statements
   (Stacks 02VL/02VM) may appear in the dependency closure of the construction.
5. **No nonstandard axioms** in the round-6H headline cone.
7. **The quotient is unique up to a canonical isomorphism** over the
   prequotient, so the split construction computes the contracted product rather
   than merely producing one more candidate.
6. **The split hypothesis is satisfiable**: the trivial extension is an actual
   extension, it carries an actual splitting, and its contracted product exists
   unconditionally.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace ContractedProductSplitGuards

open Messing

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S} {K V : LocallyFreeVectorGroup S}
variable {X : VectorExtensionByGroup A K} (σ : X.Splitting)
  (φ : LocallyFreeVectorGroupHom K V)

/-- Guard (1): the splitting datum is an actual morphism of `Over S`. -/
example : A.overObj ⟶ X.E.overObj := σ.sec

/-- Guard (1): and its only clause is that it is a section of the projection. -/
example : σ.sec ≫ X.proj = 𝟙 A.overObj := σ.sec_comp_proj

/-- Guard (2): the construction produces an actual contracted-product quotient. -/
example : ContractedProductQuotient X φ := σ.contractedProductQuotient φ

/-- Guard (2): its quotient object is the actual fibre product `A ×_S V`. -/
example : (σ.contractedProductQuotient φ).Q = A.overObj ⊗ V.toGroup.overObj := rfl

/-- Guard (2): its quotient morphism is the actual constructed morphism. -/
example : (σ.contractedProductQuotient φ).q = σ.quotMap φ := rfl

/-- Guard (2): the quotient morphism really goes out of the actual prequotient
`E ×_S V`. -/
example : X.prequotient V ⟶ A.overObj ⊗ V.toGroup.overObj := σ.quotMap φ

/-- Guard (3): the trivialising chart is an actual morphism of `Over S`. -/
example : X.prequotient V ⟶ K.toGroup.overObj ⊗ (A.overObj ⊗ V.toGroup.overObj) :=
  σ.chart φ

/-- Guard (3): it has an actual inverse morphism, in both directions. -/
example : σ.chart φ ≫ σ.chartInv φ = 𝟙 _ := σ.chart_comp_chartInv φ

/-- Guard (3): and in the other direction. -/
example : σ.chartInv φ ≫ σ.chart φ = 𝟙 _ := σ.chartInv_comp_chart φ

/-- Guard (3): the cover property of the quotient morphism is a theorem. -/
example : IsOverCover (σ.quotMap φ) := σ.isOverCover_quotMap φ

/-- Guard (3): a locally free vector group is faithfully flat and affine over the
base — the geometric fact the cover property rests on. -/
example (W : Over S) : IsOverCover (snd K.toGroup.overObj W) := K.isOverCover_snd W

/-- Guard (3): the invariance and torsor clauses are theorems about the actual
antidiagonal action. -/
example {Z : Over S} (k : Z ⟶ K.toGroup.overObj) (p : Z ⟶ X.prequotient V) :
    X.actPt φ k p ≫ σ.quotMap φ = p ≫ σ.quotMap φ :=
  σ.actPt_comp_quotMap φ k p

/-- Guard (6): the split hypothesis is satisfiable — the trivial extension
`A ×_S K` is an actual vector extension of `A` by `K`. -/
example : VectorExtensionByGroup A K := VectorExtensionByGroup.trivialExtension A K

/-- Guard (6): with an actual splitting. -/
example : (VectorExtensionByGroup.trivialExtension A K).Splitting :=
  VectorExtensionByGroup.trivialExtension.splitting A K

/-- Guard (6): so that its contracted product exists with no hypothesis at all. -/
example : ContractedProductQuotient (VectorExtensionByGroup.trivialExtension A K) φ :=
  VectorExtensionByGroup.trivialExtension.contractedProductQuotient A K φ

/-- Guard (6): the total space of the trivial extension is the actual product
group scheme, not a placeholder. -/
example : (VectorExtensionByGroup.trivialExtension A K).E = A.prod K.toGroup := rfl

/-- Guard (7): the quotient is unique — the comparison of two contracted-product
quotients is an actual isomorphism of `Over S`, compatible with the quotient
morphisms. -/
example (D D' : ContractedProductQuotient X φ) : D.Q ≅ D'.Q :=
  ContractedProductQuotient.iso D D'

/-- Guard (7): and the comparison really is compatible with the quotient
morphisms. -/
example (D D' : ContractedProductQuotient X φ) :
    D.q ≫ ContractedProductQuotient.compare D D' = D'.q :=
  ContractedProductQuotient.q_comp_compare D D'

end ContractedProductSplitGuards
end Dieudonne
end Va3

end

/-! ## Structural guards, checked against the environment -/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of
this project. -/
private partial def sixHGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then sixHGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => sixHGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        sixHGuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guard (4): no effectivity or descent input in the round-6H cone.** -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.contractedProductQuotient,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.isOverCover_quotMap,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.isIso_chart]
  let closure := sixHGuardClosure env roots {}
  let forbidden : List Name :=
    [``Va3.Dieudonne.Messing.ContractedProductQuotients,
     ``Va3.Dieudonne.Messing.FlatIsFppfLocalOnSource,
     ``Va3.Dieudonne.Messing.LocallyOfFinitePresentationIsFppfLocalOnSource,
     ``Va3.Dieudonne.Messing.LocallyFreeVectorGroupsAreFree]
  for n in forbidden do
    if closure.contains n then
      throwError "6H guard: the round-6H construction depends on {n}"

/-! **Guard (3): the cover property really is obtained from the chart and from
the flatness of vector groups.** -/

run_cmd do
  let env ← getEnv
  let usesConstant (n m : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "6H guard: the declaration {n} has disappeared"
    let used :=
      ci.type.getUsedConstants ++
        (match (ci.value? (allowOpaque := true)) with
          | some v => v.getUsedConstants
          | none => #[])
    unless used.contains m do
      throwError "6H guard: {n} no longer uses {m}"
  usesConstant ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.isOverCover_quotMap
    ``Va3.Dieudonne.Messing.LocallyFreeVectorGroup.isOverCover_snd
  usesConstant ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.isOverCover_quotMap
    ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.isIso_chart
  usesConstant ``Va3.Dieudonne.Messing.LocallyFreeVectorGroup.isOverCover_snd
    ``Va3.Dieudonne.Messing.LocallyFreeVectorGroup.flat_hom
  usesConstant ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.contractedProductQuotient
    ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.quotMap

/-! **Guard (5): no nonstandard axioms in the round-6H headline cone.** -/

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let required : List Name :=
    [``AlgebraicGeometry.AffineSpace.instFlatOverBase,
     ``VasiuICM.IsVectorGroupLocally.flat_hom,
     ``VasiuICM.IsVectorGroupLocally.isAffineHom_hom,
     ``VasiuICM.IsVectorGroupLocally.surjective_hom,
     ``VasiuICM.IsVectorGroupLocally.locallyOfFinitePresentation_hom,
     ``Va3.Dieudonne.Messing.LocallyFreeVectorGroup.isOverCover_snd,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.isIso_chart,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.isOverCover_quotMap,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.exists_translation_quotMap,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.actPt_comp_quotMap,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.contractedProductQuotient,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.trivialExtension,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.trivialExtension.splitting,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.trivialExtension.contractedProductQuotient,
     ``Va3.Dieudonne.Messing.ContractedProductQuotient.compare_comp_compare,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.isoTrivialQuotient]
  for declName in required do
    let axioms ← Lean.collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "6H guard: `{declName}` depends on the nonstandard axiom `{ax}`"
