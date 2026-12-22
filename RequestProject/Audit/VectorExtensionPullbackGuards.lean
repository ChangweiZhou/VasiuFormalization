import RequestProject.Crystalline.VectorExtensionPullback

/-!
# Hostile-audit guards for the pullback of a vector extension

These guards add no mathematics.  They fail the build if the discipline of the
pullback round is broken.

1. **The pullback is the actual fibre product**: the total space of `f^*X` is the
   actual scheme-theoretic fibre product `B ×_A E` of
   `RequestProject/Crystalline/GroupSchemeFibreProduct.lean`, its projection is
   the actual first projection, and its kernel is literally the kernel of `X`.
2. **The pulled-back projection is an actual fppf cover**: flat, surjective and
   locally of finite presentation, by actual base change — no hypothesis is
   assumed.
3. **The diagonal is an actual section, and an actual homomorphism**, so the
   class of `X` in `Ext(E, K)` after pulling back along its own projection is the
   actual zero class.
4. **The contracted product exists after the base change with no split
   hypothesis**: the statement supplies both the quotient and its round-6E
   inputs.
5. **The comparison morphisms of the composition of two pullbacks are actual
   mutually inverse morphisms**, and they give an actual isomorphism of
   extensions; the descent datum is an actual `IsoByLF`.
6. **No effectivity input**: the fppf-local statements of this round may not
   depend on the general contracted-product input for `A`, on the two
   fppf-local-on-source statements, or on the freeness hypothesis for locally
   free vector groups.
7. **No nonstandard axioms** in the headline cone.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace VectorExtensionPullbackGuards

open Messing

variable {S : Scheme.{u}} {A B C : CommGroupSchemeOver S} {K V : LocallyFreeVectorGroup S}
variable (f : B.overObj ⟶ A.overObj) [IsMonHom f] (g : C.overObj ⟶ B.overObj) [IsMonHom g]

/-! ### Guard (1): the pullback is the actual fibre product -/

/-- Guard (1): the total space of the pulled-back Messing extension is the actual
fibre product of commutative group schemes. -/
example (X : MessingVectorExtension A) :
    (X.pullbackAlong f).E = CommGroupSchemeOver.fibProd f X.proj :=
  X.pullbackAlong_E f

/-- Guard (1): its projection is the actual first projection of that fibre
product. -/
example (X : MessingVectorExtension A) :
    (X.pullbackAlong f).proj = CommGroupSchemeOver.fibProdFst f X.proj :=
  X.pullbackAlong_proj f

/-- Guard (1): its kernel is literally the kernel of `X`. -/
example (X : MessingVectorExtension A) : (X.pullbackAlong f).ker = X.ker :=
  X.pullbackAlong_ker f

/-- Guard (1): the same for an extension with an identified locally free
kernel. -/
example (X : VectorExtensionByGroup A K) :
    (X.pullbackAlong f).E = CommGroupSchemeOver.fibProd f X.proj :=
  X.pullbackAlong_E f

/-- Guard (1): the canonical morphism `f^*X → X` really covers `f`. -/
example (X : MessingVectorExtension A) :
    X.pullbackHom f ≫ X.proj = (X.pullbackAlong f).proj ≫ f :=
  X.pullbackHom_comp_proj f

/-- Guard (1): the actual universal property of the fibre product is available,
with actual uniqueness. -/
example (X : MessingVectorExtension A) {Y : Over S} (p : Y ⟶ B.overObj)
    (u : Y ⟶ X.E.overObj) (h : u ≫ X.proj = p ≫ f) :
    ∃! w : Y ⟶ (X.pullbackAlong f).E.overObj,
      w ≫ (X.pullbackAlong f).proj = p ∧ w ≫ X.pullbackHom f = u :=
  X.pullbackAlong_universal f p u h

/-! ### Guard (2): the pulled-back projection is an actual fppf cover -/

/-- Guard (2): flatness, unconditionally. -/
example (X : MessingVectorExtension A) : Flat (X.pullbackAlong f).proj.left :=
  (X.pullbackAlong f).proj_flat

/-- Guard (2): surjectivity, unconditionally. -/
example (X : MessingVectorExtension A) : Surjective (X.pullbackAlong f).proj.left :=
  (X.pullbackAlong f).proj_surjective

/-- Guard (2): local finite presentation, unconditionally. -/
example (X : MessingVectorExtension A) :
    LocallyOfFinitePresentation (X.pullbackAlong f).proj.left :=
  (X.pullbackAlong f).proj_locallyOfFinitePresentation

/-! ### Guard (3): the diagonal splits, homomorphically -/

/-- Guard (3): the diagonal is an actual section of the actual projection. -/
example (X : VectorExtensionByGroup A K) :
    X.diagonalSplitting.sec ≫ (X.pullbackAlong X.proj).proj = 𝟙 X.E.overObj :=
  X.diagonalSplitting.sec_comp_proj

/-- Guard (3): and it is an actual homomorphism of group schemes. -/
example (X : VectorExtensionByGroup A K) : IsMonHom X.diagonalHomSplitting.sec :=
  X.diagonalHomSplitting.sec_isMonHom

/-- Guard (3): hence the class in `Ext(E, K)` is the actual class of the actual
trivial extension. -/
example (X : VectorExtensionByGroup A K) :
    extClassLF (X.pullbackAlong X.proj)
      = extClassLF (VectorExtensionByGroup.trivialExtension X.E K) :=
  X.extClassLF_pullbackAlongProj

/-- Guard (3): written with the actual pullback map on isomorphism classes. -/
example (X : VectorExtensionByGroup A K) :
    VectorExtensionByGroup.extPullbackLF X.proj (extClassLF X)
      = extClassLF (VectorExtensionByGroup.trivialExtension X.E K) :=
  X.extPullbackLF_proj_extClassLF

/-! ### Guard (4): the contracted product exists after the base change -/

/-- Guard (4): with no split hypothesis on `X`, and with the round-6E inputs. -/
example (X : VectorExtensionByGroup A K) (φ : LocallyFreeVectorGroupHom K V) :
    ∃ D : ContractedProductQuotient (X.pullbackAlong X.proj) φ, D.Inputs :=
  X.contractedProductQuotient_pullbackAlongProj φ

/-! ### Guard (5): composition of pullbacks and the descent datum -/

/-- Guard (5): the comparison morphism has an actual two-sided inverse. -/
example (X : VectorExtensionByGroup A K) :
    X.pullbackCompHom f g ≫ X.pullbackCompInv f g = 𝟙 _ :=
  X.pullbackCompHom_comp_inv f g

/-- Guard (5): in the other direction too. -/
example (X : VectorExtensionByGroup A K) :
    X.pullbackCompInv f g ≫ X.pullbackCompHom f g = 𝟙 _ :=
  X.pullbackCompInv_comp_hom f g

/-- Guard (5): it induces the identity on the common kernel. -/
example (X : VectorExtensionByGroup A K) :
    (X.pullbackAlong (g ≫ f)).toMessingVectorExtension.kerMap
        ((X.pullbackAlong f).pullbackAlong g).toMessingVectorExtension
        (X.pullbackCompHom f g) (X.pullbackCompHom_comp_fst f g)
      = 𝟙 X.ker.overObj :=
  X.kerMap_pullbackCompHom f g

/-- Guard (5): hence an actual isomorphism of extensions with kernel `K`. -/
example (X : VectorExtensionByGroup A K) :
    IsoByLF (X.pullbackAlong (g ≫ f)) ((X.pullbackAlong f).pullbackAlong g) :=
  X.isoByLF_pullbackAlong_comp f g

/-- Guard (5): the descent datum along the two projections of the actual fppf
cover `E ×_A E ⇉ E` is an actual isomorphism of extensions. -/
example (X : VectorExtensionByGroup A K) :
    IsoByLF ((X.pullbackAlong X.proj).pullbackAlong (X.pullbackAlong X.proj).proj)
      ((X.pullbackAlong X.proj).pullbackAlong
        (X.toMessingVectorExtension.pullbackHom X.proj)) :=
  X.isoByLF_descentDatum

/-- Guard (5): the two projections of the cover really are the two projections of
the actual fibre product, and they really are coequalised by `proj`. -/
example (X : VectorExtensionByGroup A K) :
    (X.pullbackAlong X.proj).proj ≫ X.proj
      = X.toMessingVectorExtension.pullbackHom X.proj ≫ X.proj :=
  CommGroupSchemeOver.fibProdFst_comp_base X.proj X.proj

/-- Guard (5): `Ext(−, K)` really satisfies the unit law of a contravariant
functor. -/
example :
    VectorExtensionByGroup.extPullbackLF (K := K) (𝟙 A.overObj)
      = (id : ExtVecClassLF A K → ExtVecClassLF A K) :=
  VectorExtensionByGroup.extPullbackLF_id

/-- Guard (5): and the composition law. -/
example :
    VectorExtensionByGroup.extPullbackLF (K := K) (g ≫ f)
      = VectorExtensionByGroup.extPullbackLF g ∘ VectorExtensionByGroup.extPullbackLF f :=
  VectorExtensionByGroup.extPullbackLF_comp f g

end VectorExtensionPullbackGuards
end Dieudonne
end Va3

end

/-! ## Structural guards, checked against the environment -/

open Lean in
/-- The transitive dependency closure of `roots`, restricted to declarations of
this project. -/
private partial def pullbackGuardClosure (env : Environment) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n then pullbackGuardClosure env rest seen
    else
      let seen := seen.insert n
      match env.find? n with
      | none => pullbackGuardClosure env rest seen
      | some ci =>
        let deps :=
          ci.type.getUsedConstants ++
            (match (ci.value? (allowOpaque := true)) with
              | some v => v.getUsedConstants
              | none => #[])
        let keep := deps.filter fun m =>
          (`Va3).isPrefixOf m || (`VasiuICM).isPrefixOf m || (`RequestProject).isPrefixOf m
        pullbackGuardClosure env (keep.toList ++ rest) seen

open Lean Elab Command

/-! **Guard (6): no effectivity or descent input in the pullback cone.** -/

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [``Va3.Dieudonne.Messing.VectorExtensionByGroup.pullbackAlongProj_isSplit,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.extClassLF_pullbackAlongProj,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_pullbackAlong_comp,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_descentDatum]
  let closure := pullbackGuardClosure env roots {}
  let forbidden : List Name :=
    [``Va3.Dieudonne.Messing.ContractedProductQuotients,
     ``Va3.Dieudonne.Messing.FlatIsFppfLocalOnSource,
     ``Va3.Dieudonne.Messing.LocallyOfFinitePresentationIsFppfLocalOnSource,
     ``Va3.Dieudonne.Messing.LocallyFreeVectorGroupsAreFree]
  for n in forbidden do
    if closure.contains n then
      throwError "pullback guard: the fppf-local statements depend on {n}"

/-! **Guard (1): the pullback really is built from the actual fibre product.** -/

run_cmd do
  let env ← getEnv
  let usesConstant (n m : Name) : CommandElabM Unit := do
    let some ci := env.find? n
      | throwError "pullback guard: the declaration {n} has disappeared"
    let used :=
      ci.type.getUsedConstants ++
        (match (ci.value? (allowOpaque := true)) with
          | some v => v.getUsedConstants
          | none => #[])
    unless used.contains m do
      throwError "pullback guard: {n} no longer uses {m}"
  usesConstant ``Va3.Dieudonne.Messing.MessingVectorExtension.pullbackAlong
    ``VasiuICM.CommGroupSchemeOver.fibProd
  usesConstant ``Va3.Dieudonne.Messing.MessingVectorExtension.pullbackAlong
    ``VasiuICM.CommGroupSchemeOver.fibProdFst
  usesConstant ``Va3.Dieudonne.Messing.VectorExtensionByGroup.diagonalSection
    ``VasiuICM.CommGroupSchemeOver.fibProdLift
  usesConstant ``Va3.Dieudonne.Messing.VectorExtensionByGroup.extClassLF_pullbackAlongProj
    ``Va3.Dieudonne.Messing.VectorExtensionByGroup.diagonalHomSplitting

/-! **Guard (2): the fppf-cover clauses of the pullback really come from the base
change lemmas of the fibre product.** -/

run_cmd do
  let env ← getEnv
  let closure := pullbackGuardClosure env
    [``Va3.Dieudonne.Messing.MessingVectorExtension.pullbackAlong] {}
  let required : List Name :=
    [``VasiuICM.CommGroupSchemeOver.flat_fibProdFst,
     ``VasiuICM.CommGroupSchemeOver.surjective_fibProdFst,
     ``VasiuICM.CommGroupSchemeOver.lfp_fibProdFst]
  for n in required do
    unless closure.contains n do
      throwError "pullback guard: the pulled-back extension no longer uses {n}"

/-! **Guard (7): no nonstandard axioms in the pullback headline cone.** -/

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let required : List Name :=
    [``VasiuICM.CommGroupSchemeOver.fibProd,
     ``VasiuICM.CommGroupSchemeOver.fibProdLift,
     ``VasiuICM.CommGroupSchemeOver.flat_fibProdFst,
     ``Va3.Dieudonne.Messing.MessingVectorExtension.pullbackAlong,
     ``Va3.Dieudonne.Messing.MessingVectorExtension.pullbackAlong_universal,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.pullbackAlong,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.diagonalSplitting,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.pullbackAlongProj_isSplit,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.contractedProductQuotient_pullbackAlongProj,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.extPullbackLF,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.extClassLF_pullbackAlongProj,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_pullbackAlong,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_pullbackAlong_comp,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_pullbackAlong_congr,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_descentDatum,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_pullbackAlong_id,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.extPullbackLF_id,
     ``Va3.Dieudonne.Messing.VectorExtensionByGroup.extPullbackLF_comp,
     ``Va3.Dieudonne.Messing.vectorExtensionPushoutLF_pullbackAlongProj]
  for declName in required do
    let axioms ← Lean.collectAxioms declName
    for ax in axioms do
      unless allowed.contains ax do
        throwError "pullback guard: `{declName}` depends on the nonstandard axiom `{ax}`"
