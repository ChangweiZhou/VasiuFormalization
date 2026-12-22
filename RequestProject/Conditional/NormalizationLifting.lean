import RequestProject.Conditional.GenericDominanceUniqueness

/-!
# Lifting through a relative normalization, and the extension property of normalizations

Informal source references.

* `Va3_src/Va3_2003.tex`, 3.2.3.1 5): "the normalization of `Y₁` in any pro-étale scheme over
  the spectrum of the ring of fractions of `Y₁` has the same type of extension property."
* `Va3_src/Va3_2003.tex`, 3.4.1 and 6.1.2, and `GST_src/ST.tex`, §8.2.3: integral canonical
  models are built as relative normalizations of an ambient model; their extension property
  comes from the ambient model's because a normal test scheme lifts through the normalization.

`NormalizationFirstEP.hasExtensionProperty_normalization` proves the extension property of a
relative normalization from the ambient model's, **given** the lifting clause
`NormalizationLiftsHealthyRegular` (Stacks 035Q in the shape the extension property consumes).
`GenericDominance.normalizationLiftsHealthyRegular_of_extends` reduced that clause to its
existence half `hex`, which stayed open.  This module proves it.

## The argument

Let `𝓝 = g.normalization ⟶ 𝓜` be the relative normalization of `𝓜` in `g : 𝒢 ⟶ 𝓜`, and let
`j : Y' ⟶ Y` be a morphism whose own relative normalization is an isomorphism ("`Y` is
integrally closed in `Y'`").  Given `v : Y ⟶ 𝓜` and a lift `u : Y' ⟶ 𝓝` of `j ≫ v`, form the
pullback `P = Y ×_𝓜 𝓝`.  Its projection to `Y` is integral, and `u` gives `s : Y' ⟶ P` over
`Y`; the universal property of `j.normalization ≅ Y` (Mathlib's `normalizationDesc`) turns `s`
into a section `Y ⟶ P`, whose second component is the lift.  Uniqueness is the uniqueness half
of the same universal property (`Scheme.Hom.normalization.hom_ext`).

For the test schemes, `j` is the generic fibre `Y_K ⟶ Y`.  A scheme smooth over an integrally
closed domain `O` is integrally closed in its generic fibre: normalization commutes with smooth
base change (Mathlib, Stacks 03GV) and `O` is its own normalization in `K = Frac O`.  Nothing
about finite levels, compact open subgroups or projective limits enters.

## Contents (no `sorry`, no new axioms)

* `existsUnique_lift_fromNormalization` — the lifting theorem for relative normalizations.
* `isIso_fromNormalization_genericFibreProj_of_smooth` — a smooth `O`-scheme is its own
  normalization in its generic fibre.
* `IsGenericallyNormalTestClass`, `smoothTestClass_isGenericallyNormal` — the test-class
  property the lifting needs, and its inhabitant.
* `normalizationLiftsHealthyRegular` — the lifting clause of `NormalizationFirstEP` for such a
  class; in particular for the smooth test class (`normalizationLiftsHealthyRegular_smooth`).
* `hasExtensionProperty_normalization_of_isGenericallyNormal`,
  `hasExtensionProperty_of_isNormalizationOfIn` — **[Va3, 3.2.3.1 5)]**: the extension property
  ascends from an ambient model to its relative normalization in any generic object.

For Vasiu's healthy regular class the property `IsGenericallyNormalTestClass` is the statement
that a regular `O`-flat scheme is integrally closed in its generic fibre; it is not proved here
(regular local rings being normal is not in pinned Mathlib).
-/

noncomputable section

namespace VasiuICM
namespace NormalizationLifting

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ICMGeometry SchemeNormalization AffineNormalization

universe u

/-! ## 1. Lifting through a relative normalization -/

/-- **Lifting through a relative normalization.**  If `Y` is integrally closed in `j : Y' ⟶ Y`
(its relative normalization `j.fromNormalization` is an isomorphism), then every `v : Y ⟶ 𝓜`
whose restriction along `j` lifts to the normalization `𝓝` of `𝓜` in `g` lifts uniquely, with
the prescribed restriction. -/
theorem existsUnique_lift_fromNormalization
    {G M : Scheme.{u}} (g : G ⟶ M) [QuasiCompact g] [QuasiSeparated g]
    {Y' Y : Scheme.{u}} (j : Y' ⟶ Y) [QuasiCompact j] [QuasiSeparated j]
    [IsIso j.fromNormalization]
    (v : Y ⟶ M) (u : Y' ⟶ g.normalization) (h : u ≫ g.fromNormalization = j ≫ v) :
    ∃! w : Y ⟶ g.normalization, w ≫ g.fromNormalization = v ∧ j ≫ w = u := by
  let ν := g.fromNormalization
  let s : Y' ⟶ pullback v ν := pullback.lift j u h.symm
  have hs : s ≫ pullback.fst v ν = j := pullback.lift_fst _ _ _
  have hs' : s ≫ pullback.snd v ν = u := pullback.lift_snd _ _ _
  haveI : IsIntegralHom (pullback.fst v ν) := MorphismProperty.pullback_fst _ _ inferInstance
  let d := j.normalizationDesc s (pullback.fst v ν) hs.symm
  have hjinv : j ≫ inv j.fromNormalization = j.toNormalization :=
    (IsIso.comp_inv_eq _).mpr j.toNormalization_fromNormalization.symm
  -- Every solution `w` gives the section `(𝟙, w)` of `P ⟶ Y`, and that section is forced by
  -- the universal property of the normalization of `Y` in `Y'`.
  have key : ∀ w' : Y ⟶ g.normalization, (hw' : w' ≫ ν = v) → j ≫ w' = u →
      pullback.lift (𝟙 Y) w' (by rw [Category.id_comp]; exact hw'.symm) =
        inv j.fromNormalization ≫ d := by
    intro w' hw' hjw'
    rw [← cancel_epi j.fromNormalization, IsIso.hom_inv_id_assoc]
    apply Scheme.Hom.normalization.hom_ext (f := j) _ _ (pullback.fst v ν)
    · rw [j.toNormalization_normalizationDesc, ← Category.assoc,
        j.toNormalization_fromNormalization]
      apply pullback.hom_ext
      · simp [hs]
      · simp [hs', hjw']
    · simp
    · exact j.normalizationDesc_comp _ _ _
  refine ⟨inv j.fromNormalization ≫ d ≫ pullback.snd v ν, ⟨?_, ?_⟩, ?_⟩
  · change (inv j.fromNormalization ≫ d ≫ pullback.snd v ν) ≫ ν = v
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc d,
      j.normalizationDesc_comp, IsIso.inv_hom_id_assoc]
  · rw [← Category.assoc, hjinv, ← Category.assoc, j.toNormalization_normalizationDesc, hs']
  · rintro w ⟨hw, hjw⟩
    have := congrArg (· ≫ pullback.snd v ν) (key w hw hjw)
    simpa using! this

/-- Transport of "integrally closed in" along an equality of morphisms. -/
theorem isIso_fromNormalization_of_eq {X Y : Scheme.{u}} {f f' : X ⟶ Y}
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
    (h : f = f') [IsIso f.fromNormalization] : IsIso f'.fromNormalization := by
  subst h
  assumption

/-! ## 2. Smooth schemes are integrally closed in their generic fibre -/

variable {O : Type u} [CommRing O]

instance genericInclusion_quasiCompact : QuasiCompact (genericInclusion O) := by
  unfold genericInclusion; infer_instance

instance genericInclusion_quasiSeparated : QuasiSeparated (genericInclusion O) := by
  unfold genericInclusion; infer_instance

instance genericFibreProj_quasiCompact {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O) :
    QuasiCompact (genericFibreProj fY) := by
  unfold genericFibreProj; infer_instance

instance genericFibreProj_quasiSeparated {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O) :
    QuasiSeparated (genericFibreProj fY) := by
  unfold genericFibreProj; infer_instance

/-- An integrally closed domain is its own normalization in its field of fractions. -/
theorem isIso_fromNormalization_genericInclusion [IsDomain O] [IsIntegrallyClosed O] :
    IsIso (genericInclusion O).fromNormalization := by
  obtain ⟨e, he⟩ := isNormalizationOfIn_normalizationMorphism O (FractionRing O)
  haveI := normalizationMorphism_isIso_of_isIntegrallyClosed O (FractionRing O)
  have : (specGenericMorphism O (FractionRing O)).fromNormalization =
      e.inv ≫ normalizationMorphism O (FractionRing O) := by
    rw [← he, Iso.inv_hom_id_assoc]
  change IsIso (specGenericMorphism O (FractionRing O)).fromNormalization
  rw [this]
  infer_instance

/-- **A scheme smooth over an integrally closed domain is integrally closed in its generic
fibre**: normalization commutes with the smooth base change `Y ⟶ Spec O` (Mathlib's
`normalizationPullback`, Stacks 03GV), and `Spec O` is its own normalization in `Spec K`. -/
theorem isIso_fromNormalization_genericFibreProj_of_smooth [IsDomain O]
    [IsIntegrallyClosed O] {Y : Scheme.{u}} (fY : Y ⟶ baseScheme O) [Smooth fY] :
    IsIso (genericFibreProj fY).fromNormalization := by
  haveI := isIso_fromNormalization_genericInclusion (O := O)
  have h₁ : IsIso (pullback.snd (genericInclusion O) fY).fromNormalization := by
    rw [← (genericInclusion O).normalizationPullback_snd fY]
    infer_instance
  have heq : (pullbackSymmetry fY (genericInclusion O)).hom ≫
      pullback.snd (genericInclusion O) fY = genericFibreProj fY :=
    pullbackSymmetry_hom_comp_snd _ _
  haveI : IsIso ((pullbackSymmetry fY (genericInclusion O)).hom ≫
      pullback.snd (genericInclusion O) fY).fromNormalization := by
    rw [← normalizationGenericPrecomposeHom_fromNormalization]
    haveI : IsIso (normalizationGenericPrecomposeHom (pullback.snd (genericInclusion O) fY)
        (pullbackSymmetry fY (genericInclusion O))) :=
      (normalizationGenericPrecomposeIso _ _).isIso_hom
    infer_instance
  exact isIso_fromNormalization_of_eq heq

/-! ## 3. The lifting clause for test schemes -/

/-- **Test schemes integrally closed in their generic fibre.**  Every member `Y ⟶ Spec O` of the
class is its own relative normalization in `Y_K ⟶ Y`.  For Vasiu's healthy regular schemes
(regular, flat over the DVR) this is normality; for the smooth class it is
`smoothTestClass_isGenericallyNormal`. -/
def IsGenericallyNormalTestClass (T : HealthyRegularTestClass O) : Prop :=
  ∀ ⦃Y : Scheme.{u}⦄ (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
    IsIso (genericFibreProj fY).fromNormalization

/-- The smooth test class over an integrally closed domain is generically normal. -/
theorem smoothTestClass_isGenericallyNormal [IsDomain O] [IsIntegrallyClosed O] :
    IsGenericallyNormalTestClass (HealthyRegularTestClass.smoothTestClass O) :=
  fun _ fY hY => by
    haveI : Smooth fY := hY
    exact isIso_fromNormalization_genericFibreProj_of_smooth fY

/-- **The lifting clause of the normalization-first route, proved** (Stacks 035Q in the shape
the extension property consumes): for a generically normal test class, a test morphism into the
ambient model whose generic fibre lifts to the normalization lifts uniquely. -/
theorem normalizationLiftsHealthyRegular {T : HealthyRegularTestClass O}
    (hT : IsGenericallyNormalTestClass T) (D : SchemeNormalizationData (baseScheme O)) :
    NormalizationFirstEP.NormalizationLiftsHealthyRegular T D := by
  intro Y fY hY v hv u hu
  haveI := hT fY hY
  have hcomm : (u ≫ genericFibreProj D.structureMorphism) ≫ D.genericToModel.fromNormalization =
      genericFibreProj fY ≫ v := by
    have := congrArg (· ≫ genericFibreProj D.modelToBase) hu
    simp only [Category.assoc, genericFibreMap_proj] at this
    exact this
  obtain ⟨w, ⟨hw, hjw⟩, huniq⟩ := existsUnique_lift_fromNormalization D.genericToModel
    (genericFibreProj fY) v _ hcomm
  have hwS : w ≫ D.structureMorphism = fY := by
    change w ≫ D.nu ≫ D.modelToBase = fY
    rw [← Category.assoc]
    change (w ≫ D.genericToModel.fromNormalization) ≫ D.modelToBase = fY
    rw [hw, hv]
  have hstruct : u ≫ genericFibreStruct D.structureMorphism = genericFibreStruct fY := by
    have := congrArg (· ≫ genericFibreStruct D.modelToBase) hu
    simpa only [Category.assoc, genericFibreMap_struct] using! this
  refine ⟨⟨w, hwS⟩, ⟨hw, ?_⟩, ?_⟩
  · apply genericFibre_hom_ext
    · rw [genericFibreMap_proj]
      exact hjw
    · rw [genericFibreMap_struct, hstruct]
  · rintro ⟨w', hw'S⟩ ⟨hw', hw'u⟩
    apply Subtype.ext
    refine huniq w' ⟨hw', ?_⟩
    have := congrArg (· ≫ genericFibreProj D.structureMorphism) hw'u
    simpa only [genericFibreMap_proj] using! this

/-- The lifting clause for the smooth test class over an integrally closed domain. -/
theorem normalizationLiftsHealthyRegular_smooth [IsDomain O] [IsIntegrallyClosed O]
    (D : SchemeNormalizationData (baseScheme O)) :
    NormalizationFirstEP.NormalizationLiftsHealthyRegular
      (HealthyRegularTestClass.smoothTestClass O) D :=
  normalizationLiftsHealthyRegular smoothTestClass_isGenericallyNormal D

/-! ## 4. [Va3, 3.2.3.1 5)]: the extension property ascends to relative normalizations -/

/-- **[Va3, 3.2.3.1 5)]** for a generically normal test class: the relative normalization of a
model with the extension property has the extension property. -/
theorem hasExtensionProperty_normalization_of_isGenericallyNormal
    {T : HealthyRegularTestClass O} (hT : IsGenericallyNormalTestClass T)
    (D : SchemeNormalizationData (baseScheme O))
    (hamb : HasExtensionProperty T D.modelToBase) :
    HasExtensionProperty T D.structureMorphism :=
  NormalizationFirstEP.hasExtensionProperty_normalization T D hamb
    (normalizationLiftsHealthyRegular hT D)

/-- **[Va3, 3.2.3.1 5)] for any normalization morphism.**  If `ν : 𝓝 ⟶ 𝓜` is a normalization
of `𝓜` in `g` (`SchemeNormalization.IsNormalizationOfIn`) and `𝓜 ⟶ Spec O` has the extension
property for a generically normal test class, so does `𝓝 ⟶ Spec O`. -/
theorem hasExtensionProperty_of_isNormalizationOfIn {T : HealthyRegularTestClass O}
    (hT : IsGenericallyNormalTestClass T) {G M N : Scheme.{u}} (g : G ⟶ M)
    [QuasiCompact g] [QuasiSeparated g] {ν : N ⟶ M} (hν : IsNormalizationOfIn g ν)
    {fM : M ⟶ baseScheme O} (hM : HasExtensionProperty T fM) :
    HasExtensionProperty T (ν ≫ fM) := by
  let D : SchemeNormalizationData (baseScheme O) :=
    { model := M, modelToBase := fM, generic := G, genericToModel := g }
  have hD : HasExtensionProperty T D.structureMorphism :=
    hasExtensionProperty_normalization_of_isGenericallyNormal hT D hM
  obtain ⟨e, he⟩ := hν
  refine hasExtensionProperty_of_iso e.symm ?_ hD
  change e.inv ≫ ν ≫ fM = g.fromNormalization ≫ fM
  rw [← he, Category.assoc, Iso.inv_hom_id_assoc]

end NormalizationLifting
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.NormalizationLifting.existsUnique_lift_fromNormalization
#print axioms VasiuICM.NormalizationLifting.isIso_fromNormalization_genericFibreProj_of_smooth
#print axioms VasiuICM.NormalizationLifting.normalizationLiftsHealthyRegular_smooth
#print axioms VasiuICM.NormalizationLifting.hasExtensionProperty_of_isNormalizationOfIn
