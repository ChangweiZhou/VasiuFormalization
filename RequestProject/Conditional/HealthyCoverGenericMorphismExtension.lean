import RequestProject.Conditional.HealthyCoverGenericActionExtension
import RequestProject.Foundations.GenericFibreNormalization
import RequestProject.Conditional.FiniteLevelHeckeTranslations

/-!
# Generic morphisms extended through healthy quotient covers

Source: Va3, §3.2.3(3), §3.2.2(4), and the effective Galois component
argument in the proof of Lemma 6.2.3. This module proves the morphism form of
that argument, in addition to the already checked endomorphism/action form.

A generic morphism out of a quotient with a healthy faithfully flat cover
extends uniquely to an EP target. The target is allowed to be the all-level
ambient object. Generic equivariance then extends integrally, and compatible
finite quotients are handled by their genuine categorical universal properties.
There is no finite-level EP, no fixed-finite-level full-group action, and no
smoothness or healthiness-descent assumption on the quotient source.

Translations are allowed only when the conjugated source level lies in the
target level. This is the level change required by actual Hecke translation.
The source was read from `Va3_src/Va3_2003.tex`, Git blob
`caea0e1cde70a2cd7615aa00740bce342995d380`.
-/

noncomputable section
namespace VasiuICM.ICMGeometry
open AlgebraicGeometry CategoryTheory
universe u v
variable {O : Type} [CommRing O]
  (T : HealthyRegularTestClass O) {M Y N : Scheme.{0}}
  (f : M ⟶ baseScheme O) (fY : Y ⟶ baseScheme O)
  (fN : N ⟶ baseScheme O) (hY : T.IsHealthyRegular fY)
  (hep : HasExtensionProperty T fN)
  (π : Y ⟶ M) (hπ : π ≫ f = fY)
  {Delta : Type u} [Group Delta]
  (delta : FiniteLevel.HeckeAction Delta fY)
  (hq : FiniteLevel.IsFiniteLevelQuotient delta ⊤ π)

include hY hep hπ hq in
/-- Maps out of a healthy quotient cover into an EP model are uniquely
determined by their generic fibres. The EP model may be all-level. -/
theorem hom_ext_to_ep_of_healthyQuotient {a b : M ⟶ N}
    (ha : a ≫ fN = f) (hb : b ≫ fN = f)
    (hab : genericFibreMap a ha = genericFibreMap b hb) : a = b := by
  apply hq.hom_ext
  apply hep.hom_ext hY
    (by rw [Category.assoc, ha, hπ])
    (by rw [Category.assoc, hb, hπ])
  rw [genericFibreMap_comp π hπ a ha,
    genericFibreMap_comp π hπ b hb, hab]

include hY hep hπ hq in
/-- A generic morphism from a quotient with a healthy faithfully flat cover
extends to an EP model. This constructs maps to the all-level ambient object
without invoking a finite-level extension property. -/
theorem existsUnique_genericMorphism_of_healthyQuotient
    [Flat π] [Surjective π]
    (u : genericFibre f ⟶ genericFibre fN)
    (hu : u ≫ genericFibreStruct fN = genericFibreStruct f) :
    ∃! a : {a : M ⟶ N // a ≫ fN = f}, genericFibreMap a.1 a.2 = u := by
  let πK := genericFibreMap π hπ
  obtain ⟨v, hv, hvg⟩ := hep.exists_extension fY hY (πK ≫ u) (by
    rw [Category.assoc, hu]
    exact genericFibreMap_struct π hπ)
  have hinv : ∀ sigma ∈ (⊤ : Subgroup Delta),
      (delta sigma).toHom ≫ v = v := by
    intro sigma hsigma
    have hs := FiniteLevel.AutOver.toHom_over (delta sigma)
    apply hep.hom_ext hY (by rw [Category.assoc, hv, hs]) hv
    rw [genericFibreMap_comp (delta sigma).toHom hs v hv, hvg]
    dsimp only [πK]
    rw [← Category.assoc, ← genericFibreMap_comp (delta sigma).toHom hs π hπ]
    exact congrArg (fun k => k ≫ u)
      (genericFibreMap_congr _ _ (hq.invariant sigma hsigma))
  let a := hq.desc v hinv
  have hpa : π ≫ a = v := hq.proj_desc v hinv
  have ha : a ≫ fN = f := by
    apply hq.hom_ext
    rw [← Category.assoc, hpa, hv, hπ]
  have hag : genericFibreMap a ha = u := by
    haveI : Flat πK := MorphismProperty.of_isPullback
      (P := @Flat) (GenericFibreNormalization.isPullback_genericFibreMap π hπ).flip
      inferInstance
    haveI : Surjective πK := MorphismProperty.of_isPullback
      (P := @Surjective) (GenericFibreNormalization.isPullback_genericFibreMap π hπ).flip
      inferInstance
    haveI : Epi πK := Flat.epi_of_flat_of_surjective πK
    apply (cancel_epi πK).mp
    dsimp only [πK]
    rw [← genericFibreMap_comp π hπ a ha]
    exact (genericFibreMap_congr _ _ hpa).trans hvg
  refine ⟨⟨a, ha⟩, hag, ?_⟩
  rintro ⟨b, hb⟩ hbg
  apply Subtype.ext
  exact hom_ext_to_ep_of_healthyQuotient T f fY fN hY hep π hπ delta hq hb ha
    (hbg.trans hag.symm)

variable [Flat π] [Surjective π]
  (u : genericFibre f ⟶ genericFibre fN)
  (hu : u ≫ genericFibreStruct fN = genericFibreStruct f)

/-- The actual extended morphism to the ambient EP model. -/
def extendGenericMorphismOfHealthyQuotient : {a : M ⟶ N // a ≫ fN = f} :=
  Classical.choose (existsUnique_genericMorphism_of_healthyQuotient
    T f fY fN hY hep π hπ delta hq u hu)

theorem extendGenericMorphismOfHealthyQuotient_generic :
    genericFibreMap
      (extendGenericMorphismOfHealthyQuotient T f fY fN hY hep π hπ delta hq u hu).1
      (extendGenericMorphismOfHealthyQuotient T f fY fN hY hep π hπ delta hq u hu).2 = u :=
  (Classical.choose_spec (existsUnique_genericMorphism_of_healthyQuotient
    T f fY fN hY hep π hπ delta hq u hu)).1

/-- Generic equivariance of a morphism to an EP model extends integrally.
All action maps here live on their actual all-level objects. -/
theorem extendGenericMorphismOfHealthyQuotient_equivariant
    {Gamma : Type v} [Group Gamma]
    (rhoM : FiniteLevel.HeckeAction Gamma f)
    (rhoN : FiniteLevel.HeckeAction Gamma fN)
    (hu_eq : ∀ g : Gamma,
      genericFibreMap (rhoM g).toHom (FiniteLevel.AutOver.toHom_over (rhoM g)) ≫ u =
        u ≫ genericFibreMap (rhoN g).toHom (FiniteLevel.AutOver.toHom_over (rhoN g)))
    (g : Gamma) :
    (rhoM g).toHom ≫
        (extendGenericMorphismOfHealthyQuotient T f fY fN hY hep π hπ delta hq u hu).1 =
      (extendGenericMorphismOfHealthyQuotient T f fY fN hY hep π hπ delta hq u hu).1 ≫
        (rhoN g).toHom := by
  let a := extendGenericMorphismOfHealthyQuotient T f fY fN hY hep π hπ delta hq u hu
  have hag : genericFibreMap a.1 a.2 = u :=
    extendGenericMorphismOfHealthyQuotient_generic T f fY fN hY hep π hπ delta hq u hu
  apply hom_ext_to_ep_of_healthyQuotient T f fY fN hY hep π hπ delta hq
    (by rw [Category.assoc, a.2]; exact FiniteLevel.AutOver.toHom_over (rhoM g))
    (by rw [Category.assoc, FiniteLevel.AutOver.toHom_over, a.2])
  rw [genericFibreMap_comp (rhoM g).toHom (FiniteLevel.AutOver.toHom_over (rhoM g)) a.1 a.2,
    genericFibreMap_comp a.1 a.2 (rhoN g).toHom (FiniteLevel.AutOver.toHom_over (rhoN g)), hag]
  exact hu_eq g

/-- A translate of the extended all-level map is invariant under any
source subgroup whose conjugate image lies in the target level. The subgroup
is allowed to vary with the translating element. -/
theorem translatedGenericMorphism_quotient_invariant
    {Gamma : Type v} [Group Gamma]
    (rhoM : FiniteLevel.HeckeAction Gamma f)
    (rhoN : FiniteLevel.HeckeAction Gamma fN)
    (hu_eq : ∀ g : Gamma,
      genericFibreMap (rhoM g).toHom (FiniteLevel.AutOver.toHom_over (rhoM g)) ≫ u =
        u ≫ genericFibreMap (rhoN g).toHom (FiniteLevel.AutOver.toHom_over (rhoN g)))
    {K L : Subgroup Gamma} {QN : Scheme.{0}} (πN : N ⟶ QN)
    (qN : FiniteLevel.IsFiniteLevelQuotient rhoN L πN)
    (g : Gamma) (hg : ∀ k ∈ K, g * k * g⁻¹ ∈ L) (k : Gamma) (hk : k ∈ K) :
    (rhoM k).toHom ≫
        (extendGenericMorphismOfHealthyQuotient T f fY fN hY hep π hπ delta hq u hu).1 ≫
          (rhoN g).toHom ≫ πN =
      (extendGenericMorphismOfHealthyQuotient T f fY fN hY hep π hπ delta hq u hu).1 ≫
        (rhoN g).toHom ≫ πN := by
  rw [← Category.assoc (rhoM k).toHom,
    extendGenericMorphismOfHealthyQuotient_equivariant T f fY fN hY hep π hπ
      delta hq u hu rhoM rhoN hu_eq k, Category.assoc]
  exact congrArg
    (fun z => (extendGenericMorphismOfHealthyQuotient T f fY fN hY hep π hπ delta hq u hu).1 ≫ z)
    (qN.heckeTranslate_invariant g hg k hk)

/-- After extending an equivariant generic map to the all-level ambient
object, passing to compatible finite quotients is ordinary quotient descent.
Neither quotient is asked to have EP or to carry the whole group action. -/
def quotientMapOfExtendedGenericMorphism
    {Gamma : Type v} [Group Gamma]
    (rhoM : FiniteLevel.HeckeAction Gamma f)
    (rhoN : FiniteLevel.HeckeAction Gamma fN)
    (hu_eq : ∀ g : Gamma,
      genericFibreMap (rhoM g).toHom (FiniteLevel.AutOver.toHom_over (rhoM g)) ≫ u =
        u ≫ genericFibreMap (rhoN g).toHom (FiniteLevel.AutOver.toHom_over (rhoN g)))
    {K L : Subgroup Gamma} {QM QN : Scheme.{0}}
    (πM : M ⟶ QM) (πN : N ⟶ QN)
    (qM : FiniteLevel.IsFiniteLevelQuotient rhoM K πM)
    (qN : FiniteLevel.IsFiniteLevelQuotient rhoN L πN) (hKL : K ≤ L) : QM ⟶ QN :=
  qM.desc
    ((extendGenericMorphismOfHealthyQuotient T f fY fN hY hep π hπ delta hq u hu).1 ≫ πN)
    (by
      intro k hk
      rw [← Category.assoc,
        extendGenericMorphismOfHealthyQuotient_equivariant T f fY fN hY hep π hπ
          delta hq u hu rhoM rhoN hu_eq k,
        Category.assoc, qN.invariant k (hKL hk)])

@[reassoc (attr := simp)]
theorem proj_quotientMapOfExtendedGenericMorphism
    {Gamma : Type v} [Group Gamma]
    (rhoM : FiniteLevel.HeckeAction Gamma f)
    (rhoN : FiniteLevel.HeckeAction Gamma fN)
    (hu_eq : ∀ g : Gamma,
      genericFibreMap (rhoM g).toHom (FiniteLevel.AutOver.toHom_over (rhoM g)) ≫ u =
        u ≫ genericFibreMap (rhoN g).toHom (FiniteLevel.AutOver.toHom_over (rhoN g)))
    {K L : Subgroup Gamma} {QM QN : Scheme.{0}}
    (πM : M ⟶ QM) (πN : N ⟶ QN)
    (qM : FiniteLevel.IsFiniteLevelQuotient rhoM K πM)
    (qN : FiniteLevel.IsFiniteLevelQuotient rhoN L πN) (hKL : K ≤ L) :
    πM ≫ quotientMapOfExtendedGenericMorphism T f fY fN hY hep π hπ delta hq u hu
      rhoM rhoN hu_eq πM πN qM qN hKL =
        (extendGenericMorphismOfHealthyQuotient T f fY fN hY hep π hπ delta hq u hu).1 ≫ πN :=
  qM.proj_desc _ _

end VasiuICM.ICMGeometry
#print axioms VasiuICM.ICMGeometry.existsUnique_genericMorphism_of_healthyQuotient
#print axioms VasiuICM.ICMGeometry.extendGenericMorphismOfHealthyQuotient_equivariant

#print axioms VasiuICM.ICMGeometry.quotientMapOfExtendedGenericMorphism
