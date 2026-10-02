import RequestProject.Conditional.FiniteLevelHeckeTranslations
import RequestProject.Conditional.CofinalLevelLimit

/-!
# Actual compatible levels for translated all-level morphisms

Source: Va3, §3.2.3(1′)-(2), and the reverse implication in Lemma 6.2.3
(the paragraph at line 4712 of `.codex-runs/Va3_2003-readback.tex`, recovered
from Git blob `caea0e1cde70a2cd7615aa00740bce342995d380`). The source morphism
is equivariant on the all-level objects; smooth finite-type models are their
compact-open quotients. The following is the explicit group/quotient argument
needed to pass a translated morphism to compatible finite levels.

For a continuous homomorphism `phi : Gamma →* Delta`, source level `K`, target
level `L`, and translation `g`, the actual subgroup
`K ∩ phi⁻¹(g⁻¹ L g)` is compact open. Compactness comes from intersecting the
closed preimage with `K`; the preimage alone need not be compact. These
refinements, with `K` varying, are cofinal among source levels. No cofinality
of the preimages alone is asserted.

An actual equivariant all-level morphism consequently induces a unique map
from this refined quotient to the target quotient, compatible with source and
target transition maps. The containment is proved from the construction, not
supplied as a source conclusion. Existing finite-level systems supply the
quotient schemes and their universal properties. This does not construct a
Shimura tower or the all-level generic Shimura morphism from nothing, and
asserts no full-group action at a fixed finite level.
-/

noncomputable section
namespace VasiuICM.FiniteLevel
open AlgebraicGeometry CategoryTheory
universe u v w

namespace CompactOpenSubgroup
variable {Gamma : Type v} {Delta : Type w}
  [Group Gamma] [TopologicalSpace Gamma]
  [Group Delta] [TopologicalSpace Delta] [IsTopologicalGroup Delta]

/-- An actual compact-open source level on which translation by `g` of a
`phi`-equivariant map descends to the target level `L`. -/
def refineForMap (K : CompactOpenSubgroup Gamma) (phi : Gamma →* Delta)
    (hphi : Continuous phi) (L : CompactOpenSubgroup Delta) (g : Delta) :
    CompactOpenSubgroup Gamma where
  toSubgroup := K.toSubgroup ⊓
    L.toSubgroup.comap ((MulAut.conj g).toMonoidHom.comp phi)
  isCompact' := K.isCompact.inter_right
    (L.isClosed.preimage ((IsTopologicalGroup.continuous_conj g).comp hphi))
  isOpen' := K.isOpen.inter
    (L.isOpen.preimage ((IsTopologicalGroup.continuous_conj g).comp hphi))

@[simp]
theorem mem_refineForMap (K : CompactOpenSubgroup Gamma) (phi : Gamma →* Delta)
    (hphi : Continuous phi) (L : CompactOpenSubgroup Delta) (g : Delta) (k : Gamma) :
    k ∈ K.refineForMap phi hphi L g ↔ k ∈ K ∧ g * phi k * g⁻¹ ∈ L := Iff.rfl

theorem refineForMap_le (K : CompactOpenSubgroup Gamma) (phi : Gamma →* Delta)
    (hphi : Continuous phi) (L : CompactOpenSubgroup Delta) (g : Delta) :
    (K.refineForMap phi hphi L g).toSubgroup ≤ K.toSubgroup := fun _ hk => hk.1

/-- The precise conjugate-level containment needed by finite-level descent
is a theorem of the constructed subgroup. -/
theorem refineForMap_compatible (K : CompactOpenSubgroup Gamma) (phi : Gamma →* Delta)
    (hphi : Continuous phi) (L : CompactOpenSubgroup Delta) (g : Delta) :
    ∀ k ∈ (K.refineForMap phi hphi L g).toSubgroup, g * phi k * g⁻¹ ∈ L :=
  fun _ hk => hk.2

/-- Compatible refinement is monotone in both actual levels. -/
theorem refineForMap_mono (phi : Gamma →* Delta) (hphi : Continuous phi)
    {K K' : CompactOpenSubgroup Gamma} {L L' : CompactOpenSubgroup Delta}
    (hK : K.toSubgroup ≤ K'.toSubgroup) (hL : L.toSubgroup ≤ L'.toSubgroup)
    (g : Delta) :
    (K.refineForMap phi hphi L g).toSubgroup ≤
      (K'.refineForMap phi hphi L' g).toSubgroup :=
  fun _ hk => ⟨hK hk.1, hL hk.2⟩

/-- This is the largest subgroup of `K` satisfying the required containment. -/
theorem le_refineForMap_iff (K : CompactOpenSubgroup Gamma) (phi : Gamma →* Delta)
    (hphi : Continuous phi) (L : CompactOpenSubgroup Delta) (g : Delta)
    (J : Subgroup Gamma) :
    J ≤ (K.refineForMap phi hphi L g).toSubgroup ↔
      J ≤ K.toSubgroup ∧ ∀ k ∈ J, g * phi k * g⁻¹ ∈ L := by
  constructor
  · intro h
    exact ⟨fun k hk => (h hk).1, fun k hk => (h hk).2⟩
  · rintro ⟨hK, hL⟩ k hk
    exact ⟨hK hk, hL k hk⟩

/-- Fixing the target level and translation still leaves a cofinal source
family, because every source level has its own compatible refinement. -/
theorem refineForMap_cofinal (phi : Gamma →* Delta) (hphi : Continuous phi)
    (L : CompactOpenSubgroup Delta) (g : Delta) :
    IsCofinalLevelIndex (fun K : CompactOpenSubgroup Gamma => K.refineForMap phi hphi L g) :=
  fun K => ⟨K, K.refineForMap_le phi hphi L g⟩

/-- The compatible levels can simultaneously be kept below the source's
smooth base level without losing cofinality. -/
theorem refineForMap_below_cofinal [IsTopologicalGroup Gamma] (K0 : CompactOpenSubgroup Gamma)
    (phi : Gamma →* Delta) (hphi : Continuous phi)
    (L : CompactOpenSubgroup Delta) (g : Delta) :
    IsCofinalLevelIndex
      (fun K : CompactOpenSubgroup Gamma => (K.inf K0).refineForMap phi hphi L g) := by
  intro K
  exact ⟨K, ((K.inf K0).refineForMap_le phi hphi L g).trans (inf_le_left K K0)⟩
end CompactOpenSubgroup

namespace IsFiniteLevelQuotient
variable {Gamma : Type v} {Delta : Type w} [Group Gamma] [Group Delta]
  {S X Y : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S}
  {rho : HeckeAction Gamma fX} {sigma : HeckeAction Delta fY}
  {K : Subgroup Gamma} {L : Subgroup Delta}
  {Q R : Scheme.{u}} {piX : X ⟶ Q} {piY : Y ⟶ R}
  (hX : IsFiniteLevelQuotient rho K piX) (hY : IsFiniteLevelQuotient sigma L piY)
  (phi : Gamma →* Delta) (u : X ⟶ Y)
  (heq : ∀ k : Gamma, (rho k).toHom ≫ u = u ≫ (sigma (phi k)).toHom)

include hY heq in
/-- Equivariance upstairs and conjugate containment prove invariance of the
translated map into the actual target quotient. -/
theorem translatedEquivariant_invariant (g : Delta)
    (hlevel : ∀ k ∈ K, g * phi k * g⁻¹ ∈ L) :
    ∀ k ∈ K, (rho k).toHom ≫ u ≫ (sigma g).toHom ≫ piY =
      u ≫ (sigma g).toHom ≫ piY := by
  intro k hk
  rw [← Category.assoc (rho k).toHom, heq k, Category.assoc]
  exact congrArg (fun z => u ≫ z)
    (hY.heckeTranslate_invariant (K := L.comap (MulAut.conj g).toMonoidHom) g
      (fun a ha => ha) (phi k) (hlevel k hk))

/-- Descend the translated all-level morphism through an actual source
quotient. Its existence is proved by the quotient universal property. -/
def translatedEquivariantDesc (g : Delta)
    (hlevel : ∀ k ∈ K, g * phi k * g⁻¹ ∈ L) : Q ⟶ R :=
  hX.desc (u ≫ (sigma g).toHom ≫ piY)
    (hY.translatedEquivariant_invariant phi u heq g hlevel)

@[reassoc (attr := simp)]
theorem proj_translatedEquivariantDesc (g : Delta)
    (hlevel : ∀ k ∈ K, g * phi k * g⁻¹ ∈ L) :
    piX ≫ hX.translatedEquivariantDesc hY phi u heq g hlevel =
      u ≫ (sigma g).toHom ≫ piY := hX.proj_desc _ _

/-- The finite-level map is uniquely determined by the prescribed translated
all-level map. -/
theorem translatedEquivariantDesc_unique (g : Delta)
    (hlevel : ∀ k ∈ K, g * phi k * g⁻¹ ∈ L) (a : Q ⟶ R)
    (ha : piX ≫ a = u ≫ (sigma g).toHom ≫ piY) :
    a = hX.translatedEquivariantDesc hY phi u heq g hlevel := by
  apply hX.hom_ext
  rw [ha, proj_translatedEquivariantDesc]

@[reassoc (attr := simp)]
theorem translatedEquivariantDesc_over (hu : u ≫ fY = fX) (g : Delta)
    (hlevel : ∀ k ∈ K, g * phi k * g⁻¹ ∈ L) :
    hX.translatedEquivariantDesc hY phi u heq g hlevel ≫ hY.structMor =
      hX.structMor := by
  apply hX.hom_ext
  simp only [proj_translatedEquivariantDesc_assoc, Category.assoc,
    proj_structMor, AutOver.toHom_over, hu]
end IsFiniteLevelQuotient

namespace FiniteLevelSystem
variable {Gamma : Type v} {Delta : Type w}
  [Group Gamma] [TopologicalSpace Gamma]
  [Group Delta] [TopologicalSpace Delta] [IsTopologicalGroup Delta]
  {S X Y : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S}
  {rho : HeckeAction Gamma fX} {sigma : HeckeAction Delta fY}
  (D : FiniteLevelSystem rho) (E : FiniteLevelSystem sigma)
  (phi : Gamma →* Delta) (hphi : Continuous phi) (u : X ⟶ Y)
  (heq : ∀ k : Gamma, (rho k).toHom ≫ u = u ≫ (sigma (phi k)).toHom)

/-- The translated all-level morphism descends at explicitly constructed
compact-open levels. There is no caller-supplied level-containment premise. -/
def refinedTranslatedMap (K : CompactOpenSubgroup Gamma)
    (L : CompactOpenSubgroup Delta) (g : Delta) :
    (D (K.refineForMap phi hphi L g)).Q ⟶ (E L).Q :=
  (D _).isQuotient.translatedEquivariantDesc (E L).isQuotient phi u heq g
    (K.refineForMap_compatible phi hphi L g)

@[reassoc (attr := simp)]
theorem proj_refinedTranslatedMap (K : CompactOpenSubgroup Gamma)
    (L : CompactOpenSubgroup Delta) (g : Delta) :
    (D (K.refineForMap phi hphi L g)).proj ≫
      D.refinedTranslatedMap E phi hphi u heq K L g = u ≫ (sigma g).toHom ≫ (E L).proj :=
  (D _).isQuotient.proj_translatedEquivariantDesc _ _ _ _ _ _

@[reassoc (attr := simp)]
theorem refinedTranslatedMap_over (hu : u ≫ fY = fX)
    (K : CompactOpenSubgroup Gamma) (L : CompactOpenSubgroup Delta) (g : Delta) :
    D.refinedTranslatedMap E phi hphi u heq K L g ≫ (E L).structMor =
      (D (K.refineForMap phi hphi L g)).structMor :=
  (D _).isQuotient.translatedEquivariantDesc_over (E L).isQuotient phi u heq hu g
    (K.refineForMap_compatible phi hphi L g)

/-- Simultaneous refinement of source and target gives a commuting square
of the actual finite quotient morphisms. -/
theorem refinedTranslatedMap_natural
    {K K' : CompactOpenSubgroup Gamma} {L L' : CompactOpenSubgroup Delta}
    (hK : K.toSubgroup ≤ K'.toSubgroup) (hL : L.toSubgroup ≤ L'.toSubgroup)
    (g : Delta) :
    D.transition (CompactOpenSubgroup.refineForMap_mono phi hphi hK hL g) ≫
        D.refinedTranslatedMap E phi hphi u heq K' L' g =
      D.refinedTranslatedMap E phi hphi u heq K L g ≫ E.transition hL := by
  apply (D (K.refineForMap phi hphi L g)).isQuotient.hom_ext
  simp only [proj_transition_assoc, proj_refinedTranslatedMap,
    proj_refinedTranslatedMap_assoc, Category.assoc, proj_transition]

/-- The source refinement introduces an actual finite-etale surjective
transition within the existing smooth tower. -/
theorem refinement_transition_finite_etale_surjective
    {K0 : CompactOpenSubgroup Gamma} (hD : IsSmoothLevelTower D K0)
    (K : CompactOpenSubgroup Gamma) (hK : K.toSubgroup ≤ K0.toSubgroup)
    (L : CompactOpenSubgroup Delta) (g : Delta) :
    IsFinite (D.transition (K.refineForMap_le phi hphi L g)) ∧
      Etale (D.transition (K.refineForMap_le phi hphi L g)) ∧
      Surjective (D.transition (K.refineForMap_le phi hphi L g)) :=
  ⟨hD.finite _ hK, hD.etale _ hK, hD.surjective _ hK⟩
end FiniteLevelSystem
end VasiuICM.FiniteLevel

#print axioms VasiuICM.FiniteLevel.CompactOpenSubgroup.refineForMap
#print axioms VasiuICM.FiniteLevel.CompactOpenSubgroup.refineForMap_below_cofinal
#print axioms VasiuICM.FiniteLevel.FiniteLevelSystem.refinedTranslatedMap
#print axioms VasiuICM.FiniteLevel.FiniteLevelSystem.refinedTranslatedMap_natural
#print axioms VasiuICM.FiniteLevel.FiniteLevelSystem.refinement_transition_finite_etale_surjective
