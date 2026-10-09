import RequestProject.Reuse.AnthropicLocalTorsionRigidity
import RequestProject.Crystalline.AnthropicRelativeGroupLawBridge
import RequestProject.Crystalline.AbelianSchemeCore

/-!
# Specialization on the actual torsion scheme over a local base

The geometric rigidity proof is applied to the existing carrier
`G.torsion n`, constructed as the actual pullback of `G.mulByN n` along
`G.one`. Reduction of integral sections to a residue field is injective.
No new group carrier, Néron-model assumption, or generic-extension axiom occurs.

The donor proof and its license are recorded in
`RequestProject/Reuse/Anthropic/NOS_EXTRACTION.md`.
-/

set_option autoImplicit false
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

/-- The actual intrinsic multiplication is formally unramified when its
integer multiplier is invertible on the local base. -/
theorem formallyUnramified_mulByN_of_isUnit_of_isLocalRing
    (n : ℕ) (hn : IsUnit (n : R)) : FormallyUnramified (G.mulByN n) := by
  rw [← G.toAnthropicRelativeGroupLaw_schemeNsmul n]
  exact G.toAnthropicRelativeGroupLaw.formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
    G.toAnthropicRelativeGroupLaw_commutative n hn

/-- The actual torsion scheme is formally unramified over the local base. -/
theorem formallyUnramified_torsion_of_isUnit_of_isLocalRing
    (n : ℕ) (hn : IsUnit (n : R)) : FormallyUnramified (G.torsion n).hom := by
  haveI : FormallyUnramified (G.mulByN n) :=
    G.formallyUnramified_mulByN_of_isUnit_of_isLocalRing n hn
  change FormallyUnramified (pullback.snd (G.mulByN n) G.one)
  exact MorphismProperty.pullback_snd (P := @FormallyUnramified) _ _ inferInstance

/-- Pull back actual sections of the existing torsion scheme. -/
def torsionSectionRestrict {T Z : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (p : Z ⟶ T) (n : ℕ) :
    SchemeHomOver t (G.torsion n).hom →
      SchemeHomOver (p ≫ t) (G.torsion n).hom :=
  GoodReductionJacobian.schemeHomOverComp p rfl

/-- Actual torsion-scheme sections on a connected test scheme are determined
by their pullback along any nonempty test map. -/
theorem torsionSectionRestrict_injective [IsSeparated G.hom] [LocallyOfFiniteType G.hom]
    {T Z : Scheme.{u}} [PreconnectedSpace T] [Nonempty Z]
    (t : T ⟶ Spec (CommRingCat.of R)) (p : Z ⟶ T)
    (n : ℕ) (hn : IsUnit (n : R)) :
    Function.Injective (G.torsionSectionRestrict t p n) := by
  haveI : FormallyUnramified (G.torsion n).hom :=
    G.formallyUnramified_torsion_of_isUnit_of_isLocalRing n hn
  haveI : LocallyOfFiniteType (G.mulByN n ≫ G.hom) := by
    rw [G.mulByN_comp_hom n]
    infer_instance
  haveI : LocallyOfFiniteType (G.mulByN n) := locallyOfFiniteType_of_comp _ G.hom
  haveI : LocallyOfFiniteType (G.torsion n).hom := by
    change LocallyOfFiniteType (pullback.snd (G.mulByN n) G.one)
    infer_instance
  haveI : IsSeparated (G.mulByN n ≫ G.hom) := by
    rw [G.mulByN_comp_hom n]
    infer_instance
  haveI : IsSeparated (G.mulByN n) := IsSeparated.of_comp _ G.hom
  haveI : IsSeparated (G.torsion n).hom := by
    change IsSeparated (pullback.snd (G.mulByN n) G.one)
    infer_instance
  intro x y h
  apply Subtype.ext
  exact AlgebraicGeometry.eq_of_comp_eq_of_formallyUnramified_of_preconnectedSpace
    (G.torsion n).hom x.1 y.1 (x.2.trans y.2.symm) p
      (congrArg Subtype.val h)

/-- Reduction to the residue field is injective on sections of the actual
torsion scheme over any local test algebra. -/
theorem torsionSectionRestrict_residue_injective
    [IsSeparated G.hom] [LocallyOfFiniteType G.hom]
    (O : Type u) [CommRing O] [IsLocalRing O]
    (t : Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of R))
    (n : ℕ) (hn : IsUnit (n : R)) :
    Function.Injective (G.torsionSectionRestrict t
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))) n) := by
  letI : PreconnectedSpace (Spec (CommRingCat.of O)) :=
    AnthropicLocalTorsionRigidity.preconnectedSpace_spec_of_isLocalRing O
  letI : Nonempty (Spec (CommRingCat.of (IsLocalRing.ResidueField O)) : Scheme.{u}) :=
    ⟨IsLocalRing.closedPoint (IsLocalRing.ResidueField O)⟩
  exact G.torsionSectionRestrict_injective t
    (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))) n hn

end VasiuICM.CommGroupSchemeOver

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Prime-to-residue-characteristic specialization is injective on integral
torsion sections of the existing abelian scheme. -/
theorem torsionSectionRestrict_residue_injective
    (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
    (n : ℕ) (hn : IsUnit (n : R)) :
    Function.Injective (A.toCommGroupSchemeOver.torsionSectionRestrict
      (𝟙 (Spec (CommRingCat.of R)))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) n) :=
  A.toCommGroupSchemeOver.torsionSectionRestrict_residue_injective R (𝟙 _) n hn

end VasiuICM.AbelianSchemeCore

