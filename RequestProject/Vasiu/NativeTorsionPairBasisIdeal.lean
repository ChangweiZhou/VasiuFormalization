import RequestProject.Crystalline.IntrinsicDrinfeldBasisScheme
import RequestProject.Vasiu.NativeTorsionPairLabels
import RequestProject.Reuse.AnthropicDrinfeldBasisEqualizer

/-! The actual native full-basis ideal on the literal torsion-pair scheme,
constructed by finite-flat divisor equality, not supplied as a moduli package. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
  [SmoothOfRelativeDimension 1 G.hom]
  (n : ℕ) [IsFinite (G.torsion n).hom] [Etale (G.torsion n).hom]

theorem torsionPair_exists_basisIdeal :
    ∃ J : (G.torsionPair n).IdealSheafData, ∀ {T : Scheme} (u : T ⟶ G.torsionPair n),
      J.comap u=⊥ ↔ G.IsDrinfeldBasisOver n (u ≫ G.torsionPairBase n)
        (schemeHomOverComp u rfl (G.torsionPairFirst n))
        (schemeHomOverComp u rfl (G.torsionPairSecond n)) := by
  letI : IsFinite (G.toAnthropicRelativeGroupLaw.schemeKerStr n) :=
    (G.toAnthropicRelativeGroupLaw_schemeKerStr_property (@IsFinite) n).mpr inferInstance
  letI : Flat (G.toAnthropicRelativeGroupLaw.schemeKerStr n) :=
    (G.toAnthropicRelativeGroupLaw_schemeKerStr_property (@Flat) n).mpr inferInstance
  letI : LocallyOfFinitePresentation (G.toAnthropicRelativeGroupLaw.schemeKerStr n) :=
    (G.toAnthropicRelativeGroupLaw_schemeKerStr_property (@LocallyOfFinitePresentation) n).mpr inferInstance
  exact G.toAnthropicRelativeGroupLaw.exists_idealSheafData_comap_eq_bot_iff_isDrinfeldBasisOver
    n (G.torsionPairBase n) (G.torsionPairFirst n) (G.torsionPairSecond n)

/-- The canonical universe-polymorphic declaration is definitionally the
SAME ideal previously chosen in this native file. Both specifications are
definitionally identical; only their proof witnesses differ. -/
theorem torsionPairBasisIdeal_eq_nativeChoice :
    G.torsionPairBasisIdeal n = Classical.choose (G.torsionPair_exists_basisIdeal n) := by
  rfl

theorem torsionPairBasisIdeal_comap_iff {T : Scheme} (u : T ⟶ G.torsionPair n) :
    (G.torsionPairBasisIdeal n).comap u=⊥ ↔
      G.IsDrinfeldBasisOver n (u ≫ G.torsionPairBase n)
        (schemeHomOverComp u rfl (G.torsionPairFirst n))
        (schemeHomOverComp u rfl (G.torsionPairSecond n)) :=
  G.torsionPairBasisIdeal_comap_eq_bot_iff n u

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.torsionPairBasisIdeal
#print axioms VasiuICM.CommGroupSchemeOver.torsionPairBasisIdeal_comap_iff

#print axioms VasiuICM.CommGroupSchemeOver.torsionPairBasisIdeal_eq_nativeChoice
