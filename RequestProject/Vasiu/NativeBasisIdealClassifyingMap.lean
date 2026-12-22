import RequestProject.Vasiu.NativeBasisIdealUniversalSections

/-! An actual full basis on any scheme test gives a map to the SAME native
basis ideal, with exact original P/Q and base readbacks. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
  [SmoothOfRelativeDimension 1 G.hom]
  {n : ℕ} [IsFinite (G.torsion n).hom] [Etale (G.torsion n).hom]
  {T : Scheme} (t : T ⟶ Spec (CommRingCat.of R)) (hn : 2 ≤ n)
  (P Q : SchemeHomOver t G.hom) (hb : G.IsDrinfeldBasisOver n t P Q)

theorem basisTorsionPairMap_comap_basisIdeal :
    (G.torsionPairBasisIdeal n).comap (G.basisTorsionPairMap t hn P Q hb) = ⊥ := by
  apply (G.torsionPairBasisIdeal_comap_iff n _).mpr
  exact (AnthropicBasisRepresentationAux.isDrinfeldBasisOver_congr
    G.toAnthropicRelativeGroupLaw n (G.basisTorsionPairMap_over t hn P Q hb).symm P Q
    (schemeHomOverComp (G.basisTorsionPairMap t hn P Q hb) rfl (G.torsionPairFirst n))
    (schemeHomOverComp (G.basisTorsionPairMap t hn P Q hb) rfl (G.torsionPairSecond n))
    (G.basisTorsionPairMap_first t hn P Q hb).symm
    (G.basisTorsionPairMap_second t hn P Q hb).symm).mp hb

def basisIdealClassifyingMap : T ⟶ (G.torsionPairBasisIdeal n).subscheme :=
  Classical.choose (AnthropicBasisRepresentationAux.exists_fac_of_comap_eq_bot
    (G.torsionPairBasisIdeal n) (G.basisTorsionPairMap t hn P Q hb)
    (G.basisTorsionPairMap_comap_basisIdeal t hn P Q hb))

@[reassoc] theorem basisIdealClassifyingMap_fac :
    G.basisIdealClassifyingMap t hn P Q hb ≫ (G.torsionPairBasisIdeal n).subschemeι =
      G.basisTorsionPairMap t hn P Q hb :=
  Classical.choose_spec (AnthropicBasisRepresentationAux.exists_fac_of_comap_eq_bot
    (G.torsionPairBasisIdeal n) (G.basisTorsionPairMap t hn P Q hb)
    (G.basisTorsionPairMap_comap_basisIdeal t hn P Q hb))

@[reassoc] theorem basisIdealClassifyingMap_over :
    G.basisIdealClassifyingMap t hn P Q hb ≫ G.basisIdealBase n = t := by
  rw [basisIdealBase, ← Category.assoc, basisIdealClassifyingMap_fac,
    basisTorsionPairMap_over]

@[reassoc] theorem basisIdealClassifyingMap_first :
    G.basisIdealClassifyingMap t hn P Q hb ≫ (G.basisIdealFirst n).val = P.val := by
  change G.basisIdealClassifyingMap t hn P Q hb ≫ (G.torsionPairBasisIdeal n).subschemeι ≫ _ = _
  rw [← Category.assoc, basisIdealClassifyingMap_fac, basisTorsionPairMap_first]

@[reassoc] theorem basisIdealClassifyingMap_second :
    G.basisIdealClassifyingMap t hn P Q hb ≫ (G.basisIdealSecond n).val = Q.val := by
  change G.basisIdealClassifyingMap t hn P Q hb ≫ (G.torsionPairBasisIdeal n).subschemeι ≫ _ = _
  rw [← Category.assoc, basisIdealClassifyingMap_fac, basisTorsionPairMap_second]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.basisTorsionPairMap_comap_basisIdeal
#print axioms VasiuICM.CommGroupSchemeOver.basisIdealClassifyingMap_over
#print axioms VasiuICM.CommGroupSchemeOver.basisIdealClassifyingMap_first
#print axioms VasiuICM.CommGroupSchemeOver.basisIdealClassifyingMap_second
