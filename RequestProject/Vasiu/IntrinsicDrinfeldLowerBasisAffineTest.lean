import RequestProject.Vasiu.IntrinsicDrinfeldLowerBasis
import RequestProject.Vasiu.IntrinsicDrinfeldBasisBaseChangeLift

/-! Lower full bases on an actual affine test of the SAME group, via its
native base change. No identity-test substitution is silently assumed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R B : Type u} [CommRing R] [CommRing B]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  (g : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of R))

theorem torsionStruct_baseChange_isPullback (n : ℕ) :
    IsPullback (G.torsionBaseChange n g) ((G.baseChange g).torsion n).hom
      (G.torsion n).hom g := by
  have h := (G.torsionBaseChange_isPullback g n).flip.paste_vert
    (IsPullback.of_hasPullback G.hom g)
  change IsPullback (G.torsionBaseChange n g)
    ((G.baseChange g).torsionIncl n ≫ (G.baseChange g).hom)
    (G.torsionIncl n ≫ G.hom) g at h
  simpa only [torsionIncl_comp_hom, torsion_hom] using! h

theorem IsDrinfeldBasisOver.lower_affineTest
    [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
    {m n : ℕ} [NeZero m] [NeZero n]
    [Etale (G.torsion n).hom] [Etale (G.torsion m).hom]
    (hn : 2 ≤ n) (hmn : m ∣ n) {P Q : SchemeHomOver g G.hom}
    (h : G.IsDrinfeldBasisOver n g P Q) :
    G.IsDrinfeldBasisOver m g
      (G.toAnthropicRelativeGroupLaw.nsmul g (n/m) P)
      (G.toAnthropicRelativeGroupLaw.nsmul g (n/m) Q) := by
  letI : IsSeparated (G.baseChange g).hom := by
    change IsSeparated (pullback.snd G.hom g)
    infer_instance
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (G.baseChange g).hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd G.hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) G.hom g inferInstance
  letI : Etale ((G.baseChange g).torsion n).hom :=
    MorphismProperty.of_isPullback (G.torsionStruct_baseChange_isPullback g n) inferInstance
  letI : Etale ((G.baseChange g).torsion m).hom :=
    MorphismProperty.of_isPullback (G.torsionStruct_baseChange_isPullback g m) inferInstance
  have hu := IsDrinfeldBasisOver.actualBaseChange G g n P Q h
  have hl := IsDrinfeldBasisOver.lower (G.baseChange g) hn hmn hu
  have hp := (G.isDrinfeldBasisOver_actualBaseChange_iff g m _ _).mp hl
  simpa only [baseChangeProjectSection_nsmul, baseChangeProjectSection_lift] using! hp

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.torsionStruct_baseChange_isPullback
#print axioms VasiuICM.CommGroupSchemeOver.IsDrinfeldBasisOver.lower_affineTest
