import RequestProject.Vasiu.OriginalCoefficientCommGroup
import RequestProject.Vasiu.OriginalCoefficientOperationDataExtension
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Separated

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A certificate for the ACTUAL assembled coefficient group scheme:
noetherian base, smooth relative one, separated qcfp, actual original carrier
comparison, and full readbacks of all THREE original operations. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  {A : AbelianSchemeCore (Spec (.of R))}
  {X0 : Scheme.{u}} {p0 : X0 ⟶ Spec (.of D)}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom}
  {j k : (FiniteCoefficientIndex D R)ᵒᵖ}
  (O : A.OriginalCoefficientOperationData p0 e he j) (h : k ⟶ j)
  (heq : O.CoefficientSixLawEquations h)

 def SmoothSeparatedModelCertificate : Prop :=
  let G := O.coefficientCommGroupOfSixLaws h heq
  IsNoetherianRing k.unop.1 ∧ SmoothOfRelativeDimension 1 G.hom ∧
    LocallyOfFinitePresentation G.hom ∧ QuasiCompact G.hom ∧
    QuasiSeparated G.hom ∧ IsSeparated G.hom ∧
    (∃ eG : pullback G.hom ((finiteCoefficientSpecCone D R).π.app k) ≅ A.carrier,
      eG.inv ≫ pullback.snd _ _ = A.hom) ∧
    (finiteCoefficientSpecCone D R).π.app k ≫ G.one =
      A.one ≫ e.inv ≫ finiteCoefficientBaseChangeProjection p0 k ∧
    finiteCoefficientBaseChangeProjection p0 k ≫ G.inv =
      e.hom ≫ A.inv ≫ e.inv ≫ finiteCoefficientBaseChangeProjection p0 k ∧
    finiteCoefficientBaseChangeProjection (pullback.fst p0 p0 ≫ p0) k ≫
      (relativeProductBaseChangeIso p0 ((finiteCoefficientSpecStructure D R).app k)).hom ≫ G.mul =
      (originalProductBaseChangeComparison p0
        (Spec.map (CommRingCat.ofHom (algebraMap D R))) A.hom e he).hom ≫
        A.mul ≫ e.inv ≫ finiteCoefficientBaseChangeProjection p0 k

theorem smoothSeparatedModelCertificate
    [IsNoetherianRing D] [SmoothOfRelativeDimension 1 p0]
    [LocallyOfFinitePresentation p0] [QuasiCompact p0] [QuasiSeparated p0] [IsSeparated p0] :
    O.SmoothSeparatedModelCertificate h heq := by
  let G := O.coefficientCommGroupOfSixLaws h heq
  let H := finiteCoefficientBaseChangeProjection_isPullback p0 k
  let eG := H.isoPullback.symm ≪≫ e
  have heG : eG.inv ≫ pullback.snd _ _ = A.hom := by
    change (e.inv ≫ H.isoPullback.hom) ≫ pullback.snd _ _ = A.hom
    rw [Category.assoc,H.isoPullback_hom_snd]
    exact he
  letI := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
  have hsm : SmoothOfRelativeDimension 1 G.hom :=
    MorphismProperty.pullback_snd p0 ((finiteCoefficientSpecStructure D R).app k) inferInstance
  have hfp : LocallyOfFinitePresentation G.hom := by
    change LocallyOfFinitePresentation (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k))
    infer_instance
  have hqc : QuasiCompact G.hom := by
    change QuasiCompact (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k))
    infer_instance
  have hqs : QuasiSeparated G.hom := by
    change QuasiSeparated (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k))
    infer_instance
  have hsep : IsSeparated G.hom := by
    change IsSeparated (pullback.snd p0 ((finiteCoefficientSpecStructure D R).app k))
    infer_instance
  refine ⟨inferInstance,hsm,hfp,hqc,hqs,hsep,
    ⟨eG,heG⟩,?_,?_,?_⟩
  · exact (O.extend h).one_full_readback
  · exact (O.extend h).inv_full_readback
  · exact (O.extend h).mul_full_readback

end VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData
#print axioms VasiuICM.AbelianSchemeCore.OriginalCoefficientOperationData.smoothSeparatedModelCertificate
