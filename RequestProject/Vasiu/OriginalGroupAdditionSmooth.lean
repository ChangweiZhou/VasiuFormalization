import RequestProject.Crystalline.AnthropicRelativeGroupLawBridge
import RequestProject.Reuse.AnthropicRelativeGroupDifferential
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Smoothness of the ORIGINAL multiplication, from the accepted group shear
cartesian square, and its literal restriction to two open summands. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (.of R)))

theorem toAnthropicRelativeGroupLaw_multiplication :
    G.toAnthropicRelativeGroupLaw.multiplication = G.mul := by
  change pullback.lift (pullback.fst G.hom G.hom) (pullback.snd G.hom G.hom)
    pullback.condition ≫ G.mul = G.mul
  rw [pullback.lift_fst_snd,Category.id_comp]

theorem multiplication_isPullback :
    IsPullback G.mul (pullback.fst G.hom G.hom) G.hom G.hom := by
  have h := G.toAnthropicRelativeGroupLaw.isPullback_mul_fst
  change IsPullback G.toAnthropicRelativeGroupLaw.multiplication
    (pullback.fst G.hom G.hom) G.hom G.hom at h
  rwa [G.toAnthropicRelativeGroupLaw_multiplication] at h

theorem multiplication_smooth [Smooth G.hom] : Smooth G.mul :=
  MorphismProperty.of_isPullback (P := @Smooth) G.multiplication_isPullback.flip inferInstance

def openPairInclusion (U V : G.carrier.Opens) :
    pullback (U.ι ≫ G.hom) (V.ι ≫ G.hom) ⟶ pullback G.hom G.hom :=
  pullback.map (U.ι ≫ G.hom) (V.ι ≫ G.hom) G.hom G.hom U.ι V.ι (𝟙 _)
    (by simp) (by simp)

instance openPairInclusion_isOpenImmersion (U V : G.carrier.Opens) :
    IsOpenImmersion (G.openPairInclusion U V) := by
  unfold openPairInclusion
  infer_instance

def openPairAddition (U V : G.carrier.Opens) :
    pullback (U.ι ≫ G.hom) (V.ι ≫ G.hom) ⟶ G.carrier :=
  G.openPairInclusion U V ≫ G.mul

theorem openPairAddition_smooth [Smooth G.hom] (U V : G.carrier.Opens) :
    Smooth (G.openPairAddition U V) := by
  letI : Smooth G.mul := G.multiplication_smooth
  unfold openPairAddition
  infer_instance

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.toAnthropicRelativeGroupLaw_multiplication
#print axioms VasiuICM.CommGroupSchemeOver.multiplication_isPullback
#print axioms VasiuICM.CommGroupSchemeOver.multiplication_smooth
#print axioms VasiuICM.CommGroupSchemeOver.openPairAddition_smooth
