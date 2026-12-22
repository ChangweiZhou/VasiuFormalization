import RequestProject.Vasiu.CyclicDegreeTargetBasisOfCoverage
import RequestProject.Vasiu.CyclicDegreeTargetTorsionLabelSurjective

/-! A genuine surjective native group morphism with the displayed cyclic
kernel scheme transports the original full dN basis to the original target
N basis. Target coverage is proved from the actual torsion preimage; it is
not an extra hypothesis of this theorem. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)

 theorem cyclicDegreeQuotient_isDrinfeldBasis
    [IsSeparated G.hom] [IsSeparated H.hom] [SmoothOfRelativeDimension 1 G.hom]
    (d N : ℕ) [NeZero d] [NeZero N] [Etale (G.torsion (d*N)).hom] [Etale (H.torsion N).hom]
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ] [Surjective φ.left]
    (hcomm : G.mulByN N ≫ φ.left = φ.left ≫ H.mulByN N)
    (hkill : pullback.fst φ.left H.one ≫ G.mulByN d =
      pullback.snd φ.left H.one ≫ G.one)
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (hb : G.IsDrinfeldBasisOver (d*N) (𝟙 S) A B)
    (hker : ((schemeHomOverToOverHom A)^N) ≫ φ = 1)
    (hbound : 2 ≤ d*N) (I : Type u) (κ : I → ZMod (d*N))
    (e : (∐ fun _ : I => S) ≅ pullback φ.left H.one)
    (he : ∀ i : I, Sigma.ι (fun _ : I => S) i ≫ e.hom ≫
      pullback.fst φ.left H.one =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (d*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv ((N : ZMod (d*N)) * (κ i), 0))) :
    H.IsDrinfeldBasisOver N (𝟙 S)
      (G.cyclicImageFirst H φ A) (G.cyclicDegreeImageSecond H d φ B) := by
  letI : Surjective (G.cyclicDegreeTargetTorsionLabelMap H φ d N hbound A B hb hker) :=
    G.cyclicDegreeTargetTorsionLabelMap_surjective H d N φ hcomm hkill A B hb hker I κ e he hbound
  exact G.cyclicDegreeTarget_isDrinfeldBasis_of_coverage H d N φ A B hb hbound hker I κ e he

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeQuotient_isDrinfeldBasis
