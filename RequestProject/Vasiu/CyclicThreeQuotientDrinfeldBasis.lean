import RequestProject.Vasiu.CyclicThreeTargetBasisOfCoverage
import RequestProject.Vasiu.CyclicThreeTargetTorsionLabelSurjective

/-! A genuine surjective native group morphism with the displayed cyclic
kernel scheme transports the original full 3N basis to the original target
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

 theorem cyclicQuotient_isDrinfeldBasis
    [IsSeparated G.hom] [IsSeparated H.hom] [SmoothOfRelativeDimension 1 G.hom]
    (N : ℕ) [NeZero N] [Etale (G.torsion (3*N)).hom] [Etale (H.torsion N).hom]
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ] [Surjective φ.left]
    (hcomm : G.mulByN N ≫ φ.left = φ.left ≫ H.mulByN N)
    (hkill : pullback.fst φ.left H.one ≫ G.mulByN 3 =
      pullback.snd φ.left H.one ≫ G.one)
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (hb : G.IsDrinfeldBasisOver (3*N) (𝟙 S) A B)
    (hker : ((schemeHomOverToOverHom A)^N) ≫ φ = 1)
    (e : (∐ fun _ : Fin 3 => S) ≅ pullback φ.left H.one)
    (he : ∀ i : Fin 3, Sigma.ι (fun _ : Fin 3 => S) i ≫ e.hom ≫
      pullback.fst φ.left H.one =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (3*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv ((N : ZMod (3*N)) * (i.val : ZMod (3*N)), 0))) :
    H.IsDrinfeldBasisOver N (𝟙 S)
      (G.cyclicImageFirst H φ A) (G.cyclicImageSecond H φ B) := by
  have hbound : 2 ≤ 3*N := by have := NeZero.pos N; omega
  letI : Surjective (G.cyclicTargetTorsionLabelMap H φ N hbound A B hb hker) :=
    G.cyclicTargetTorsionLabelMap_surjective H N φ hcomm hkill A B hb hker e he hbound
  exact G.cyclicTarget_isDrinfeldBasis_of_coverage H N φ A B hb hbound hker e he

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicQuotient_isDrinfeldBasis
