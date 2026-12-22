import RequestProject.Vasiu.CyclicThreeTargetTorsionLabelOpen
import RequestProject.Vasiu.DeuringThreeCandidateDiscriminant
import RequestProject.Vasiu.WeierstrassCubicProjectiveRelativeDimension

/-! On the actual produced elliptic Deuring target, original unit three
implies étaleness of every native three-power torsion scheme. Therefore the
constructed native labels are open immersions, with no supplied étale premise.
The ellipticity hypothesis is exactly the output of the nodal-step producer. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open DeuringThreeCandidate
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
variable (a b : R) [((targetCurve a b).baseChange K).IsElliptic]
local notation "S" => Spec (CommRingCat.of K)

theorem deuringTarget_threePower_torsion_etale (h3 : IsUnit (3 : R)) (n : ℕ) :
    Etale ((projectiveCommGroupScheme ((targetCurve a b).baseChange K)).torsion (3 ^ n)).hom := by
  have hmap : algebraMap R K (3 : R) = (3 : K) := map_natCast (algebraMap R K) 3
  have h3K : IsUnit (3 : K) := by simpa only [hmap] using! h3.map (algebraMap R K)
  apply projectiveCommGroupScheme_torsion_etale ((targetCurve a b).baseChange K) (3 ^ n)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using! h3K.pow n

 theorem deuringTarget_threePower_torsionLabel_open (h3 : IsUnit (3 : R)) (n : ℕ)
    (A B : SchemeHomOver (𝟙 S) (projectiveCommGroupScheme ((targetCurve a b).baseChange K)).hom)
    (hA : (schemeHomOverToOverHom A)^(3 ^ n) = 1)
    (hB : (schemeHomOverToOverHom B)^(3 ^ n) = 1)
    (i : Fin ((3 ^ n)*(3 ^ n))) :
    IsOpenImmersion ((projectiveCommGroupScheme ((targetCurve a b).baseChange K)).torsionLabelLift (3 ^ n) A B hA hB i) := by
  letI : Etale ((projectiveCommGroupScheme ((targetCurve a b).baseChange K)).torsion (3 ^ n)).hom := deuringTarget_threePower_torsion_etale a b h3 n
  exact (projectiveCommGroupScheme ((targetCurve a b).baseChange K)).torsionLabelLift_isOpenImmersion (3 ^ n) A B hA hB i

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.deuringTarget_threePower_torsion_etale
#print axioms VasiuICM.WeierstrassCubic.deuringTarget_threePower_torsionLabel_open
