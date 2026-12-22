import RequestProject.Vasiu.OriginalMarkedFamilySwap
import RequestProject.Vasiu.OriginalMarkedFamilyBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Reverse the two ordered readbacks of a swap pullback, on symbolic
families before applying to the actual original stage. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore
variable {T : Type} [CommRing T]

theorem swapPullback_reverseComparison (M : OriginalMarkedFamily T) (phi : T →+* T)
    (e : M.family.carrier ≅ (M.baseChange phi).family.carrier)
    (ho : e.hom ≫ (M.baseChange phi).family.hom = M.family.hom)
    (hz : M.family.one ≫ e.hom = (M.baseChange phi).family.one)
    (hP : M.second.val ≫ e.hom = (M.baseChange phi).first.val)
    (hQ : M.first.val ≫ e.hom = (M.baseChange phi).second.val) :
    OriginalMarkedCarrierComparison M.family (M.swap.baseChange phi).family
      M.first M.second (M.swap.baseChange phi).first (M.swap.baseChange phi).second e :=
  ⟨ho,hz,hQ,hP⟩

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.swapPullback_reverseComparison
