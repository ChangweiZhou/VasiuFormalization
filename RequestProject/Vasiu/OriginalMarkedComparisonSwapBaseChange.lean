import RequestProject.Vasiu.OriginalMarkedFamilySwap
import RequestProject.Vasiu.OriginalMarkedFamilyBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exchanging the ordered markings preserves an actual base-change marked
comparison, on the identical family isomorphism. Pure symbolic family lemma. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore
variable {T U : Type} [CommRing T] [CommRing U]

def swapBaseChangeIso (M : OriginalMarkedFamily T) (L : OriginalMarkedFamily U)
    (phi : T →+* U) (e : L.family.carrier ≅ (M.baseChange phi).family.carrier) :
    L.swap.family.carrier ≅ (M.swap.baseChange phi).family.carrier := e

theorem markedComparison_swapBaseChange (M : OriginalMarkedFamily T) (L : OriginalMarkedFamily U)
    (phi : T →+* U) (e : L.family.carrier ≅ (M.baseChange phi).family.carrier)
    (he : OriginalMarkedCarrierComparison L.family (M.baseChange phi).family
      L.first L.second (M.baseChange phi).first (M.baseChange phi).second e) :
    OriginalMarkedCarrierComparison L.swap.family (M.swap.baseChange phi).family
      L.swap.first L.swap.second (M.swap.baseChange phi).first (M.swap.baseChange phi).second
      (swapBaseChangeIso M L phi e) :=
  ⟨he.1,he.2.1,he.2.2.2,he.2.2.1⟩

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.swapBaseChangeIso
#print axioms VasiuICM.OriginalMarkedFamily.markedComparison_swapBaseChange
