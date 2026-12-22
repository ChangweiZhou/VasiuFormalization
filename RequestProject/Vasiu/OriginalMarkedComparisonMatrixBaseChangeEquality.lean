import RequestProject.Vasiu.OriginalMarkedComparisonMatrixBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore
variable {T U : Type} [CommRing T] [CommRing U]

def matrixBaseChangeIsoOfEq (M : OriginalMarkedFamily T) (L : OriginalMarkedFamily U)
    (phi : T →+* U) (e : L.family.carrier ≅ (M.baseChange phi).family.carrier)
    (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    (L.matrix B).family.carrier ≅ ((M.matrix A).baseChange phi).family.carrier := e

theorem markedComparison_matrixBaseChange_of_eq (M : OriginalMarkedFamily T) (L : OriginalMarkedFamily U)
    (phi : T →+* U) (e : L.family.carrier ≅ (M.baseChange phi).family.carrier)
    (he : OriginalMarkedCarrierComparison L.family (M.baseChange phi).family
      L.first L.second (M.baseChange phi).first (M.baseChange phi).second e)
    (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) (hBA : B=A) :
    OriginalMarkedCarrierComparison (L.matrix B).family ((M.matrix A).baseChange phi).family
      (L.matrix B).first (L.matrix B).second
      ((M.matrix A).baseChange phi).first ((M.matrix A).baseChange phi).second
      (matrixBaseChangeIsoOfEq M L phi e A B) := by
  subst B
  exact markedComparison_matrixBaseChange M L phi e he A

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.markedComparison_matrixBaseChange_of_eq
