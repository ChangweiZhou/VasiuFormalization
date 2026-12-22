import RequestProject.Crystalline.MultiplicationByN

/-! The native pullback functor maps actual group homomorphisms to the native
base-changed group structures, with the literal first-projection readback. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S T : Scheme} (G H : CommGroupSchemeOver S) (t : T ⟶ S)
variable (q : G.overObj ⟶ H.overObj) [IsMonHom q]

def nativeBaseChangeOverHom : (G.baseChange t).overObj ⟶ (H.baseChange t).overObj :=
  (Over.pullback t).map q

instance nativeBaseChangeOverHom_isMonHom : IsMonHom (G.nativeBaseChangeOverHom H t q) := by
  letI : MonObj ((Over.pullback t).obj G.overObj) :=
    ((Over.pullback t).mapMon.obj (Mon.mk G.overObj)).mon
  letI : MonObj ((Over.pullback t).obj H.overObj) :=
    ((Over.pullback t).mapMon.obj (Mon.mk H.overObj)).mon
  change IsMonHom ((Over.pullback t).map q)
  infer_instance

@[reassoc] theorem nativeBaseChangeOverHom_fst :
    (G.nativeBaseChangeOverHom H t q).left ≫ pullback.fst H.hom t =
      pullback.fst G.hom t ≫ q.left := by
  simp [nativeBaseChangeOverHom,Over.pullback]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.nativeBaseChangeOverHom_isMonHom
#print axioms VasiuICM.CommGroupSchemeOver.nativeBaseChangeOverHom_fst
