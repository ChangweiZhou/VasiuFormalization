import RequestProject.Crystalline.TorsionScheme
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The literal intrinsic torsion kernel is cartesian under an actual
pointed carrier iso commuting with [n]. This transports its entire ideal
sheaf, including nilpotents; no torsion-point-set replacement is used. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{u}} (G H : CommGroupSchemeOver S) (n : ℕ)
  (e : G.carrier ≅ H.carrier)
  (hpoint : G.one ≫ e.hom = H.one)
  (hn : G.mulByN n ≫ e.hom = e.hom ≫ H.mulByN n)

def torsionCarrierIsoMap : G.torsionCarrier n ⟶ H.torsionCarrier n :=
  pullback.map (G.mulByN n) G.one (H.mulByN n) H.one e.hom (𝟙 S) e.hom hn
    (by simpa only [Category.id_comp] using! hpoint)

instance torsionCarrierIsoMap_isIso : IsIso (G.torsionCarrierIsoMap H n e hpoint hn) := by
  unfold torsionCarrierIsoMap
  infer_instance

@[reassoc] theorem torsionCarrierIsoMap_incl :
    G.torsionCarrierIsoMap H n e hpoint hn ≫ H.torsionIncl n = G.torsionIncl n ≫ e.hom := by
  simp only [torsionCarrierIsoMap,torsionIncl,pullback.map,pullback.lift_fst]

theorem torsionCarrierIsoMap_isPullback :
    IsPullback (G.torsionIncl n) (G.torsionCarrierIsoMap H n e hpoint hn)
      e.hom (H.torsionIncl n) :=
  IsPullback.of_vert_isIso ⟨(G.torsionCarrierIsoMap_incl H n e hpoint hn).symm⟩

include hpoint hn in
theorem torsionIncl_ker_comap_carrierIso [IsSeparated H.hom] :
    (H.torsionIncl n).ker.comap e.hom = (G.torsionIncl n).ker := by
  let h := G.torsionCarrierIsoMap_isPullback H n e hpoint hn
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← h.isoPullback_hom_fst,Scheme.Hom.ker_comp_of_isIso]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.torsionCarrierIsoMap
#print axioms VasiuICM.CommGroupSchemeOver.torsionCarrierIsoMap_isPullback
#print axioms VasiuICM.CommGroupSchemeOver.torsionIncl_ker_comap_carrierIso
