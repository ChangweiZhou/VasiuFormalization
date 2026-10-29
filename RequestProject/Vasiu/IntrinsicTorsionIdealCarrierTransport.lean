import RequestProject.Vasiu.IntrinsicTorsionCarrierIsoTransport
import RequestProject.Crystalline.IntrinsicDrinfeldBasis
import RequestProject.Crystalline.DrinfeldCarrierGraphTransport

/-! Exact transport of the actual torsionIdealOver on every test scheme,
using the SAME carrierMap as the graph-product transport. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G H : CommGroupSchemeOver (Spec (.of R))) [IsSeparated H.hom]
  (e : G.carrier ≅ H.carrier) (he : e.hom ≫ H.hom = G.hom)
  (hpoint : G.one ≫ e.hom = H.one)

include hpoint in
theorem torsionIdealOver_comap_carrierMap (n : ℕ)
    (hn : G.mulByN n ≫ e.hom = e.hom ≫ H.mulByN n)
    {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
    (H.torsionIdealOver n t).comap (DrinfeldCarrierTransport.carrierMap G.hom H.hom e he t) =
      G.torsionIdealOver n t := by
  unfold torsionIdealOver
  rw [← Scheme.IdealSheafData.comap_comp,
    DrinfeldCarrierTransport.carrierMap_fst,Scheme.IdealSheafData.comap_comp,
    G.torsionIncl_ker_comap_carrierIso H n e hpoint hn]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.torsionIdealOver_comap_carrierMap
