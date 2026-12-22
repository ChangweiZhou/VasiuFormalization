import RequestProject.Vasiu.DrinfeldCarrierBasisDivisorTransport
import RequestProject.Vasiu.IntrinsicTorsionIdealCarrierTransport

/-! Intrinsic Drinfeld bases transport as exact ideal equalities under the
actual pointed group carrier comparison. The graph-product and literal
kernel ideals are transported by the same map of actual base-changed
carriers, and its inverse reflects their equality. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.DrinfeldCarrierTransport
variable {R : Type u} [CommRing R]
  (G H : CommGroupSchemeOver (Spec (.of R))) [IsSeparated H.hom]
  (e : G.carrier ≅ H.carrier) (he : e.hom ≫ H.hom = G.hom)
  (hpoint : G.one ≫ e.hom = H.one)
  (F : G.overObj ⟶ H.overObj) [IsMonHom F] (hF : F.left = e.hom)

include e he hpoint hF in
theorem isDrinfeldBasisOver_carrierMap_iff
    (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
    (P Q : SchemeHomOver t G.hom) :
    H.IsDrinfeldBasisOver n t (mapSection G H F t P) (mapSection G H F t Q) ↔
      G.IsDrinfeldBasisOver n t P Q := by
  have hn : G.mulByN n ≫ e.hom = e.hom ≫ H.mulByN n := by
    have hp : ((𝟙 G.overObj) ^ n) ≫ F = F ≫ ((𝟙 H.overObj) ^ n) := by
      rw [MonObj.pow_comp,MonObj.comp_pow]
      simp only [Category.id_comp,Category.comp_id]
    have hh := congrArg (fun z : G.overObj ⟶ H.overObj => z.left) hp
    change G.mulByN n ≫ F.left = F.left ≫ H.mulByN n at hh
    simpa only [hF] using! hh
  rw [H.isDrinfeldBasisOver_iff,G.isDrinfeldBasisOver_iff]
  constructor
  · intro hb
    have hc := congrArg
      (fun I => I.comap (carrierMap G.hom H.hom e he t)) hb
    try dsimp only at hc
    rwa [basisDivisorOver_comap_carrierMap G H e he F hF t,
      G.torsionIdealOver_comap_carrierMap H e he hpoint n hn t] at hc
  · intro hb
    apply comap_injective_of_isIso (carrierMap G.hom H.hom e he t)
    dsimp only
    rw [basisDivisorOver_comap_carrierMap G H e he F hF t,
      G.torsionIdealOver_comap_carrierMap H e he hpoint n hn t]
    exact hb

end VasiuICM.DrinfeldCarrierTransport
#print axioms VasiuICM.DrinfeldCarrierTransport.isDrinfeldBasisOver_carrierMap_iff
