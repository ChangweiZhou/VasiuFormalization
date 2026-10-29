import RequestProject.Vasiu.DrinfeldCarrierSectionCombinations
import RequestProject.Crystalline.DrinfeldCarrierGraphTransport

/-! The exact product-of-graph ideals follows the actual section group map.
No reducedness, invertible level or torsion etaleness is used. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.DrinfeldCarrierTransport
variable {R : Type u} [CommRing R]
  (G H : CommGroupSchemeOver (Spec (.of R))) [IsSeparated H.hom]
  (e : G.carrier ≅ H.carrier) (he : e.hom ≫ H.hom = G.hom)
  (F : G.overObj ⟶ H.overObj) [IsMonHom F] (hF : F.left = e.hom)
  {T : Scheme.{u}} (t : T ⟶ Spec (.of R))

include hF in
theorem basisDivisorOver_comap_carrierMap (n : ℕ) (P Q : SchemeHomOver t G.hom) :
    (H.basisDivisorOver n t (mapSection G H F t P) (mapSection G H F t Q)).comap
      (carrierMap G.hom H.hom e he t) = G.basisDivisorOver n t P Q := by
  let a := G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
  let ha := G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q
  have htuple : H.toAnthropicRelativeGroupLaw.basisTupleOver n t
      (mapSection G H F t P) (mapSection G H F t Q) =
      (fun i => a i ≫ e.hom) := by
    funext i
    exact (basisTupleOver_comp G H F t n P Q i).symm.trans (by rw [hF])
  have hprod : H.basisDivisorOver n t (mapSection G H F t P) (mapSection G H F t Q) =
      prodKerGraph H.hom (fun i => a i ≫ e.hom)
        (fun i => by rw [Category.assoc,he,ha]) := by
    unfold CommGroupSchemeOver.basisDivisorOver GoodReductionJacobian.RelativeGroupLaw.basisDivisorOver
    congr 1
  rw [hprod]
  exact prodKerGraph_comap_carrierMap G.hom H.hom e he t a ha

end VasiuICM.DrinfeldCarrierTransport
#print axioms VasiuICM.DrinfeldCarrierTransport.basisDivisorOver_comap_carrierMap
