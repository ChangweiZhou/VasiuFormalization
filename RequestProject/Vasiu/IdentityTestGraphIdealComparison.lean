import RequestProject.Crystalline.DrinfeldCarrierGraphTransport

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.DrinfeldCarrierTransport
variable {X T : Scheme.{u}} (p : X ⟶ T) [IsSeparated p]

theorem identityTest_graph_ker_comap (a : T ⟶ X) (ha : a ≫ p = 𝟙 T) :
    a.ker.comap (pullback.fst p (𝟙 T)) = (graphOver p a ha).ker := by
  letI : IsClosedImmersion (a ≫ p) := by rw [ha]; infer_instance
  letI : IsClosedImmersion a := IsClosedImmersion.of_comp a p
  have h : IsPullback (graphOver p a ha) (𝟙 T) (pullback.fst p (𝟙 T)) a :=
    IsPullback.of_vert_isIso ⟨by simp only [graphOver_fst,Category.id_comp]⟩
  exact ker_comap_of_isPullback h

theorem identityTest_prodKerGraph (n : ℕ) (a : Fin n → (T ⟶ X))
    (ha : ∀ i, a i ≫ p = 𝟙 T) :
    (∏ i, (a i).ker).comap (pullback.fst p (𝟙 T)) = prodKerGraph p a ha := by
  classical
  rw [prodKerGraph_eq_prod,comap_finsetProd]
  apply Finset.prod_congr rfl
  intro i hi
  exact identityTest_graph_ker_comap p (a i) (ha i)
end VasiuICM.DrinfeldCarrierTransport
#print axioms VasiuICM.DrinfeldCarrierTransport.identityTest_graph_ker_comap
#print axioms VasiuICM.DrinfeldCarrierTransport.identityTest_prodKerGraph
