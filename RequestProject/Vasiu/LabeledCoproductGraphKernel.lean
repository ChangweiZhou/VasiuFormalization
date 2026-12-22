import RequestProject.Vasiu.FiniteCoprimeIdealProduct
import RequestProject.Crystalline.GraphProductSupport

/-! The converse ideal calculation for a genuinely labeled closed coproduct.
The component morphisms must be the actual graph sections. No equality of
ideals or basis property is assumed, and no reducedness is used. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM

theorem labeledCoproductGraphKernel {C S T : Scheme.{u}}
    (p : C ⟶ S) [IsSeparated p] {t : T ⟶ S} {n : ℕ}
    (a : Fin n → (T ⟶ C)) (ha : ∀ i, a i ≫ p = t)
    (j : (∐ fun _ : Fin n => T) ⟶ pullback p t) [IsClosedImmersion j]
    (hj : ∀ i, Sigma.ι (fun _ : Fin n => T) i ≫ j = graphOver p (a i) (ha i)) :
    prodKerGraph p a ha = j.ker := by
  have hd : Pairwise fun i k => Disjoint
      (Set.range (graphOver p (a i) (ha i)))
      (Set.range (graphOver p (a k) (ha k))) := by
    intro i k hik
    apply Set.disjoint_iff_forall_ne.mpr
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    have hxy' : j ((Sigma.ι (fun _ : Fin n => T) i) x) =
        j ((Sigma.ι (fun _ : Fin n => T) k) y) := by
      simpa only [← Scheme.Hom.comp_apply, hj] using! hxy
    have he := j.isClosedEmbedding.injective hxy'
    exact hik (congrArg Sigma.fst
      ((sigmaι_eq_iff (fun _ : Fin n => T) i k x y).mp he))
  have hc : ∀ i k, i ≠ k →
      (graphOver p (a i) (ha i)).ker ⊔ (graphOver p (a k) (ha k)).ker = ⊤ := by
    intro i k hik
    apply (Scheme.IdealSheafData.support_eq_bot_iff _).mp
    rw [Scheme.IdealSheafData.support_sup]
    apply SetLike.coe_injective
    simpa only [TopologicalSpace.Closeds.coe_inf, TopologicalSpace.Closeds.coe_bot,
      Scheme.Hom.support_ker,
      (graphOver p (a i) (ha i)).isClosedEmbedding.isClosed_range.closure_eq,
      (graphOver p (a k) (ha k)).isClosedEmbedding.isClosed_range.closure_eq]
      using Set.disjoint_iff_inter_eq_empty.mp (hd hik)
  apply le_antisymm
  · intro U
    rw [ideal_prodKerGraph]
    rw [← j.iInf_ker_openCover_map_comp_apply
      (sigmaOpenCover (fun _ : Fin n => T)) U]
    simp only [sigmaOpenCover_f, hj]
    exact Ideal.prod_le_inf.trans (le_iInf fun i => Finset.inf_le
      (s := (Finset.univ : Finset (Fin n))) (Finset.mem_univ (show Fin n from i)))
  · intro U
    rw [ideal_prodKerGraph]
    have hcu : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ k ∈ Finset.univ, i ≠ k →
        (graphOver p (a i) (ha i)).ker.ideal U ⊔
        (graphOver p (a k) (ha k)).ker.ideal U = ⊤ := by
      intro i _ k _ hik
      exact congrArg (fun I : (pullback p t).IdealSheafData => I.ideal U) (hc i k hik)
    rw [finiteCoprimeIdealProduct _ Finset.univ hcu]
    simp only [Finset.mem_univ, iInf_pos]
    rw [← j.iInf_ker_openCover_map_comp_apply
      (sigmaOpenCover (fun _ : Fin n => T)) U]
    simp only [sigmaOpenCover_f, hj]
    exact le_rfl

end VasiuICM
#print axioms VasiuICM.labeledCoproductGraphKernel
