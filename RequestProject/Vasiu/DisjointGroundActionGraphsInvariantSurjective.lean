import RequestProject.Vasiu.AffineTorsorGraphAlgebra
import RequestProject.Vasiu.ComaximalActionComponentsInvariantTorsorSurjective
import RequestProject.Vasiu.DisjointAffineClosedRangesComaximal

/-! Actual ground-relative action graphs give the canonical invariant tensor
surjection. Only their literal two projections and pairwise disjoint ranges
are used; native Spec/tensor comparison and CRT produce the algebraic claim.
No quotient, torsor, or orbit-cover hypothesis is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
namespace VasiuICM.FiniteGroupQuotient
variable (O A Γ : Type) [CommRing O] [CommRing A] [Algebra O A]
  [Group Γ] [Finite Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]
variable (l : Γ → (Spec (CommRingCat.of A) ⟶
    pullback (Spec.map (CommRingCat.ofHom (algebraMap O A)))
      (Spec.map (CommRingCat.ofHom (algebraMap O A)))))
  (hlfst : ∀ γ, l γ ≫ pullback.fst _ _ = 𝟙 _)
  (hlsnd : ∀ γ, l γ ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom (MulSemiringAction.toAlgHom O A γ).toRingHom))

include hlfst hlsnd in
theorem groundActionComponent_spec_graph (γ : Γ) :
    Spec.map (CommRingCat.ofHom (groundActionComponent O A Γ γ)) ≫
      (pullbackSpecIso O A A).inv = l γ := by
  have hh := congrArg (fun f => Sigma.ι (fun _ : Γ => Spec (CommRingCat.of A)) γ ≫ f)
    (torsorMap_spec_graphs O A Γ l hlfst hlsnd)
  dsimp only at hh
  simp only [← Category.assoc,ι_sigmaSpec,Sigma.ι_desc] at hh
  rw [← Spec.map_comp] at hh
  exact hh

include hlfst hlsnd in
theorem invariant_torsorMap_surjective_of_disjoint_ground_graphs
    (hd : Pairwise (fun γ δ => Disjoint (Set.range (l γ)) (Set.range (l δ)))) :
    Function.Surjective (torsorMap (invariantSubalgebra O A Γ) A Γ) := by
  apply invariant_torsorMap_surjective_of_ground_comaximal O A Γ
  intro γ δ hγδ
  apply VasiuICM.comaximal_kernels_of_disjoint_Spec_ranges
    (groundActionComponent O A Γ γ) (groundActionComponent O A Γ δ)
    (groundActionComponent_surjective O A Γ γ) (groundActionComponent_surjective O A Γ δ)
  apply Set.disjoint_left.mpr
  rintro z ⟨a,ha⟩ ⟨b,hb⟩
  have ha' : l γ a = (pullbackSpecIso O A A).inv z := by
    rw [← groundActionComponent_spec_graph O A Γ l hlfst hlsnd γ]
    change (pullbackSpecIso O A A).inv
      ((Spec.map (CommRingCat.ofHom (groundActionComponent O A Γ γ))) a) = _
    rw [ha]
  have hb' : l δ b = (pullbackSpecIso O A A).inv z := by
    rw [← groundActionComponent_spec_graph O A Γ l hlfst hlsnd δ]
    change (pullbackSpecIso O A A).inv
      ((Spec.map (CommRingCat.ofHom (groundActionComponent O A Γ δ))) b) = _
    rw [hb]
  exact Set.disjoint_left.mp (hd hγδ) ⟨a,ha'⟩ ⟨b,hb'⟩

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.groundActionComponent_spec_graph
#print axioms VasiuICM.FiniteGroupQuotient.invariant_torsorMap_surjective_of_disjoint_ground_graphs
