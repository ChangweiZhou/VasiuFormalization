import RequestProject.Vasiu.FiniteEtaleLabelLocusDescent
import Mathlib.AlgebraicGeometry.Limits

/-! A genuine labeled splitting after arbitrary base change forces the base
map into the constructed good locus. All disjointness/coverage hypotheses of
the preceding geometric lemma are discharged by the same actual iso. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM.FiniteEtaleSectionLocus
variable {X S T : Scheme.{u}} (p : X ⟶ S) [IsFinite p] [Etale p]
  {ι : Type u} [Finite ι] (a : ι → (S ⟶ X)) (ha : ∀i,a i ≫ p=𝟙 S)
  (u : T ⟶ S)

theorem range_subset_labelLocus_of_labeledIso
    (e : (∐ fun _ : ι => T) ≅ pullback p u)
    (he : ∀i,Sigma.ι (fun _ : ι => T) i ≫ e.hom=baseChangedLabel p a ha u i) :
    Set.range u ⊆ (labelLocus p a ha : Set S) := by
  have heval (i : ι) (x : T) : e.hom (Sigma.ι (fun _ : ι => T) i x) =
      baseChangedLabel p a ha u i x := congrArg (fun f => f x) (he i)
  apply range_subset_labelLocus_of_splitLabels p a ha u
  · intro i j hij
    apply Set.disjoint_iff_forall_ne.mpr
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hxy
    have h : Sigma.ι (fun _ : ι => T) i x=Sigma.ι (fun _ : ι => T) j y := by
      apply e.hom.isOpenEmbedding.injective
      rw [heval,heval]
      exact hxy
    have hh : (Sigma.mk i x : Σ _ : ι,T)=Sigma.mk j y :=
      (sigmaMk (fun _ : ι => T)).injective (by simpa only [sigmaMk_mk] using! h)
    exact hij (congrArg Sigma.fst hh)
  · intro z
    obtain ⟨⟨i,x⟩,hx⟩ := (sigmaMk (fun _ : ι => T)).surjective (e.inv z)
    refine ⟨i,x,?_⟩
    have hh := congrArg e.hom hx
    rw [sigmaMk_mk,heval] at hh
    exact hh.trans (by
      change (e.inv ≫ e.hom) z=z
      rw [Iso.inv_hom_id]
      rfl)

end VasiuICM.FiniteEtaleSectionLocus
#print axioms VasiuICM.FiniteEtaleSectionLocus.range_subset_labelLocus_of_labeledIso
