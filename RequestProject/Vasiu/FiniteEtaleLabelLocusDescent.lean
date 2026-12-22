import RequestProject.Vasiu.FiniteEtaleLabelLocus
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Descent of literal label disjointness and coverage to the actual clopen
locus. The argument uses native scheme-pullback point existence, not a false
identification of arbitrary pullback points with pairs. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u v
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM.FiniteEtaleSectionLocus
variable {X S T : Scheme.{u}} (p : X ⟶ S) [IsFinite p] [Etale p]
  {ι : Type v} [Finite ι] (a : ι → (S ⟶ X)) (ha : ∀i,a i ≫ p=𝟙 S)
  (u : T ⟶ S)

def baseChangedLabel (i : ι) : T ⟶ pullback p u :=
  pullback.lift (u ≫ a i) (𝟙 _) (by rw [Category.assoc,ha i,Category.comp_id,Category.id_comp])
@[reassoc] theorem baseChangedLabel_fst (i : ι) :
    baseChangedLabel p a ha u i ≫ pullback.fst p u = u ≫ a i := pullback.lift_fst _ _ _
@[reassoc] theorem baseChangedLabel_snd (i : ι) :
    baseChangedLabel p a ha u i ≫ pullback.snd p u = 𝟙 T := pullback.lift_snd _ _ _

theorem baseChangedLabel_isPullback (i : ι) :
    IsPullback (baseChangedLabel p a ha u i) u (pullback.fst p u) (a i) := by
  have h : IsPullback (baseChangedLabel p a ha u i ≫ pullback.snd p u)
      u u (a i ≫ p) := by
    rw [baseChangedLabel_snd,ha i]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact h.of_right (baseChangedLabel_fst p a ha u i)
    (IsPullback.of_hasPullback p u).flip

theorem range_subset_labelLocus_of_splitLabels
    (hdis : Pairwise fun i j => Disjoint (Set.range (baseChangedLabel p a ha u i))
      (Set.range (baseChangedLabel p a ha u j)))
    (hcov : ∀z : (pullback p u : Scheme.{u}),∃i,∃t,baseChangedLabel p a ha u i t=z) :
    Set.range u ⊆ (labelLocus p a ha : Set S) := by
  rintro _ ⟨t,rfl⟩
  apply (mem_labelLocus_iff p a ha (u t)).mpr
  constructor
  · intro i j hij
    by_contra hne
    have he : (pullback.fst p u) (baseChangedLabel p a ha u j t) = a i (u t) := by
      change (baseChangedLabel p a ha u j ≫ pullback.fst p u) t = _
      rw [baseChangedLabel_fst]
      exact hij.symm
    obtain ⟨t',ht',_⟩ := Scheme.exists_preimage_of_isPullback
      (baseChangedLabel_isPullback p a ha u i) (baseChangedLabel p a ha u j t) (u t) he
    exact Set.disjoint_iff_forall_ne.mp (hdis hne) ⟨t',rfl⟩ ⟨t,rfl⟩ ht'
  · intro y hy
    obtain ⟨z,hz1,hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := u) y t hy
    obtain ⟨i,t',ht'⟩ := hcov z
    have ht : t'=t := by
      have hh := congrArg (pullback.snd p u) ht'
      change (baseChangedLabel p a ha u i ≫ pullback.snd p u) t' = _ at hh
      rw [baseChangedLabel_snd] at hh
      exact hh.trans hz2
    subst t'
    refine ⟨i,?_⟩
    have hh := congrArg (pullback.fst p u) ht'
    change (baseChangedLabel p a ha u i ≫ pullback.fst p u) t = _ at hh
    rw [baseChangedLabel_fst] at hh
    exact hh.trans hz1

end VasiuICM.FiniteEtaleSectionLocus
#print axioms VasiuICM.FiniteEtaleSectionLocus.baseChangedLabel_isPullback
#print axioms VasiuICM.FiniteEtaleSectionLocus.range_subset_labelLocus_of_splitLabels
