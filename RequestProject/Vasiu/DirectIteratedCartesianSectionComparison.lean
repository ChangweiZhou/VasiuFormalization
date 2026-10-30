import RequestProject.Vasiu.SectionBaseChangeLiftIteration

/-! Direct versus iterated SAME Cartesian family, including arbitrary
sections. The base square and section projection equality are explicit. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {X S T U : Scheme.{u}} (p : X ⟶ S) (a : T ⟶ S) (b : U ⟶ T)
  (c : U ⟶ S) (h : c = b ≫ a)

def directIteratedCartesianIso : pullback p c ≅ pullback (pullback.snd p a) b := by
  subst c
  exact (iteratedTargetPullbackIso p a b).symm

@[reassoc] theorem directIteratedCartesianIso_fst_fst :
    (directIteratedCartesianIso p a b c h).hom ≫
      pullback.fst (pullback.snd p a) b ≫ pullback.fst p a = pullback.fst p c := by
  subst c
  change (iteratedTargetPullbackIso p a b).inv ≫ _ ≫ _ = _
  rw [← iteratedTargetPullbackIso_hom_fst,Iso.inv_hom_id_assoc]

@[reassoc] theorem directIteratedCartesianIso_snd :
    (directIteratedCartesianIso p a b c h).hom ≫
      pullback.snd (pullback.snd p a) b = pullback.snd p c := by
  subst c
  change (iteratedTargetPullbackIso p a b).inv ≫ _ = _
  rw [← iteratedTargetPullbackIso_hom_snd,Iso.inv_hom_id_assoc]

include h in
theorem directIteratedCartesianIso_section
    (s : U ⟶ pullback p c) (hs : s ≫ pullback.snd p c = 𝟙 U)
    (t : T ⟶ pullback p a) (ht : t ≫ pullback.snd p a = 𝟙 T)
    (hst : s ≫ pullback.fst p c = b ≫ t ≫ pullback.fst p a) :
    s ≫ (directIteratedCartesianIso p a b c h).hom =
      sectionBaseChangeLift (pullback.snd p a) t ht b := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc,directIteratedCartesianIso_fst_fst,
        sectionBaseChangeLift_fst_assoc]
      exact hst
    · simp only [Category.assoc,pullback.condition,directIteratedCartesianIso_snd_assoc,
        sectionBaseChangeLift_fst_assoc]
      rw [← Category.assoc,hs,Category.id_comp,sectionBaseChangeLift_snd_assoc]
  · rw [Category.assoc,directIteratedCartesianIso_snd,hs,sectionBaseChangeLift_snd]

end VasiuICM
#print axioms VasiuICM.directIteratedCartesianIso_fst_fst
#print axioms VasiuICM.directIteratedCartesianIso_snd
#print axioms VasiuICM.directIteratedCartesianIso_section
