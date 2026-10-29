import RequestProject.Vasiu.SectionGeometricFibreNonempty
import RequestProject.Vasiu.IteratedTargetPullbackIso

/-! Actual arbitrary sections under direct/iterated base change. This is
used for BOTH marking sections as well as the original identity section. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S T U : Scheme.{u}} (p : X ⟶ S) (s : S ⟶ X)
  (hs : s ≫ p = 𝟙 S) (a : T ⟶ S) (f : U ⟶ T)

theorem sectionBaseChangeLift_iterated_hom :
    sectionBaseChangeLift (pullback.snd p a) (sectionBaseChangeLift p s hs a)
      (sectionBaseChangeLift_snd p s hs a) f ≫ (iteratedTargetPullbackIso p a f).hom =
    sectionBaseChangeLift p s hs (f ≫ a) := by
  apply pullback.hom_ext
  · rw [Category.assoc,iteratedTargetPullbackIso_hom_fst,← Category.assoc,
      sectionBaseChangeLift_fst,Category.assoc,sectionBaseChangeLift_fst,
      sectionBaseChangeLift_fst,Category.assoc]
  · rw [Category.assoc,iteratedTargetPullbackIso_hom_snd,
      sectionBaseChangeLift_snd,sectionBaseChangeLift_snd]

theorem sectionBaseChangeLift_iterated_inv :
    sectionBaseChangeLift p s hs (f ≫ a) ≫ (iteratedTargetPullbackIso p a f).inv =
    sectionBaseChangeLift (pullback.snd p a) (sectionBaseChangeLift p s hs a)
      (sectionBaseChangeLift_snd p s hs a) f := by
  apply (cancel_mono (iteratedTargetPullbackIso p a f).hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,sectionBaseChangeLift_iterated_hom]

end VasiuICM
#print axioms VasiuICM.sectionBaseChangeLift_iterated_hom
#print axioms VasiuICM.sectionBaseChangeLift_iterated_inv
