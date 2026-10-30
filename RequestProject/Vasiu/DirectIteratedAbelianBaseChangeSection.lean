import RequestProject.Vasiu.DirectIteratedCartesianSectionComparison
import RequestProject.Vasiu.OriginalLocalMarkedPresentation

/-! Direct and iterated pullback of an arbitrary original section agree
under the canonical Cartesian identification, proved symbolically. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
variable {R T U : Type u} [CommRing R] [CommRing T] [CommRing U]
  (A : AbelianSchemeCore (Spec (.of R)))
  (a : Spec (.of T) ⟶ Spec (.of R)) (b : Spec (.of U) ⟶ Spec (.of T))
  (c : Spec (.of U) ⟶ Spec (.of R)) (h : c = b ≫ a)

theorem directIteratedBaseChangeIso_liftSection
    (P : SchemeHomOver (𝟙 (Spec (.of R))) A.hom) :
    (A.localMarkedLiftSection c P).val ≫ (directIteratedCartesianIso A.hom a b c h).hom =
      ((A.baseChange a).localMarkedLiftSection b (A.localMarkedLiftSection a P)).val := by
  rw [(A.baseChange a).localMarkedLiftSection_eq_sectionBaseChangeLift]
  apply directIteratedCartesianIso_section A.hom a b c h
    (A.localMarkedLiftSection c P).val (A.localMarkedLiftSection c P).property
    (A.localMarkedLiftSection a P).val (A.localMarkedLiftSection a P).property
  simp only [A.localMarkedLiftSection_eq_sectionBaseChangeLift,
    sectionBaseChangeLift_fst,h,Category.assoc]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.directIteratedBaseChangeIso_liftSection
