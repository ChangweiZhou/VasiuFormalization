import RequestProject.Vasiu.EtaleTwoSectionEqualityRepresenter
import RequestProject.Vasiu.NativeBasisTorsionPairMap

/-! Exact torsion lifts turn ambient section equalities into equalities in
the native étale torsion scheme, on every scheme test. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ)
  (P Q : SchemeHomOver t G.hom)
  (hP : (schemeHomOverToOverHom P)^n=1)
  (hQ : (schemeHomOverToOverHom Q)^n=1)

theorem torsionSectionLift_comp_eq_iff {Z : Scheme.{u}} (v : Z ⟶ T) :
    v ≫ G.torsionSectionLift t n P hP = v ≫ G.torsionSectionLift t n Q hQ ↔
      v ≫ P.val = v ≫ Q.val := by
  rw [← cancel_mono (G.torsionIncl n)]
  simp only [Category.assoc, torsionSectionLift_incl]

include hP hQ in
theorem torsionSectionEqualityRepresenter_isOpenImmersion [Etale (G.torsion n).hom]
    (P' Q' : SchemeHomOver t G.hom)
    (hP' : (schemeHomOverToOverHom P')^n=1)
    (hQ' : (schemeHomOverToOverHom Q')^n=1)
    {D : Scheme.{u}} (k : D ⟶ T)
    (hkP : k ≫ P.val = k ≫ P'.val) (hkQ : k ≫ Q.val = k ≫ Q'.val)
    (hrep : ∀ (Z : Scheme.{u}) (v : Z ⟶ T),
      (v ≫ P.val = v ≫ P'.val ∧ v ≫ Q.val = v ≫ Q'.val) ↔
        ∃! l : Z ⟶ D, l ≫ k = v) : IsOpenImmersion k := by
  letI : IsSeparated (G.torsion n).hom := by
    rw [G.torsion_hom, ← G.torsionIncl_comp_hom]
    infer_instance
  apply SectionEqualityCut.twoSectionEqualityRepresenter_isOpenImmersion
    (G.torsion n).hom
    (G.torsionSectionLift t n P hP) (G.torsionSectionLift t n P' hP')
    (G.torsionSectionLift t n Q hQ) (G.torsionSectionLift t n Q' hQ')
    (by rw [torsionSectionLift_over, torsionSectionLift_over])
    (by rw [torsionSectionLift_over, torsionSectionLift_over])
    (by rw [torsionSectionLift_over, torsionSectionLift_over]) k
  · exact (G.torsionSectionLift_comp_eq_iff t n P P' hP hP' k).mpr hkP
  · exact (G.torsionSectionLift_comp_eq_iff t n Q Q' hQ hQ' k).mpr hkQ
  · intro Z v
    rw [G.torsionSectionLift_comp_eq_iff t n P P' hP hP' v,
      G.torsionSectionLift_comp_eq_iff t n Q Q' hQ hQ' v]
    exact hrep Z v

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.torsionSectionLift_comp_eq_iff
#print axioms VasiuICM.CommGroupSchemeOver.torsionSectionEqualityRepresenter_isOpenImmersion
