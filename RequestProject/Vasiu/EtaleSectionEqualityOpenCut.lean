import RequestProject.Vasiu.TwoSectionEqualityClosedCut
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-! Equality of maps to an étale separated family is represented by the
existing scheme-theoretic diagonal cut, which is an open as well as closed
immersion. This is an equality on all scheme tests, not merely on points. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.SectionEqualityCut
variable {S X T : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [Etale f]

theorem diagonalKernel_isOpenImmersion :
    IsOpenImmersion (pullback.diagonal f).ker.subschemeι := by
  let d := pullback.diagonal f
  have he : (asIso d.toImage).inv ≫ d = d.ker.subschemeι := by
    calc
      (asIso d.toImage).inv ≫ d =
          (asIso d.toImage).inv ≫ (d.toImage ≫ d.imageι) :=
        congrArg (fun q => (asIso d.toImage).inv ≫ q) d.toImage_imageι.symm
      _ = d.ker.subschemeι := by
        change (asIso d.toImage).inv ≫ (asIso d.toImage).hom ≫ d.imageι = d.imageι
        simp only [Iso.inv_hom_id_assoc]
  rw [← he]
  infer_instance

theorem equalityIdeal_isOpenImmersion (P Q : T ⟶ X) (h : P ≫ f = Q ≫ f) :
    IsOpenImmersion (equalityIdeal f P Q h).subschemeι := by
  letI := diagonalKernel_isOpenImmersion f
  change IsOpenImmersion ((pullback.diagonal f).ker.comap (pullback.lift P Q h)).subschemeι
  rw [← Scheme.IdealSheafData.comapIso_hom_fst]
  infer_instance

end VasiuICM.SectionEqualityCut
#print axioms VasiuICM.SectionEqualityCut.diagonalKernel_isOpenImmersion
#print axioms VasiuICM.SectionEqualityCut.equalityIdeal_isOpenImmersion
