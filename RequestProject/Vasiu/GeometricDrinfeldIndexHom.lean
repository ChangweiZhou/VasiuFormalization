import RequestProject.Vasiu.GeometricDrinfeldBasisSectionSpan
import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! Actual geometric graph bases give faithful and spanning native index homs. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {K : Type u} [Field K] [IsAlgClosed K]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of K)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
variable {n : ℕ} [NeZero n] [Etale (G.torsion n).hom]
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom)
variable (hb : G.IsDrinfeldBasisOver n (𝟙 _) P Q)
variable (hP : (schemeHomOverToOverHom P)^n=1)
variable (hQ : (schemeHomOverToOverHom Q)^n=1)

include hb in
theorem geometricBasis_indexHom_injective :
    Function.Injective (G.drinfeldIndexHom (𝟙 _) P Q hP hQ) := by
  intro z w h
  have hh := congrArg (fun f : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.overObj => f.left) h
  change (G.drinfeldIndexHom (𝟙 _) P Q hP hQ (Multiplicative.ofAdd z.toAdd)).left =
    (G.drinfeldIndexHom (𝟙 _) P Q hP hQ (Multiplicative.ofAdd w.toAdd)).left at hh
  rw [G.drinfeldIndexHom_left,G.drinfeldIndexHom_left] at hh
  have hi := G.geometricBasis_tuple_injective P Q hb hh
  have hz : z.toAdd = w.toAdd := DrinfeldIndex.pairEquiv.injective hi
  exact congrArg Multiplicative.ofAdd hz

include hb in
theorem geometricBasis_indexHom_span (hn : 2 ≤ n)
    (T : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom)
    (hT : (schemeHomOverToOverHom T)^n=1) :
    ∃ z : ZMod n × ZMod n,
      G.drinfeldIndexHom (𝟙 _) P Q hP hQ (Multiplicative.ofAdd z) =
        schemeHomOverToOverHom T := by
  obtain ⟨i,hi⟩ := G.geometricBasis_section_span hn P Q hb T hT
  refine ⟨DrinfeldIndex.pairEquiv.symm i, ?_⟩
  apply Over.OverMorphism.ext
  rw [G.drinfeldIndexHom_left,Equiv.apply_symm_apply]
  exact hi

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.geometricBasis_indexHom_injective
#print axioms VasiuICM.CommGroupSchemeOver.geometricBasis_indexHom_span
