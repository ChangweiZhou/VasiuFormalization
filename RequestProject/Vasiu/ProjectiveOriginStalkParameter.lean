import RequestProject.Vasiu.ProjectiveParameterOrigin
import RequestProject.Vasiu.StalkProjectiveCoordinate
import Mathlib.RingTheory.Polynomial.Ideal

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM.ProjectiveLine

/-- The literal origin belongs to the actual zero chart. -/
lemma origin_mem_zeroChart (K : Type u) [Field K] :
    origin K ∈ Proj.basicOpen (P1Grading K) (Xc 0) := by
  let j := Proj.awayι (P1Grading K) (Xc 0) (Xc_mem 0) one_pos
  change j (Spec.map (CommRingCat.ofHom (genericParameterChartHom K K 0))
    (IsLocalRing.closedPoint K)) ∈ _
  rw [show Proj.basicOpen (P1Grading K) (Xc 0) = j.opensRange from
    (Proj.opensRange_awayι _ _ _ _).symm]
  exact Set.mem_range_self _

/-- The original zero-chart coordinate, not an independently chosen DVR
parameter, generates the maximal ideal of the actual P¹ stalk at [1:0]. -/
theorem origin_stalk_maximalIdeal (K : Type u) [Field K] :
    IsLocalRing.maximalIdeal ((P1Proj K).presheaf.stalk (origin K)) =
      Ideal.span {((P1Proj K).presheaf.germ
        (Proj.basicOpen (P1Grading K) (Xc 0)) (origin K) (origin_mem_zeroChart K)
        (Proj.awayToSection (P1Grading K) (Xc 0) (chartVar 0 1)))} := by
  let U := Proj.basicOpen (P1Grading K) (Xc 0)
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (Xc_mem 0) one_pos
  let x := origin K
  let hx : x ∈ U := origin_mem_zeroChart K
  let a := (Proj.basicOpenIsoAway (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).commRingCatIsoToRingEquiv
  let e : Γ(P1Proj K,U) ≃+* Polynomial K := a.symm.trans (chartEquiv (R := K) 0 1 (by decide))
  let ψ : Γ(P1Proj K,U) →+* K := (Polynomial.evalRingHom 0).comp e.toRingHom
  have hcomp : (CommRingCat.ofHom a.toRingHom) ≫ CommRingCat.ofHom ψ =
      CommRingCat.ofHom (genericParameterChartHom K K 0) := by
    apply CommRingCat.hom_ext
    ext z
    change Polynomial.eval 0 (chartEquiv (R := K) 0 1 (by decide) (a.symm (a z))) = _
    rw [a.symm_apply_apply]
    rfl
  have hm : Spec.map (CommRingCat.ofHom ψ) ≫ hU.fromSpec = genericParameterMap K K 0 := by
    rw [← RationalExtension.zeroChart_fromSpec K,← Category.assoc,← Spec.map_comp]
    change Spec.map ((CommRingCat.ofHom a.toRingHom) ≫ CommRingCat.ofHom ψ) ≫ _ = _
    rw [hcomp]
    rfl
  have hp : hU.primeIdealOf ⟨x,hx⟩ =
      Spec.map (CommRingCat.ofHom ψ) (IsLocalRing.closedPoint K) := by
    apply hU.fromSpec.isOpenEmbedding.injective
    rw [hU.fromSpec_primeIdealOf]
    exact (congrArg (fun f : Spec (.of K) ⟶ P1Proj K => f (IsLocalRing.closedPoint K)) hm).symm
  have hprime : (hU.primeIdealOf ⟨x,hx⟩).asIdeal = RingHom.ker ψ := by
    rw [hp]
    change (IsLocalRing.maximalIdeal K).comap ψ = RingHom.ker ψ
    rw [IsLocalRing.maximalIdeal_eq_bot,RingHom.ker_eq_comap_bot]
  have hker : RingHom.ker ψ = Ideal.span {e.symm Polynomial.X} := by
    rw [show ψ = (Polynomial.evalRingHom 0).comp e.toRingHom from rfl,
      ← RingHom.comap_ker,Polynomial.ker_evalRingHom]
    simp only [map_zero,sub_zero]
    calc
      Ideal.comap e.toRingHom (Ideal.span {Polynomial.X}) =
          Ideal.map e.symm.toRingHom (Ideal.span {Polynomial.X}) := (Ideal.map_symm e).symm
      _ = _ := by
        rw [Ideal.map_span,Set.image_singleton]
        rfl
  have heX : e.symm Polynomial.X =
      Proj.awayToSection (P1Grading K) (Xc 0) (chartVar 0 1) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change Polynomial.X = chartEquiv (R := K) 0 1 (by decide) (a.symm (a (chartVar 0 1)))
    rw [a.symm_apply_apply,chartEquiv_chartVar]
  letI := (P1Proj K).presheaf.algebra_section_stalk ⟨x,hx⟩
  letI := hU.isLocalization_stalk ⟨x,hx⟩
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (hU.primeIdealOf ⟨x,hx⟩).asIdeal
    ((P1Proj K).presheaf.stalk x),hprime,hker,Ideal.map_span,Set.image_singleton,heX]
  rfl

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.origin_stalk_maximalIdeal
