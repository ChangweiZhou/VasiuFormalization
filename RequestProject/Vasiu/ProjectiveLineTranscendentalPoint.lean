import RequestProject.Vasiu.ProjectiveLineGenericParameter
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Div

/-! Final pointwise gate: the actual `[1:t]` image is not closed
when the SAME t is transcendental. No extra generic-map premise is used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

theorem not_isClosed_genericParameterMap_point
    (K F : Type u) [Field K] [Field F] [Algebra K F]
    (t : F) (ht : Transcendental K t) (x : Spec (.of F)) :
    ¬ IsClosed ({genericParameterMap K F t x} : Set (P1Proj K)) := by
  classical
  let e := chartEquiv (R := K) 0 1 (by decide)
  let j : Spec (.of (Polynomial K)) ⟶ P1Proj K :=
    Spec.map e.toCommRingCatIso.hom ≫
      Proj.awayι (P1Grading K) (Xc 0) (Xc_mem 0) one_pos
  letI : IsIso (CommRingCat.ofHom e.toRingHom) := e.toCommRingCatIso.isIso_hom
  letI : IsIso (Spec.map e.toCommRingCatIso.hom) :=
    (Scheme.Spec.mapIso e.toCommRingCatIso.op).isIso_hom
  letI : IsOpenImmersion (Spec.map e.toCommRingCatIso.hom) := inferInstance
  letI : IsOpenImmersion j := IsOpenImmersion.comp _ _
  let ev : CommRingCat.of (Polynomial K) ⟶ CommRingCat.of F :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap K F) t)
  let q : Spec (.of (Polynomial K)) := Spec.map ev x
  have hq : q.asIdeal = ⊥ := by
    change Ideal.comap ev.hom x.asIdeal = ⊥
    have hx : x = (⊥ : PrimeSpectrum F) := Subsingleton.elim _ _
    rw [hx]
    exact Ideal.comap_bot_of_injective _ (transcendental_iff_injective.mp ht)
  have hfactor : Spec.map ev ≫ j = genericParameterMap K F t := by
    dsimp only [j, genericParameterMap, genericParameterChartHom, e, ev]
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  intro hclosed
  have hjq : j q = genericParameterMap K F t x := by
    change (Spec.map ev ≫ j) x = _
    rw [hfactor]
  have hpre : j ⁻¹' ({j q} : Set (P1Proj K)) = {q} := by
    ext z
    change j z = j q ↔ z = q
    exact j.isOpenEmbedding.injective.eq_iff
  have hclosedq : IsClosed ({q} : Set (Spec (.of (Polynomial K)))) := by
    have hh : IsClosed (j ⁻¹' ({j q} : Set (P1Proj K))) := by
      rw [hjq]
      exact hclosed.preimage j.continuous
    rwa [hpre] at hh
  have hmax : q.asIdeal.IsMaximal := q.isClosed_singleton_iff_isMaximal.mp hclosedq
  exact Ring.ne_bot_of_isMaximal_of_not_isField hmax (Polynomial.not_isField K) hq

end VasiuICM.ProjectiveLine

#print axioms VasiuICM.ProjectiveLine.not_isClosed_genericParameterMap_point
