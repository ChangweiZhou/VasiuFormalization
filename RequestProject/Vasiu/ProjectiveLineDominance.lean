import RequestProject.Vasiu.ProjectiveLineGenericParameter
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! Actual projective-line density. The zero homogeneous prime is
constructed from K[X0,X1], so no integral-target/dense-chart premise is supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.ProjectiveLine

def zeroHomogeneousPoint (K : Type u) [Field K] : P1Proj K where
  asHomogeneousIdeal := ⊥
  isPrime := by
    change (⊥ : Ideal (MvPolynomial (Fin 2) K)).IsPrime
    infer_instance
  not_irrelevant_le := by
    intro h
    have hm := HomogeneousIdeal.mem_irrelevant_of_mem (P1Grading K) one_pos (Xc_mem (R := K) 0)
    have hz : Xc (R := K) 0 = 0 := h hm
    exact MvPolynomial.X_ne_zero 0 hz

theorem closure_zeroHomogeneousPoint (K : Type u) [Field K] :
    closure ({zeroHomogeneousPoint K} : Set (P1Proj K)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  apply (ProjectiveSpectrum.le_iff_mem_closure (P1Grading K) (zeroHomogeneousPoint K) y).mp
  change (⊥ : HomogeneousIdeal (P1Grading K)) ≤ y.asHomogeneousIdeal
  exact bot_le

theorem isDominant_zeroChart (K : Type u) [Field K] :
    IsDominant (Proj.awayι (P1Grading K) (Xc 0) (Xc_mem 0) one_pos) := by
  constructor
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_univ_subset
  rw [← closure_zeroHomogeneousPoint K]
  apply closure_mono
  rintro _ rfl
  change zeroHomogeneousPoint K ∈
    (Proj.awayι (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).opensRange
  rw [Proj.opensRange_awayι, Proj.mem_basicOpen]
  change Xc (R := K) 0 ∉ (⊥ : HomogeneousIdeal (P1Grading K))
  exact MvPolynomial.X_ne_zero 0

theorem isDominant_genericParameterMap
    (K F : Type u) [Field K] [Field F] [Algebra K F]
    (t : F) (ht : Transcendental K t) : IsDominant (genericParameterMap K F t) := by
  let e := chartEquiv (R := K) 0 1 (by decide)
  let j : Spec (.of (Polynomial K)) ⟶ P1Proj K :=
    Spec.map e.toCommRingCatIso.hom ≫
      Proj.awayι (P1Grading K) (Xc 0) (Xc_mem 0) one_pos
  letI : IsIso (Spec.map e.toCommRingCatIso.hom) :=
    (Scheme.Spec.mapIso e.toCommRingCatIso.op).isIso_hom
  letI : IsDominant (Spec.map e.toCommRingCatIso.hom) := inferInstance
  letI : IsDominant (Proj.awayι (P1Grading K) (Xc 0) (Xc_mem 0) one_pos) :=
    isDominant_zeroChart K
  letI : IsDominant j := inferInstance
  let ev : CommRingCat.of (Polynomial K) ⟶ CommRingCat.of F :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap K F) t)
  letI : IsDominant (Spec.map ev) := by
    constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical ev.hom).mpr
    change RingHom.ker (Polynomial.aeval (R := K) t).toRingHom ≤ _
    rw [transcendental_iff_ker_eq_bot.mp ht]
    exact bot_le
  have hfactor : Spec.map ev ≫ j = genericParameterMap K F t := by
    dsimp only [j, genericParameterMap, genericParameterChartHom, e, ev]
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  rw [← hfactor]
  infer_instance

end VasiuICM.ProjectiveLine

#print axioms VasiuICM.ProjectiveLine.closure_zeroHomogeneousPoint

#print axioms VasiuICM.ProjectiveLine.isDominant_zeroChart

#print axioms VasiuICM.ProjectiveLine.isDominant_genericParameterMap
