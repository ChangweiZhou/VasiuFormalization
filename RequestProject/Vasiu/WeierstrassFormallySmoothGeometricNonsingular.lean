import RequestProject.Vasiu.WeierstrassCubicJetObstruction
import RequestProject.Vasiu.WeierstrassCoordinateAlgHomEquation

/-! A singular affine Weierstrass point contradicts formal smoothness through
an actual square-zero lifting problem. Valid in every characteristic. -/
noncomputable section
universe u v
open Polynomial
namespace VasiuICM

/-- Formal smoothness forbids simultaneous vanishing of the equation and
both partials at an actual affine point, using the cubic polynomial jet. -/
theorem weierstrass_formallySmooth_no_geometric_singular_point
    {R : Type u} [CommRing R] {K : Type v} [Field K] [Algebra R K]
    (W : WeierstrassCurve.Affine R)
    [Algebra.FormallySmooth R W.CoordinateRing]
    (r s : K) (hF : (W.map (algebraMap R K)).toAffine.polynomial.evalEval r s = 0)
    (hX : (W.map (algebraMap R K)).toAffine.polynomialX.evalEval r s = 0)
    (hY : (W.map (algebraMap R K)).toAffine.polynomialY.evalEval r s = 0) : False := by
  let B := AdjoinRoot (X^3 : K[X])
  let ε : B := AdjoinRoot.root (X^3 : K[X])
  have hε3 : ε^3 = 0 := (cubic_jet_root_facts (K := K)).1
  have hε2 : ε^2 ≠ 0 := (cubic_jet_root_facts (K := K)).2
  let I : Ideal B := Ideal.span {ε^2}
  have hI : I^2 = ⊥ := cubic_jet_square_ideal_sq (K := K)
  let Q := B ⧸ I
  let q : B →ₐ[R] Q := Ideal.Quotient.mkₐ R I
  let rB : B := algebraMap K B r
  let sB : B := algebraMap K B s
  let rQ : Q := algebraMap K Q r
  let sQ : Q := algebraMap K Q s
  let WB := (W.map (algebraMap R B)).toAffine
  let WQ := (W.map (algebraMap R Q)).toAffine
  have hmapB : (W.map (algebraMap R K)).map (algebraMap K B) = W.map (algebraMap R B) := by
    show W.map ((algebraMap K B).comp (algebraMap R K)) = _
    rw [← IsScalarTower.algebraMap_eq R K B]
  have hmapQ : (W.map (algebraMap R K)).map (algebraMap K Q) = W.map (algebraMap R Q) := by
    show W.map ((algebraMap K Q).comp (algebraMap R K)) = _
    rw [← IsScalarTower.algebraMap_eq R K Q]
  have hFQ : WQ.polynomial.evalEval rQ sQ = 0 := by
    dsimp only [WQ,rQ,sQ]
    rw [← hmapQ,WeierstrassCurve.Affine.map_polynomial,Polynomial.map_mapRingHom_evalEval,hF,map_zero]
  have hYQ : WQ.polynomialY.evalEval rQ sQ = 0 := by
    dsimp only [WQ,rQ,sQ]
    rw [← hmapQ,WeierstrassCurve.Affine.map_polynomialY,Polynomial.map_mapRingHom_evalEval,hY,map_zero]
  have heQ : (q ε)^2 = 0 := by
    rw [← map_pow]
    change Ideal.Quotient.mk I (ε^2) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hroot : W.polynomial.eval₂ (Polynomial.aeval (R := R) rQ).toRingHom (sQ+q ε) = 0 := by
    change W.polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap R Q) rQ) (sQ+q ε) = 0
    rw [Polynomial.eval₂_eval₂RingHom_apply,← WeierstrassCurve.Affine.map_polynomial]
    change WQ.polynomial.evalEval rQ (sQ+q ε) = 0
    rw [weierstrass_vertical_firstJet_eval,hFQ,hYQ,heQ]
    ring
  let g : W.CoordinateRing →ₐ[R] Q :=
    AdjoinRoot.liftAlgHom W.polynomial (Polynomial.aeval (R := R) rQ) (sQ+q ε) hroot
  obtain ⟨f,hf⟩ := Algebra.FormallySmooth.comp_surjective R W.CoordinateRing I hI g
  let x₀ : W.CoordinateRing := AdjoinRoot.of W.polynomial X
  let y₀ : W.CoordinateRing := AdjoinRoot.root W.polynomial
  have hxm : Ideal.Quotient.mk I (f x₀) = Ideal.Quotient.mk I rB := by
    have hh := AlgHom.congr_fun hf x₀
    change q (f x₀) = g x₀ at hh
    have hg : g x₀ = rQ := by
      dsimp only [g,x₀]
      rw [AdjoinRoot.liftAlgHom_of,Polynomial.aeval_X]
    rw [hg] at hh
    exact hh.trans ((Ideal.Quotient.mkₐ K I).commutes r).symm
  have hym : Ideal.Quotient.mk I (f y₀) = Ideal.Quotient.mk I (sB+ε) := by
    have hh := AlgHom.congr_fun hf y₀
    change q (f y₀) = g y₀ at hh
    have hg : g y₀ = sQ+q ε := by
      dsimp only [g,y₀]
      rw [AdjoinRoot.liftAlgHom_root]
    rw [hg] at hh
    exact hh.trans (by
      change sQ+q ε = q (sB+ε)
      rw [map_add]
      exact congrArg (fun z => z+q ε) ((Ideal.Quotient.mkₐ K I).commutes s).symm)
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) (f x₀) rB).mp hxm)
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) (f y₀) (sB+ε)).mp hym)
  have hxa : f x₀ = rB+a*ε^2 := by linear_combination -ha
  have hyb : f y₀ = sB+ε+b*ε^2 := by linear_combination -hb
  have hFB : WB.polynomial.evalEval rB sB = 0 := by
    dsimp only [WB,rB,sB]
    rw [← hmapB,WeierstrassCurve.Affine.map_polynomial,Polynomial.map_mapRingHom_evalEval,hF,map_zero]
  have hXB : WB.polynomialX.evalEval rB sB = 0 := by
    dsimp only [WB,rB,sB]
    rw [← hmapB,WeierstrassCurve.Affine.map_polynomialX,Polynomial.map_mapRingHom_evalEval,hX,map_zero]
  have hYB : WB.polynomialY.evalEval rB sB = 0 := by
    dsimp only [WB,rB,sB]
    rw [← hmapB,WeierstrassCurve.Affine.map_polynomialY,Polynomial.map_mapRingHom_evalEval,hY,map_zero]
  have hz : WB.polynomial.evalEval (f x₀) (f y₀) = 0 :=
    weierstrass_coordinateAlgHom_equation W f
  rw [hxa,hyb,weierstrass_singular_vertical_jet_residual WB rB sB ε a b hε3 hFB hXB hYB] at hz
  exact hε2 hz

/-- The equation's points are nonsingular whenever its native affine coordinate
ring is formally smooth. This is the reverse smoothness implication, not Δ≠0. -/
theorem weierstrass_geometric_nonsingular_of_formallySmooth
    {R : Type u} [CommRing R] {K : Type v} [Field K] [Algebra R K]
    (W : WeierstrassCurve.Affine R)
    [Algebra.FormallySmooth R W.CoordinateRing]
    (r s : K) (h : (W.map (algebraMap R K)).toAffine.Equation r s) :
    (W.map (algebraMap R K)).toAffine.Nonsingular r s := by
  refine ⟨h,?_⟩
  by_contra hn
  push_neg at hn
  exact weierstrass_formallySmooth_no_geometric_singular_point W r s h hn.1 hn.2

end VasiuICM
#print axioms VasiuICM.weierstrass_formallySmooth_no_geometric_singular_point
#print axioms VasiuICM.weierstrass_geometric_nonsingular_of_formallySmooth
