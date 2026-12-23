import RequestProject.Vasiu.TargetOverlapDifferentialResidue
import RequestProject.Vasiu.ProjectiveChartDifferentialGenerator

/-! Literal overlap differential generators: x=X1/X0, y=X0/X1,
xy=1 and dy=−y² dx. The negative sign comes from the native derivation
Leibniz identity, not a chosen transition convention. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM.ProjectiveLine

lemma originalDifferentialPresheafMap_D {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) (U V : X.Opens) (h : V ≤ U)
    (c : Γ(X,U)) :
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra V
    AnthropicKaehlerAffineSections.pmap f h (KaehlerDifferential.D K Γ(X,U) c) =
      KaehlerDifferential.D K Γ(X,V) (X.presheaf.map (homOfLE h).op c) := by
  exact _root_.PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
    f.constToPresheaf (homOfLE h).op c

abbrev overlapX (K : Type u) [Field K] : Γ(P1Proj K,targetOverlap K) :=
  resO inf_le_left (chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2 Polynomial.X)
abbrev overlapY (K : Type u) [Field K] : Γ(P1Proj K,targetOverlap K) :=
  resO inf_le_right (chartPolynomialRingEquiv K 1 0 one_ne_zero_fin2 Polynomial.X)

lemma overlapY_mul_overlapX (K : Type u) [Field K] :
    overlapY K * overlapX K = 1 := by
  letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
  apply (overlapLaurentAlgEquiv K).injective
  rw [map_mul, map_one]
  change overlapLaurentAlgEquiv K (resO inf_le_right
      (chartPolynomialRingEquiv K 1 0 one_ne_zero_fin2 Polynomial.X)) *
    overlapLaurentAlgEquiv K (resO inf_le_left
      (chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2 Polynomial.X)) = 1
  rw [overlapLaurentAlgEquiv_one_restriction, overlapLaurentAlgEquiv_zero_restriction,
    Polynomial.toLaurent_X, LaurentPolynomial.invert_T, ← LaurentPolynomial.T_add]
  norm_num

lemma chartDifferentialGenerator_symm (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) :
    let U := Proj.basicOpen (P1Grading K) (Xc i)
    let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos
    letI := (p1Struct K).sectionsAlgebra U
    (affineKaehlerSectionsEquiv (p1Struct K) U hU).symm
      (chartDifferentialGenerator K i j hij) =
    KaehlerDifferential.D K Γ(P1Proj K,U)
      (chartPolynomialRingEquiv K i j hij Polynomial.X) := by
  exact LinearEquiv.symm_apply_apply _ _

lemma targetOverlap_generator_zero (K : Type u) [Field K] :
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    targetOverlapDifferentialCoefficient K
      ((p1Struct K).kaehler.presheaf.map (homOfLE (show targetOverlap K ≤ U₀ K from inf_le_left)).op
        (chartDifferentialGenerator K 0 1 zero_ne_one_fin2)) = 1 := by
  let O := targetOverlap K
  let hO : IsAffineOpen O := chart_overlap_isAffineOpen K 0 1 zero_ne_one_fin2
  let hU : IsAffineOpen (U₀ K) := Proj.isAffineOpen_basicOpen _ _ (Xc_mem 0) one_pos
  letI := (p1Struct K).sectionsAlgebra (U₀ K)
  letI := (p1Struct K).sectionsAlgebra O
  letI := (chartSubopenPolynomialMap K 0 1 zero_ne_one_fin2 O inf_le_left).toAlgebra
  letI := chartSubopenPolynomial_scalarTower K 0 1 zero_ne_one_fin2 O inf_le_left
  letI : Algebra.Etale (Polynomial K) Γ(P1Proj K,O) :=
    (chartSubopenPolynomialMap_etale K 0 1 zero_ne_one_fin2 O inf_le_left hO).toAlgebra
  change overlapLaurentAlgEquiv K (etalePolynomialDifferentialEquiv K Γ(P1Proj K,O)
    ((affineKaehlerSectionsEquiv (p1Struct K) O hO).symm _)) = 1
  rw [affineKaehlerSectionsEquiv_symm_res (p1Struct K) (U₀ K) O hU hO inf_le_left,
    chartDifferentialGenerator_symm, originalDifferentialPresheafMap_D]
  change overlapLaurentAlgEquiv K (etalePolynomialDifferentialEquiv K Γ(P1Proj K,O)
    (KaehlerDifferential.D K Γ(P1Proj K,O) (algebraMap (Polynomial K) Γ(P1Proj K,O) Polynomial.X))) = 1
  rw [etalePolynomialDifferentialEquiv_D_X, map_one]

lemma targetOverlap_generator_one (K : Type u) [Field K] :
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    targetOverlapDifferentialCoefficient K
      ((p1Struct K).kaehler.presheaf.map (homOfLE (show targetOverlap K ≤ U₁ K from inf_le_right)).op
        (chartDifferentialGenerator K 1 0 one_ne_zero_fin2)) =
      -LaurentPolynomial.T (-2) := by
  let O := targetOverlap K
  let hO : IsAffineOpen O := chart_overlap_isAffineOpen K 0 1 zero_ne_one_fin2
  let hU : IsAffineOpen (U₁ K) := Proj.isAffineOpen_basicOpen _ _ (Xc_mem 1) one_pos
  letI := (p1Struct K).sectionsAlgebra (U₁ K)
  letI := (p1Struct K).sectionsAlgebra O
  letI := (chartSubopenPolynomialMap K 0 1 zero_ne_one_fin2 O inf_le_left).toAlgebra
  letI := chartSubopenPolynomial_scalarTower K 0 1 zero_ne_one_fin2 O inf_le_left
  letI : Algebra.Etale (Polynomial K) Γ(P1Proj K,O) :=
    (chartSubopenPolynomialMap_etale K 0 1 zero_ne_one_fin2 O inf_le_left hO).toAlgebra
  change overlapLaurentAlgEquiv K (etalePolynomialDifferentialEquiv K Γ(P1Proj K,O)
    ((affineKaehlerSectionsEquiv (p1Struct K) O hO).symm _)) = _
  rw [affineKaehlerSectionsEquiv_symm_res (p1Struct K) (U₁ K) O hU hO inf_le_right,
    chartDifferentialGenerator_symm, originalDifferentialPresheafMap_D]
  change overlapLaurentAlgEquiv K (etalePolynomialDifferentialEquiv K Γ(P1Proj K,O)
    (KaehlerDifferential.D K Γ(P1Proj K,O) (overlapY K))) = _
  rw [(KaehlerDifferential.D K Γ(P1Proj K,O)).leibniz_of_mul_eq_one (overlapY_mul_overlapX K)]
  have hx : etalePolynomialDifferentialEquiv K Γ(P1Proj K,O)
      (KaehlerDifferential.D K Γ(P1Proj K,O) (overlapX K)) = 1 :=
    etalePolynomialDifferentialEquiv_D_X K Γ(P1Proj K,O)
  rw [map_smul, hx, smul_eq_mul, mul_one, map_neg, map_pow]
  change -(overlapLaurentAlgEquiv K (resO inf_le_right
    (chartPolynomialRingEquiv K 1 0 one_ne_zero_fin2 Polynomial.X))) ^ 2 = _
  rw [overlapLaurentAlgEquiv_one_restriction, Polynomial.toLaurent_X,
    LaurentPolynomial.invert_T, LaurentPolynomial.T_pow]
  norm_num

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.targetOverlap_generator_zero
#print axioms VasiuICM.ProjectiveLine.targetOverlap_generator_one
