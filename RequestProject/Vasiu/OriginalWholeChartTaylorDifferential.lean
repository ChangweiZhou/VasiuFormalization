import RequestProject.Vasiu.OriginalChartScalarTower
import RequestProject.Vasiu.OriginalSelectedHighJetNumeratorSupport
import RequestProject.Vasiu.OriginalIdentityStalkAugmentation
import RequestProject.Vasiu.OriginalAffineStalkDifferential
import RequestProject.Vasiu.SelectedTraceTaylorDifferential
import RequestProject.Vasiu.PrincipalCoefficientTraceCongruence

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The REAL whole-chart numerator trace, not merely its selected part, equals
the finite Taylor differential of its actual original identity germ. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open PolynomialJet
namespace ProjectiveLine

def actualWholeChartBasis (K : Type u) [Field K]
    {X : Scheme.{u}} [IsIntegral X] (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (i j : Fin 2) (hij : i ≠ j) :
    letI := (chartPolynomialScalar K g i j hij).toAlgebra
    Module.Basis (Fin (Module.finrank (Polynomial K)
      Γ(X,g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i))))
      (Polynomial K) Γ(X,g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)) := by
  letI := (chartPolynomialScalar K g i j hij).toAlgebra
  have h := whole_chart_finite_free K g i j hij
  letI := h.1
  letI := h.2
  exact Module.finBasis _ _

end ProjectiveLine
namespace AbelianSchemeCore
open ProjectiveLine MatrixDifferentialTrace
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne

theorem exists_wholeChart_numerator_taylorDifferential
    (s : Spec (.of K)) (t : A.carrier.presheaf.stalk (A.one s)) (ht : t ≠ 0)
    (htmax : IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s)) = Ideal.span {t})
    (g : A.carrier ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hbase : g ≫ p1Struct K = A.hom) :
    letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
      (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
    A.carrier.fromSpecStalk (A.one s) ≫ g =
      genericParameterMap K (A.carrier.presheaf.stalk (A.one s)) t →
    let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc 0)
    let hW : IsAffineOpen W :=
      (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).preimage g
    let B := Γ(A.carrier,W)
    let b : B := chartPolynomialScalar K g 0 1 (of_decide_eq_true rfl) Polynomial.X
    letI := A.hom.sectionsAlgebra W
    letI : Algebra (Polynomial K) B := (chartPolynomialScalar K g 0 1 (of_decide_eq_true rfl)).toAlgebra
    letI := chartPolynomialScalar_original_tower K A.hom g hbase 0 1 (of_decide_eq_true rfl)
    let htreg : t ∈ nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)) :=
      mem_nonZeroDivisors_iff_ne_zero.mpr ht
    ∃ (σ : A.carrier.presheaf.stalk (A.one s) →ₐ[K] K)
      (hI : RingHom.ker σ.toRingHom = Ideal.span {t}),
      ∀ n : ℕ, 0 < n → ∃ (hx : A.one s ∈ W) (hb : b ∈ A.one.ker.ideal ⟨W,hW⟩),
        letI := A.carrier.presheaf.algebra_section_stalk ⟨A.one s,hx⟩
        letI := originalSection_stalk_tower A.hom W hW (A.one s) hx
        letI : Algebra (A.carrier.presheaf.stalk (A.one s)) (PowerSeries K) :=
          (principalAugmentationTaylor σ htreg hI).toRingHom.toAlgebra
        ∀ (a : Γ(A.identityDivisorModule n,W)) (w : Ω[B⁄K]),
          Ideal.Quotient.mk (xPowerIdeal K n)
            (KaehlerDifferential.polynomialEquiv K
              (differentialTrace K (actualWholeChartBasis K g 0 1 (of_decide_eq_true rfl))
                ((A.identityDivisorNumerator n ⟨W,hW⟩ b hb a) • w))) =
            powerSeriesJet K n (principalAugmentationTaylorDifferential σ htreg hI
              (KaehlerDifferential.map K K B (A.carrier.presheaf.stalk (A.one s))
                ((A.identityDivisorNumerator n ⟨W,hW⟩ b hb a) • w))) := by
  letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
    (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
  intro halign
  dsimp only
  let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc 0)
  let hW : IsAffineOpen W :=
    (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).preimage g
  let B := Γ(A.carrier,W)
  let b : B := chartPolynomialScalar K g 0 1 (of_decide_eq_true rfl) Polynomial.X
  letI := A.hom.sectionsAlgebra W
  letI : Algebra (Polynomial K) B := (chartPolynomialScalar K g 0 1 (of_decide_eq_true rfl)).toAlgebra
  letI := chartPolynomialScalar_original_tower K A.hom g hbase 0 1 (of_decide_eq_true rfl)
  have htreg : t ∈ nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr ht
  obtain ⟨σ,hσ⟩ := A.exists_identityStalkAugmentation K s
  have hI : RingHom.ker σ.toRingHom = Ideal.span {t} := hσ.trans htmax
  refine ⟨σ,hI,?_⟩
  intro n hn
  obtain ⟨hx,hb,e,he,heq,hep,E,hE,⟨G⟩,hsupport⟩ :=
    A.identity_wholeChart_selected_highJet_numerator_support s t ht htmax g hbase n hn halign
  letI := A.carrier.presheaf.algebra_section_stalk ⟨A.one s,hx⟩
  letI := originalSection_stalk_tower A.hom W hW (A.one s) hx
  letI : Algebra (A.carrier.presheaf.stalk (A.one s)) (PowerSeries K) :=
    (principalAugmentationTaylor σ htreg hI).toRingHom.toAlgebra
  obtain ⟨lift,hlift⟩ := Ideal.Quotient.mk_surjective e
  obtain ⟨hx',hpoly⟩ := zeroChartPolynomial_stalk_square K A.hom g hbase (A.one s) t halign
  refine ⟨hx,hb,?_⟩
  intro a w
  let c := A.identityDivisorNumerator n ⟨W,hW⟩ b hb a
  have hs : Ideal.Quotient.mk (Ideal.span {b^n}) c =
      Ideal.Quotient.mk (Ideal.span {b^n}) (lift*c) := by
    have hh := hsupport a
    rw [← hlift] at hh
    change Ideal.Quotient.mk (Ideal.span {b^n}) c =
      parameterPowerReduction b n
        (Ideal.quotEquivOfEq (chartPolynomialJetIdeal_eq_span K g n)
          (Ideal.Quotient.mk
            ((Ideal.span {(Polynomial.X : Polynomial K)^(n+1)}).map
              (chartPolynomialScalar K g 0 1 (of_decide_eq_true rfl))) lift)) *
        Ideal.Quotient.mk (Ideal.span {b^n}) c at hh
    rw [Ideal.quotEquivOfEq_mk, parameterPowerReduction_mk, ← map_mul] at hh
    exact hh
  have hlow : (xPowerIdeal K n).map (algebraMap (Polynomial K) B) = Ideal.span {b^n} := by
    change (Ideal.span {(Polynomial.X : Polynomial K)^n}).map
      (chartPolynomialScalar K g 0 1 (of_decide_eq_true rfl)) = _
    rw [Ideal.map_span, Set.image_singleton, map_pow]
  have hcongr : Ideal.Quotient.mk ((xPowerIdeal K n).map (algebraMap (Polynomial K) B)) c =
      Ideal.Quotient.mk ((xPowerIdeal K n).map (algebraMap (Polynomial K) B)) (lift*c) :=
    Eq.mpr (congrArg (fun J : Ideal B => Ideal.Quotient.mk J c = Ideal.Quotient.mk J (lift*c)) hlow) hs
  exact (polynomialCoefficient_differentialTrace_replace_selectedLift K n
    (actualWholeChartBasis K g 0 1 (of_decide_eq_true rfl)) lift c w hcongr).trans
      (polynomialCoefficient_selectedTrace_eq_taylorDifferential K B
        (A.carrier.presheaf.stalk (A.one s)) (actualWholeChartBasis K g 0 1 (of_decide_eq_true rfl))
        σ t htreg hI n e he E G hE (fun p => RingHom.congr_fun hpoly p) lift hlift (c • w))

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.ProjectiveLine.actualWholeChartBasis
#print axioms VasiuICM.AbelianSchemeCore.exists_wholeChart_numerator_taylorDifferential
