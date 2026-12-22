import RequestProject.Vasiu.OriginalWholeChartTaylorDifferential
import RequestProject.Vasiu.ActualChartDifferentialTrace

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal supplied global differential attachment to the actual whole-chart
trace/Taylor equality. No frame or unit assumption, no reselection of ω. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open PolynomialJet
namespace AbelianSchemeCore
open ProjectiveLine MatrixDifferentialTrace
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne

theorem exists_wholeChart_originalDifferential_taylor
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
        ∀ (a : Γ(A.identityDivisorModule n,W)) (ω : Γ(A.hom.kaehler,⊤)),
          Ideal.Quotient.mk (xPowerIdeal K n)
            (KaehlerDifferential.polynomialEquiv K
              (actualChartDifferentialTrace K A.hom g hbase 0 1 (of_decide_eq_true rfl)
                (actualWholeChartBasis K g 0 1 (of_decide_eq_true rfl))
                ((A.identityDivisorNumerator n ⟨W,hW⟩ b hb a) •
                  A.hom.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω))) =
            powerSeriesJet K n (principalAugmentationTaylorDifferential σ htreg hI
              ((A.carrier.presheaf.germ W (A.one s) hx
                (A.identityDivisorNumerator n ⟨W,hW⟩ b hb a)) •
                originalGlobalStalkDifferential A.hom ω W hW (A.one s) hx)) := by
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
  obtain ⟨σ,hI,hdata⟩ := A.exists_wholeChart_numerator_taylorDifferential s t ht htmax g hbase halign
  refine ⟨σ,hI,?_⟩
  intro n hn
  obtain ⟨hx,hb,hnum⟩ := hdata n hn
  letI := A.carrier.presheaf.algebra_section_stalk ⟨A.one s,hx⟩
  letI := originalSection_stalk_tower A.hom W hW (A.one s) hx
  letI : Algebra (A.carrier.presheaf.stalk (A.one s)) (PowerSeries K) :=
    (principalAugmentationTaylor σ htreg hI).toRingHom.toAlgebra
  refine ⟨hx,hb,?_⟩
  intro a ω
  let c := A.identityDivisorNumerator n ⟨W,hW⟩ b hb a
  let ωW := A.hom.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω
  let w := (affineKaehlerSectionsEquiv A.hom W hW).symm ωW
  change Ideal.Quotient.mk (xPowerIdeal K n)
    (KaehlerDifferential.polynomialEquiv K
      (differentialTrace K (actualWholeChartBasis K g 0 1 (of_decide_eq_true rfl))
        ((affineKaehlerSectionsEquiv A.hom W hW).symm (c • ωW)))) = _
  rw [map_smul]
  refine (hnum a w).trans ?_
  congr 2
  rw [map_smul]
  change c • (KaehlerDifferential.map K K B (A.carrier.presheaf.stalk (A.one s)) w) =
    (algebraMap B (A.carrier.presheaf.stalk (A.one s)) c) •
      originalGlobalStalkDifferential A.hom ω W hW (A.one s) hx
  rw [IsScalarTower.algebraMap_smul]
  rfl

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.exists_wholeChart_originalDifferential_taylor
