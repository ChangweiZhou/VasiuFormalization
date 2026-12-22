import RequestProject.Vasiu.OriginalIdentityWholeChartJet
import RequestProject.Vasiu.SelectedJetFactorBaseAlgebra
import RequestProject.Vasiu.ChartPolynomialStalkScalar
import RequestProject.Vasiu.OriginalIdentityStalkJetAlgebraEquiv

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The SAME selected identity factor is rank one over the CANONICAL base jet.
All polynomial coefficients, the original structural K action, and the actual
germ maps are retained; no finite localization over K[X] is asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine

theorem identity_wholeChart_selected_jetBaseAlgebra
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
    (s : Spec (.of K)) (t : A.carrier.presheaf.stalk (A.one s)) (ht : t ≠ 0)
    (htmax : IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s)) = Ideal.span {t})
    (g : A.carrier ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hbase : g ≫ p1Struct K = A.hom) (N : ℕ) :
    letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
      (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
    A.carrier.fromSpecStalk (A.one s) ≫ g =
      genericParameterMap K (A.carrier.presheaf.stalk (A.one s)) t →
    let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc 0)
    let hW : IsAffineOpen W :=
      (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).preimage g
    let B := Γ(A.carrier,W)
    letI : Algebra (Polynomial K) B := (chartPolynomialScalar K g 0 1 (by decide)).toAlgebra
    ∃ hx : A.one s ∈ W,
      chartPolynomialScalar K g 0 1 (by decide) Polynomial.X ∈ A.one.ker.ideal ⟨W,hW⟩ ∧
      SelectedJetFactorOverBase (Polynomial K) B (A.carrier.presheaf.stalk (A.one s))
        (A.carrier.presheaf.germ W (A.one s) hx).hom
        ((IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s))).comap
          (A.carrier.presheaf.germ W (A.one s) hx).hom)
        (Ideal.span {(Polynomial.X : Polynomial K) ^ (N+1)}) t N := by
  letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
    (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
  intro halign
  dsimp only
  let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc 0)
  let B := Γ(A.carrier,W)
  let φ := chartPolynomialScalar K g 0 1 (by decide)
  letI : Algebra (Polynomial K) B := φ.toAlgebra
  obtain ⟨hx,hb,hselected⟩ := A.identity_wholeChart_selected_stalkJet s t htmax g N halign
  let γ := (A.carrier.presheaf.germ W (A.one s) hx).hom
  obtain ⟨hx',hsquare⟩ := zeroChartPolynomial_stalk_square K A.hom g hbase (A.one s) t halign
  obtain ⟨F0,hF0⟩ := A.identityStalk_exists_jetAlgebraEquiv K s t ht htmax (N+1)
  let hpow := Ideal.span_singleton_pow t (N+1)
  let F := F0.toRingEquiv.trans (Ideal.quotEquivOfEq hpow)
  have hF (p : Polynomial K) :
      F (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ (N+1)}) p) =
        Ideal.Quotient.mk (Ideal.span {t ^ (N+1)}) (γ (algebraMap (Polynomial K) B p)) := by
    change Ideal.quotEquivOfEq hpow (F0 (Ideal.Quotient.mk _ p)) = _
    rw [hF0, Ideal.quotEquivOfEq_mk]
    have hp := RingHom.congr_fun hsquare p
    exact congrArg (Ideal.Quotient.mk (Ideal.span {t ^ (N+1)})) hp.symm
  refine ⟨hx,hb,?_⟩
  exact selectedJetFactor_overBase (Polynomial K) B (A.carrier.presheaf.stalk (A.one s))
    γ _ _ t N hselected F hF

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identity_wholeChart_selected_jetBaseAlgebra
