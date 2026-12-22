import RequestProject.Vasiu.OriginalIdentitySelectedJetBaseAlgebra
import RequestProject.Vasiu.SelectedJetFactorExtraProperty
import RequestProject.Vasiu.IdentityNumeratorHighJetSupport

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! One produced high-precision factor, its canonical base algebra, and actual
support of EVERY original numerator after reduction by one jet. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open ProjectiveLine

theorem chartPolynomialJetIdeal_eq_span
    (K : Type u) [Field K] {X : Scheme.{u}} (g : X ⟶ P1Proj K) (n : ℕ) :
    (Ideal.span {(Polynomial.X : Polynomial K) ^ (n+1)}).map
        (chartPolynomialScalar K g 0 1 (by decide)) =
      Ideal.span {(chartPolynomialScalar K g 0 1 (by decide) Polynomial.X) ^ (n+1)} := by
  rw [Ideal.map_span, Set.image_singleton, map_pow]

namespace AbelianSchemeCore

theorem identity_wholeChart_selected_highJet_numerator_support
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
    (s : Spec (.of K)) (t : A.carrier.presheaf.stalk (A.one s)) (ht : t ≠ 0)
    (htmax : IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s)) = Ideal.span {t})
    (g : A.carrier ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hbase : g ≫ p1Struct K = A.hom) (n : ℕ) (hn : 0 < n) :
    letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
      (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
    A.carrier.fromSpecStalk (A.one s) ≫ g =
      genericParameterMap K (A.carrier.presheaf.stalk (A.one s)) t →
    let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc 0)
    let hW : IsAffineOpen W :=
      (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).preimage g
    let B := Γ(A.carrier,W)
    let b : B := chartPolynomialScalar K g 0 1 (by decide) Polynomial.X
    letI : Algebra (Polynomial K) B := (chartPolynomialScalar K g 0 1 (by decide)).toAlgebra
    ∃ (hx : A.one s ∈ W) (hb : b ∈ A.one.ker.ideal ⟨W,hW⟩),
      SelectedJetFactorOverBaseWithProperty (Polynomial K) B (A.carrier.presheaf.stalk (A.one s))
        (A.carrier.presheaf.germ W (A.one s) hx).hom
        ((IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s))).comap
          (A.carrier.presheaf.germ W (A.one s) hx).hom)
        (Ideal.span {(Polynomial.X : Polynomial K) ^ (n+1)}) t n
        (fun e => ∀ a : Γ(A.identityDivisorModule n,W),
          Ideal.Quotient.mk (Ideal.span {b^n}) (A.identityDivisorNumerator n ⟨W,hW⟩ b hb a) =
            parameterPowerReduction b n (Ideal.quotEquivOfEq (chartPolynomialJetIdeal_eq_span K g n) e) *
              Ideal.Quotient.mk (Ideal.span {b^n}) (A.identityDivisorNumerator n ⟨W,hW⟩ b hb a)) := by
  letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
    (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
  intro halign
  dsimp only
  let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc 0)
  let hW : IsAffineOpen W :=
    (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).preimage g
  let B := Γ(A.carrier,W)
  let b : B := chartPolynomialScalar K g 0 1 (by decide) Polynomial.X
  letI : Algebra (Polynomial K) B := (chartPolynomialScalar K g 0 1 (by decide)).toAlgebra
  obtain ⟨hx,hb,hdata⟩ := A.identity_wholeChart_selected_jetBaseAlgebra s t ht htmax g hbase n halign
  refine ⟨hx,hb,selectedJetFactor_with_property _ _ _ _ _ _ _ _ _ hdata ?_⟩
  intro e he heq a
  let H := Ideal.quotEquivOfEq (chartPolynomialJetIdeal_eq_span K g n)
  have heH : IsIdempotentElem (H e) := by
    change H e * H e = H e
    rw [← map_mul, he]
  have hq : (hW.primeIdealOf ⟨A.one s,hx⟩).asIdeal =
      (IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s))).comap
        (A.carrier.presheaf.germ W (A.one s) hx).hom := by
    rw [hW.primeIdealOf_eq_map_closedPoint]
    rfl
  have heq' : Ideal.Quotient.mk
      ((hW.primeIdealOf ⟨A.one s,hx⟩).asIdeal.map
        (Ideal.Quotient.mk ((Ideal.span {(Polynomial.X : Polynomial K) ^ (n+1)}).map
          (chartPolynomialScalar K g 0 1 (by decide))))) e = 1 := by
    exact Eq.mpr (congrArg (fun q : Ideal B => Ideal.Quotient.mk (q.map (Ideal.Quotient.mk _)) e = 1) hq) heq
  have hH := quotientEquivOfEq_selected_residue _ _
    (hW.primeIdealOf ⟨A.one s,hx⟩).asIdeal (chartPolynomialJetIdeal_eq_span K g n) e heq'
  exact A.identityDivisorNumerator_highJet_selected_support s ⟨W,hW⟩ hx n hn b hb a
    (H e) heH hH

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.identity_wholeChart_selected_highJet_numerator_support
