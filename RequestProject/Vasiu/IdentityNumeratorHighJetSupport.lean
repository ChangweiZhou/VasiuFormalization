import RequestProject.Vasiu.IdentityDivisorNumeratorSelectedSupport
import RequestProject.Vasiu.IdempotentJetReduction

/-! The chosen (n+1)-jet idempotent supports the numerator ONLY after reducing
to n jets. No stronger support statement modulo b^(n+1) is asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem identityDivisorNumerator_highJet_selected_support
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
    (s : Spec (.of K)) (W : A.carrier.affineOpens) (hx : A.one s ∈ W.1)
    (n : ℕ) (hn : 0 < n) (b : Γ(A.carrier,W.1)) (hb : b ∈ A.one.ker.ideal W)
    (a : Γ(A.identityDivisorModule n,W.1))
    (e : Γ(A.carrier,W.1) ⧸ Ideal.span {b^(n+1)}) (he : IsIdempotentElem e)
    (heq : Ideal.Quotient.mk
      ((W.2.primeIdealOf ⟨A.one s,hx⟩).asIdeal.map
        (Ideal.Quotient.mk (Ideal.span {b^(n+1)}))) e = 1) :
    Ideal.Quotient.mk (Ideal.span {b^n}) (A.identityDivisorNumerator n W b hb a) =
      parameterPowerReduction b n e *
        Ideal.Quotient.mk (Ideal.span {b^n}) (A.identityDivisorNumerator n W b hb a) := by
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  let V : (Spec (.of K)).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  have hpre : A.one ⁻¹ᵁ W.1 = V.1 := by
    apply top_unique
    intro y hy
    change A.one y ∈ W.1
    simpa only [Subsingleton.elim y s] using! hx
  have hbq : b ∈ (W.2.primeIdealOf ⟨A.one s,hx⟩).asIdeal := by
    rw [← IdentityChart.sectionIdeal_eq_primeIdealOf A.one W V hpre s (by trivial)]
    exact hb
  exact A.identityDivisorNumerator_selected_support s W hx n hn b hb a
    (parameterPowerReduction b n e) (parameterPowerReduction_idempotent b n e he)
    (parameterPowerReduction_selected_residue b n _ hn hbq e heq)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorNumerator_highJet_selected_support
