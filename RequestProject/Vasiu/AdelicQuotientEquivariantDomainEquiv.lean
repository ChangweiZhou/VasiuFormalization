import RequestProject.Conditional.CorrectedPreabelianTransferBase

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Transport the actual adelic quotient along a proved rational-equivariant
domain equivalence, leaving every finite-adelic coordinate and level unchanged. -/
noncomputable section
namespace VasiuICM
universe v
variable (G : AffineGroupHopf.{0, v} ℚ)
  (D E : RationalHodgeDomain G) (H : FiniteAdelicLevel G)
  (e : D.carrier ≃ E.carrier)
  (he : ∀ (q : G.Points ℚ) (x : D.carrier), e (q • x) = q • e x)

include he

theorem adelicEquivalent_domainEquiv_iff
    (a b : D.carrier × G.Points RationalFiniteAdeleRing) :
    adelicEquivalent G D H a b ↔
      adelicEquivalent G E H (e a.1, a.2) (e b.1, b.2) := by
  constructor
  · rintro ⟨q, h, hx, ha⟩
    refine ⟨q, h, ?_, ha⟩
    change e b.1 = q • e a.1
    rw [hx, he]
  · rintro ⟨q, h, hx, ha⟩
    refine ⟨q, h, e.injective ?_, ha⟩
    exact hx.trans (he q a.1).symm

/-- Native Quotient.congr on e × id, not a selected quotient bijection. -/
def adelicQuotientEquivariantDomainEquiv :
    AdelicDoubleQuotient G D H ≃ AdelicDoubleQuotient G E H :=
  Quotient.congr (e.prodCongr (Equiv.refl _))
    (adelicEquivalent_domainEquiv_iff G D E H e he)

@[simp] theorem adelicQuotientEquivariantDomainEquiv_mk
    (a : D.carrier × G.Points RationalFiniteAdeleRing) :
    adelicQuotientEquivariantDomainEquiv G D E H e he (Quotient.mk _ a) =
      Quotient.mk _ (e a.1, a.2) := rfl

#print axioms adelicEquivalent_domainEquiv_iff
#print axioms adelicQuotientEquivariantDomainEquiv
#print axioms adelicQuotientEquivariantDomainEquiv_mk
end VasiuICM
