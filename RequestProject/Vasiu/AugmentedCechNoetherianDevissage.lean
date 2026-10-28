import RequestProject.Vasiu.AugmentedCechCoefficientExtension
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!  Native prime-module devissage of the
literal coefficient augmentation. The geometric prime-case proof is NOT
assumed solved: it is the single explicit input of the algebraic consumer. -/
noncomputable section
universe u
namespace VasiuICM
variable {R C0 C1 : Type u} [CommRing R]
    [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]

/-- Zero coefficient modules have exactly zero coefficient H0. -/
theorem coefficientH0Exact_subsingleton (c : C0) (δ : C0 →ₗ[R] C1)
    (N : Type u) [AddCommGroup N] [Module R N] [Subsingleton N] :
    CoefficientH0Exact c δ N := by
  constructor
  · exact Function.injective_of_subsingleton _
  · intro x
    constructor
    · intro _
      exact ⟨0,Subsingleton.elim _ _⟩
    · intro _
      exact Subsingleton.elim _ _

/-- Transport the actual coefficient assertion along a coefficient equivalence.
This uses the proved extension theorem for 0→N→N'→0, so no arbitrary
isomorphism of kernels or comparison complexes is supplied. -/
theorem coefficientH0Exact_of_linearEquiv
    [Module.Flat R C0] [Module.Flat R C1]
    (c : C0) (δ : C0 →ₗ[R] C1) (hc : δ c = 0)
    {N N' : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] (e : N ≃ₗ[R] N')
    (h : CoefficientH0Exact c δ N) : CoefficientH0Exact c δ N' := by
  apply coefficientH0Exact_of_shortExact c δ hc e.toLinearMap
    (0 : N' →ₗ[R] PUnit.{u+1}) e.injective
    (Function.surjective_to_subsingleton _) ?_ h
    (coefficientH0Exact_subsingleton c δ PUnit.{u+1})
  intro x
  constructor
  · intro _
    exact ⟨e.symm x,e.apply_symm_apply x⟩
  · intro _
    rfl

/-- Honest noetherian devissage consumer. Once the geometric comparison
has proved the literal assertion for every prime quotient, all finite
coefficient modules follow, including N=R without assuming R reduced. -/
theorem coefficientH0Exact_of_prime_quotients
    [IsNoetherianRing R] [Module.Flat R C0] [Module.Flat R C1]
    (c : C0) (δ : C0 →ₗ[R] C1) (hc : δ c = 0)
    (hprime : ∀ p : PrimeSpectrum R, CoefficientH0Exact c δ (R ⧸ p.1))
    (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] :
    CoefficientH0Exact c δ N := by
  apply IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R
    (inferInstance : Module.Finite R N)
    (motive := fun N _ _ _ => CoefficientH0Exact c δ N)
  · intro N _ _ _ _
    exact coefficientH0Exact_subsingleton c δ N
  · intro N _ _ _ p e
    exact coefficientH0Exact_of_linearEquiv c δ hc e.symm (hprime p)
  · intro N1 _ _ _ N2 _ _ _ N3 _ _ _ f g hf hg hfg h1 h3
    exact coefficientH0Exact_of_shortExact c δ hc f g hf hg hfg h1 h3

end VasiuICM
#print axioms VasiuICM.coefficientH0Exact_subsingleton
#print axioms VasiuICM.coefficientH0Exact_of_linearEquiv
#print axioms VasiuICM.coefficientH0Exact_of_prime_quotients
