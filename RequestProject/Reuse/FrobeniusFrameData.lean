import RequestProject.Reuse.PrincipalFrobeniusFrameData

noncomputable section
namespace VasiuICM

/-- Frame axioms with ideal and Frobenius fixed; the quotient ring is S/I.
No window equivalence, crystalline comparison, or group association is included. -/
structure FrobeniusFrameData (p : ℕ) (S : Type*) [CommRing S]
    (I : Ideal S) (σ : S →+* S) where
  divided : I →ₛₗ[σ] S
  image_span : Submodule.span S (Set.range divided) = ⊤
  frobenius_mod : ∀ a : S, σ a - a^p ∈ Ideal.span {(p:S)}
  jacobson : I ⊔ Ideal.span {(p:S)} ≤ Ring.jacobson S

def principalFrobeniusFrameData_toFrame (p : ℕ) (S : Type*) [CommRing S]
    (E : S) (σ : S →+* S) (F : PrincipalFrobeniusFrameData p S E σ) :
    FrobeniusFrameData p S (Ideal.span {E}) σ where
  divided := F.divided
  image_span := F.image_span
  frobenius_mod := F.frobenius_mod
  jacobson := F.jacobson

end VasiuICM
