import RequestProject.Reuse.LocalizationPolynomialCoherence
noncomputable section
namespace VasiuICM

abbrev PolynomialPrimeDictionary (L : Type*) (s : Semiring L) :=
  letI := s
  { q : Ideal (Polynomial L) // q.IsPrime }

def polynomialPrimeDictionaryTransport (L : Type*) {s t : Semiring L} (h : s = t)
    (q : PolynomialPrimeDictionary L s) : PolynomialPrimeDictionary L t := h ▸ q

theorem polynomialPrimeDictionaryTransport_ideal (L : Type*) {s t : Semiring L}
    (h : s = t) (q : PolynomialPrimeDictionary L s) :
    HEq (polynomialPrimeDictionaryTransport L h q).1 q.1 := by
  cases h
  rfl

def polynomialPrimeDictionaryComplement (L : Type*) (s : Semiring L)
    (q : PolynomialPrimeDictionary L s) :=
  letI := s
  letI := q.2
  q.1.primeCompl

theorem polynomialPrimeDictionaryTransport_primeCompl (L : Type*) {s t : Semiring L}
    (h : s = t) (q : PolynomialPrimeDictionary L s) :
    HEq (polynomialPrimeDictionaryComplement L t (polynomialPrimeDictionaryTransport L h q))
      (polynomialPrimeDictionaryComplement L s q) := by
  cases h
  rfl
end VasiuICM
#print axioms VasiuICM.polynomialPrimeDictionaryTransport_ideal
#print axioms VasiuICM.polynomialPrimeDictionaryTransport_primeCompl
