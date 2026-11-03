import RequestProject.Reuse.PolynomialPrimeDictionaryTransport
open VasiuICM
example (L : Type*) {s t : Semiring L} (h : s = t) (q : PolynomialPrimeDictionary L s) :
    HEq (polynomialPrimeDictionaryTransport L h q).1 q.1 :=
  polynomialPrimeDictionaryTransport_ideal L h q
example (L : Type*) {s t : Semiring L} (h : s = t) (q : PolynomialPrimeDictionary L s) :
    HEq (polynomialPrimeDictionaryComplement L t (polynomialPrimeDictionaryTransport L h q))
      (polynomialPrimeDictionaryComplement L s q) :=
  polynomialPrimeDictionaryTransport_primeCompl L h q
#print axioms VasiuICM.polynomialPrimeDictionaryTransport_ideal
#print axioms VasiuICM.polynomialPrimeDictionaryTransport_primeCompl
