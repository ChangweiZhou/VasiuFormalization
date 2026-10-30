import RequestProject.Vasiu.StandardEtaleDerivativeLocalizerEquiv
import Mathlib.Algebra.Polynomial.Lifts

/-! Genuine lifting of a standard-étale presentation across a quotient.
The reduction is an actual coefficient-mapped standard-étale algebra, with
its literal generator preserved. This supplies a local object-lifting leaf
for square-zero deformation arguments; it does not assert smooth descent,
finite-étale global effectivity, or compatibility of nonunique smooth lifts. -/
noncomputable section
open Polynomial
namespace VasiuICM.EtaleDeformation
variable (R : Type*) [CommRing R] (I : Ideal R)

 theorem exists_standardEtale_quotient_lift (P : StandardEtalePair (R ⧸ I)) :
    ∃ Q : StandardEtalePair R,
      ∃ e : (Q.map (Ideal.Quotient.mk I)).Ring ≃ₐ[R ⧸ I] P.Ring,
        e (Q.map (Ideal.Quotient.mk I)).X = P.X := by
  have hs : Function.Surjective (Polynomial.map (Ideal.Quotient.mk I)) :=
    Polynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨f,hf,_,hfm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts P.f).mpr (hs P.f)) P.monic_f
  obtain ⟨g,hg⟩ := hs P.g
  let Q : StandardEtalePair R :=
    { f := f
      monic_f := hfm
      g := g * f.derivative
      cond := ⟨g,0,1,by simp only [mul_zero,add_zero,pow_one]; exact mul_comm _ _⟩ }
  have hfQ : (Q.map (Ideal.Quotient.mk I)).f = P.f := hf
  have hgQ : (Q.map (Ideal.Quotient.mk I)).g = P.g * P.f.derivative := by
    change Polynomial.map (Ideal.Quotient.mk I) (g * f.derivative) = _
    rw [Polynomial.map_mul,← Polynomial.derivative_map,hg,hf]
  exact ⟨Q,derivativeLocalizerEquiv P (Q.map (Ideal.Quotient.mk I)) hfQ hgQ,
    derivativeLocalizerEquiv_X P (Q.map (Ideal.Quotient.mk I)) hfQ hgQ⟩

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.exists_standardEtale_quotient_lift
