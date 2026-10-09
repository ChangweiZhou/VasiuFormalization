/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
Adapted from Definitions/Def_WeierstrassCurve_DrinfeldBasisRelative.lean
at upstream commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09: generalized the actual section/divisor condition from the donor projective model to any existing relative group carrier; definitions unchanged.
-/
import RequestProject.Reuse.AnthropicRelativeGroupLawKernel
import RequestProject.Reuse.AnthropicRelativeDivisor

set_option autoImplicit false

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

def linCombOver (G : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (P Q : SchemeHomOver t f) (a b : ℕ) : SchemeHomOver t f :=
  G.mul t (G.nsmul t a P) (G.nsmul t b Q)

def basisTupleOver (G : RelativeGroupLaw R f) (q : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f) :
    Fin (q * q) → (T ⟶ A) :=
  fun i => (G.linCombOver t P Q (i.val / q) (i.val % q)).1

theorem basisTupleOver_over (G : RelativeGroupLaw R f) (q : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f) (i : Fin (q * q)) :
    G.basisTupleOver q t P Q i ≫ f = t :=
  (G.linCombOver t P Q (i.val / q) (i.val % q)).2

def basisDivisorOver (G : RelativeGroupLaw R f) (q : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f) :
    (pullback f t).IdealSheafData :=
  prodKerGraph f (G.basisTupleOver q t P Q) (G.basisTupleOver_over q t P Q)

def torsionIdealOver (G : RelativeGroupLaw R f) (q : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) : (pullback f t).IdealSheafData :=
  (pullback.fst (G.schemeNsmul q) (G.one (𝟙 (Spec (CommRingCat.of R)))).1).ker.comap
    (pullback.fst f t)

def IsDrinfeldBasisOver (G : RelativeGroupLaw R f) (q : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f) : Prop :=
  G.basisDivisorOver q t P Q = G.torsionIdealOver q t

end GoodReductionJacobian.RelativeGroupLaw

end
