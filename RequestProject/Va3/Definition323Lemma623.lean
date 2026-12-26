import RequestProject.Conditional.FullPrimeToPSourceConclusion
import RequestProject.Conditional.CorrectedPreabelianTransferBase
import RequestProject.Concrete.AdelicLevel
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import RequestProject.Conditional.CorrectedPreabelianTransferDataCore
import RequestProject.Concrete.ReductiveGroupSchemeSGA3

/-!
# Va3 3.2.3 and Lemma 6.2.3, stated as in the paper

Source: Vasiu, *Integral canonical models of Shimura varieties of preabelian type*,
arXiv math/0307098 (file `Va2.tex` of v1): Definitions 3.2.3 (l. 1593–1630) and Lemma 6.2.3
(l. 4705–4714).

**3.2.3.** An integral model of `Sh_H(G,X)` over `O` is a faithfully flat `O`-scheme `𝓜` with a
continuous `G(𝔸_f^p)`-action and a `G(𝔸_f^p)`-equivariant isomorphism `𝓜_L ≅ Sh_H(G,X)_L` (1); it is
smooth if below some compact open `H₀ ⊆ G(𝔸_f^p)` the quotients are smooth of finite type with
finite étale transitions (2); it has the EP (3); an integral canonical model is a smooth integral
model over `O_(v)` with the EP (6). Here `H = H_p` is a compact open subgroup of `G(ℚ_p)` and
`Sh_H(G,X) = Sh(G,X)/H` is the all-level object over the reflex field.

`FullPrimeToPSourceConclusion` already carries every clause of (1), (2), (3) for a model `𝓜` and a
generic object; what it leaves free is *which* generic object. `IsIntegralCanonicalModelOf` below
fixes it to the given `Sh_H(G,X)` with its `G(𝔸_f^p)`-action. Va3 takes the existence of the
generic object from Deligne and Milne; it enters here as `AllLevelGenericShimura` data, tied to the
finite-level varieties of a `ModelGeometryBoundary` at the levels `H_p × K^p`.

**6.2.3.** For two quadruples `(G_i, X_i, H_i, v_i)` with the same derived group and the same
adjoint quadruple, `Sh_p(G_1,X_1,H_1)` exists and has the EP iff `Sh_p(G_2,X_2,H_2)` does; and then
the connected components of the two integral canonical models over the common strict
henselization `O_(v_1)^sh = O_(v_2)^sh` are isomorphic. `Va3Lemma623Statement` states exactly this,
with the common derived group and the common adjoint quadruple supplied as data
(`Va3Lemma623Comparison`). The repository's older `Va3Lemma623TransferTheorem` is the GST 8.2.4
transfer built from the proof of 6.2.3, not this statement.

These are statements (definitions of propositions); nothing here is assumed or proved.
This is part of roadmap step 5.
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory ICMGeometry FiniteLevel

/-! ## Levels `H_p × K^p` -/

/-- The `p`-component `𝔸_f → ℚ_p` of a finite adele of `ℚ`. -/
def finiteAdelePComponent (p : ℕ) (hp : p.Prime) :
    RationalFiniteAdeleRing →ₐ[ℚ] RationalPadicField p hp :=
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨p, hp⟩
  haveI : Fact (Nat.Prime ((⟨p, hp⟩ : Nat.Primes) : ℕ)) := ⟨hp⟩
  let ev : RationalFiniteAdeleRing →+* v.adicCompletion ℚ :=
    RestrictedProduct.evalRingHom
      (fun w : IsDedekindDomain.HeightOneSpectrum ℤ ↦ w.adicCompletion ℚ) v
  (((Padic.adicCompletionEquiv ℤ ⟨p, hp⟩).symm :
      v.adicCompletion ℚ →+* ℚ_[((⟨p, hp⟩ : Nat.Primes) : ℕ)]).comp ev).toRatAlgHom

universe v

/-- The level `H_p × K^p ⊆ G(𝔸_f)`: the finite adeles whose `p`-component lies in `H_p` and
whose prime-to-`p` part lies in `K^p`. -/
def productLevel {p : ℕ} {hp : p.Prime} {G : AffineGroupHopf.{0, v} ℚ}
    (Hp : PAdicLevel p hp G) (K : Subgroup (G.Points (RationalAwayFromPAdeleRing p hp))) :
    FiniteAdelicLevel G where
  subgroup :=
    Hp.subgroup.comap (AffineGroupHopf.Points.mapAlg G (finiteAdelePComponent p hp)) ⊓
      K.comap (AffineGroupHopf.Points.mapAlg G (rationalFiniteAdeleAwayRestrictionAlgHom p hp))

theorem mem_productLevel {p : ℕ} {hp : p.Prime} {G : AffineGroupHopf.{0, v} ℚ}
    (Hp : PAdicLevel p hp G) (K : Subgroup (G.Points (RationalAwayFromPAdeleRing p hp)))
    (g : G.Points RationalFiniteAdeleRing) :
    g ∈ (productLevel Hp K).subgroup ↔
      AffineGroupHopf.Points.mapAlg G (finiteAdelePComponent p hp) g ∈ Hp.subgroup ∧
        AffineGroupHopf.Points.mapAlg G (rationalFiniteAdeleAwayRestrictionAlgHom p hp) g ∈ K :=
  Iff.rfl

theorem productLevel_mono {p : ℕ} {hp : p.Prime} {G : AffineGroupHopf.{0, v} ℚ}
    (Hp : PAdicLevel p hp G) {K₁ K₂ : Subgroup (G.Points (RationalAwayFromPAdeleRing p hp))}
    (h : K₁ ≤ K₂) : (productLevel Hp K₁).subgroup ≤ (productLevel Hp K₂).subgroup :=
  fun _ hg => ⟨hg.1, h hg.2⟩

end VasiuICM.Va3
