import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The Lie quotient tangent model

This file formalizes the linear algebra in Lemma `lem:tangent` of
`Vasiu_integral_models_streamlined.tex`: the image of a Lie submodule in an
ambient parabolic quotient is its quotient by the parabolic intersection, and
a transverse slice is canonically the same quotient.
-/

universe uK uH

namespace VasiuICM

variable {k : Type uK} {H : Type uH}
variable [Field k] [AddCommGroup H] [Module k H]

/-- **The submodule `𝔭_k = 𝔤_k ∩ 𝔮_k` in Lemma `lem:tangent`.**

It is expressed intrinsically as a submodule of `g`, by pulling the ambient
parabolic Lie submodule back along the inclusion `g ↪ H`. -/
def LieParabolicSubmodule (g q : Submodule k H) : Submodule k g :=
  q.comap g.subtype

/-- **The actual common tangent model `𝔤_k/𝔭_k` in Lemma `lem:tangent`.** -/
abbrev LieQuotientTangentModel (g q : Submodule k H) :=
  g ⧸ LieParabolicSubmodule g q

/-- **The map from `𝔤_k` to the ambient Siegel quotient in Lemma
`lem:tangent`.** -/
def lieToAmbientQuotient (g q : Submodule k H) : g →ₗ[k] H ⧸ q :=
  q.mkQ.comp g.subtype

/-- The kernel of the map from `𝔤_k` to the ambient quotient is exactly the
parabolic intersection `𝔤_k ∩ 𝔮_k` from Lemma `lem:tangent`. -/
theorem lieToAmbientQuotient_ker (g q : Submodule k H) :
    LinearMap.ker (lieToAmbientQuotient g q) = LieParabolicSubmodule g q := by
  ext x
  simp [lieToAmbientQuotient, LieParabolicSubmodule]

/-- **Canonical first-isomorphism-theorem identification in Lemma
`lem:tangent`.**

It realizes the image of `𝔤_k` in `𝔥_k/𝔮_k` as the actual quotient
`𝔤_k/(𝔤_k∩𝔮_k)`. -/
noncomputable def lieQuotientEquivRange (g q : Submodule k H) :
    LieQuotientTangentModel g q ≃ₗ[k]
      LinearMap.range (lieToAmbientQuotient g q) :=
  (Submodule.quotEquivOfEq (LieParabolicSubmodule g q)
      (LinearMap.ker (lieToAmbientQuotient g q))
      (lieToAmbientQuotient_ker g q).symm).trans
    (lieToAmbientQuotient g q).quotKerEquivRange

/-- Application formula for the first-isomorphism-theorem identification in
Lemma `lem:tangent`. -/
@[simp] theorem lieQuotientEquivRange_apply (g q : Submodule k H) (x : g) :
    lieQuotientEquivRange g q (Submodule.Quotient.mk x) =
      ⟨lieToAmbientQuotient g q x, ⟨x, rfl⟩⟩ := by
  simp only [lieQuotientEquivRange, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk]
  apply Subtype.ext
  exact LinearMap.quotKerEquivRange_apply_mk (lieToAmbientQuotient g q) x

/-- Inverse formula for the first-isomorphism-theorem identification in Lemma
`lem:tangent`. -/
@[simp] theorem lieQuotientEquivRange_symm_apply (g q : Submodule k H)
    (x : g) :
    (lieQuotientEquivRange g q).symm
      ⟨lieToAmbientQuotient g q x, ⟨x, rfl⟩⟩ = Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq]
  exact lieQuotientEquivRange_apply g q x

/-- **Transverse-slice identification in Lemma `lem:tangent`.**

A chosen slice complementary to `𝔭_k` maps canonically and bijectively to the
actual quotient `𝔤_k/𝔭_k`; no arbitrary model equivalence is assumed. -/
noncomputable def sliceComplementEquivLieQuotient
    (g q : Submodule k H) (n : Submodule k g)
    (hcompl : IsCompl n (LieParabolicSubmodule g q)) :
    n ≃ₗ[k] LieQuotientTangentModel g q :=
  (Submodule.quotientEquivOfIsCompl (LieParabolicSubmodule g q) n hcompl.symm).symm

/-- The transverse-slice equivalence sends a slice vector to its quotient
class, as asserted in Lemma `lem:tangent`. -/
@[simp] theorem sliceComplementEquivLieQuotient_apply
    (g q : Submodule k H) (n : Submodule k g)
    (hcompl : IsCompl n (LieParabolicSubmodule g q)) (x : n) :
    sliceComplementEquivLieQuotient g q n hcompl x =
      Submodule.Quotient.mk (x : g) := by
  exact Submodule.quotientEquivOfIsCompl_symm_apply _ _ _ x

/-- Transversality makes the slice-to-Lie-quotient map bijective in Lemma
`lem:tangent`. -/
theorem sliceComplementEquivLieQuotient_bijective
    (g q : Submodule k H) (n : Submodule k g)
    (hcompl : IsCompl n (LieParabolicSubmodule g q)) :
    Function.Bijective (sliceComplementEquivLieQuotient g q n hcompl) :=
  (sliceComplementEquivLieQuotient g q n hcompl).bijective

end VasiuICM
