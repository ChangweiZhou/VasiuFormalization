import RequestProject.Conditional.CorrectedPreabelianTransferBase
import RequestProject.Vasiu.ModularCurveAdjointDatum
import RequestProject.Concrete.LocalizedIntegers

/-!
# The existing modular reflex prime and its actual localized integer ring

This leaf extracts the existing arithmetic definitions under their original
names. The displayed reflex field is the definitionally equal computed field
used by the literal boundary. Its equality proof is named directly, retaining
the same transported prime. No alternate prime or assumed ring equivalence
is introduced. The broad original modules re-export this leaf.
-/

noncomputable section
namespace VasiuICM.ModularCurveLiteralSemantics

/-- The ring of integers of the actual modular reflex field `ℚ`, identified
with `ℤ`.  The first equivalence identifies the bottom intermediate field of
the fixed algebraic closure with `ℚ`; the second is the standard computation
`𝓞_ℚ = ℤ`. -/
noncomputable def ratReflexRingEquiv :
    NumberField.RingOfIntegers ReflexNumberField.rat.field ≃+* ℤ :=
  (NumberField.RingOfIntegers.mapRingEquiv
      (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).toRingEquiv).trans
    Rat.ringOfIntegersEquiv

/-- The actual prime of the modular reflex field above the rational prime
`p`.  It is the pullback of `(p) ⊂ ℤ` under `𝓞_ℚ ≃ ℤ`, transported along the
proved equality `E(G^ad,X^ad) = ℚ`. -/
noncomputable def basePrime (p : ℕ) (hp : p.Prime) :
    ReflexPrimeDatum ModularCurveShimura.adjointReflexField := by
  rw [ModularCurveShimura.adjointReflexField_eq_rat]
  exact
    { prime := Ideal.comap ratReflexRingEquiv.toRingHom (intPrimeIdeal p hp)
      isPrime :=
        (intPrimeIdeal_isPrime p hp).comap ratReflexRingEquiv.toRingHom }

/-- The prime transport is independent of the proof of the computed reflex
field equality, including the original literal-boundary equality proof. -/
theorem basePrime_eq_transport (p : ℕ) (hp : p.Prime)
    (e : ModularCurveShimura.adjointReflexField = ReflexNumberField.rat) :
    basePrime p hp = Eq.mpr (congrArg ReflexPrimeDatum e)
      ({ prime := Ideal.comap ratReflexRingEquiv.toRingHom (intPrimeIdeal p hp)
         isPrime := (intPrimeIdeal_isPrime p hp).comap ratReflexRingEquiv.toRingHom } :
        ReflexPrimeDatum ReflexNumberField.rat) := by
  unfold basePrime
  rfl

end VasiuICM.ModularCurveLiteralSemantics

namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics

def modularBasePrimeRingEquiv (p : ℕ) (hp : p.Prime) :
    (basePrime p hp).localRing ≃+* IntLocalizedAt p hp := by
  let v : ReflexPrimeDatum ReflexNumberField.rat :=
    ⟨Ideal.comap ratReflexRingEquiv.toRingHom (intPrimeIdeal p hp),
      (intPrimeIdeal_isPrime p hp).comap ratReflexRingEquiv.toRingHom⟩
  have hlocal (F : ReflexNumberField) (e : F = ReflexNumberField.rat) :
      (Eq.mpr (congrArg ReflexPrimeDatum e) v).localRing ≃+* IntLocalizedAt p hp := by
    subst F
    change Localization.AtPrime
      (Ideal.comap ratReflexRingEquiv.toRingHom (intPrimeIdeal p hp)) ≃+* IntLocalizedAt p hp
    refine IsLocalization.ringEquivOfRingEquiv
      (M := (Ideal.comap ratReflexRingEquiv.toRingHom (intPrimeIdeal p hp)).primeCompl)
      (T := intPrimeCompl p hp) _ _ ratReflexRingEquiv ?_
    rw [intPrimeCompl_eq_primeCompl]
    change ((intPrimeIdeal p hp).primeCompl.comap ratReflexRingEquiv.toMonoidHom).map
      ratReflexRingEquiv.toMonoidHom = (intPrimeIdeal p hp).primeCompl
    exact Submonoid.map_comap_eq_of_surjective ratReflexRingEquiv.surjective _
  exact hlocal _ ModularCurveShimura.adjointReflexField_eq_rat

end VasiuICM.StandardModularIntegralComponentBase

#print axioms VasiuICM.ModularCurveLiteralSemantics.basePrime_eq_transport
#print axioms VasiuICM.StandardModularIntegralComponentBase.modularBasePrimeRingEquiv
