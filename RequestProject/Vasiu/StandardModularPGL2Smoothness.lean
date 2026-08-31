import RequestProject.Vasiu.StandardModularPGL2FppfSurjective
import RequestProject.Vasiu.StandardModularZariskiClosure

/-!
# Smoothness of the represented integral PGL₂

The two invariant principal charts of the actual integral adjoint quotient
are Laurent extensions and cover the represented PGL₂.  Each localized
PGL₂ coordinate algebra is therefore an algebra retract of the
corresponding localized GL₂ coordinate algebra.  Smoothness passes to this
retract, and locality on the target along the two principal opens proves
smoothness of the exact represented integral model.

This is genuine scheme-theoretic smoothness (`Algebra.Smooth`) and does not
use any legacy weighted-root-generation predicate.
-/

namespace VasiuICM

open scoped TensorProduct

namespace Algebra

universe u v w

/-- Formal smoothness passes to an algebra retract. -/
theorem FormallySmooth.of_retract
    {R : Type u} {A : Type v} {P : Type w}
    [CommRing R] [CommRing A] [CommRing P]
    [Algebra R A] [Algebra R P]
    (iota : A →ₐ[R] P) (retract : P →ₐ[R] A)
    (hsplit : retract.comp iota = AlgHom.id R A)
    [hP : Algebra.FormallySmooth R P] :
    Algebra.FormallySmooth R A := by
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI f ↦ ?_
  obtain ⟨g, hg⟩ :=
    Algebra.FormallySmooth.comp_surjective R P I hI (f.comp retract)
  refine ⟨g.comp iota, ?_⟩
  rw [← AlgHom.comp_assoc, hg, AlgHom.comp_assoc, hsplit, AlgHom.comp_id]

end Algebra

namespace GL2AdjointIntegralModel

open GL2AdjointBase

variable (p : ℕ) (hp : p.Prime)

local notation "O" => IntLocalizedAt p hp
local notation "A" => IntegralAdjointCoord p hp
local notation "B" => GeneralLinearCoordinate.Coordinate (Fin 2) O

noncomputable local instance smoothIntegralGL2Hopf : HopfAlgebra O B :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) O

/-- Evaluation of a Laurent polynomial at one, over the integral base. -/
noncomputable def laurentEvalOne
    (S : Type) [CommRing S] [Algebra O S] :
    LaurentPolynomial S →ₐ[O] S :=
  { LaurentPolynomial.eval₂ (RingHom.id S) 1 with
    commutes' := by
      intro r
      rw [IsScalarTower.algebraMap_apply O S (LaurentPolynomial S)]
      exact LaurentPolynomial.eval₂_C
        (RingHom.id S) 1 (algebraMap O S r) }

/-- If a Laurent extension is formally smooth over the integral base, then
its coefficient algebra is formally smooth, by evaluation at one. -/
theorem laurent_formallySmooth_retract
    (S : Type) [CommRing S] [Algebra O S]
    [Algebra.FormallySmooth O (LaurentPolynomial S)] :
    Algebra.FormallySmooth O S := by
  let iota : S →ₐ[O] LaurentPolynomial S :=
    IsScalarTower.toAlgHom O S (LaurentPolynomial S)
  let retract := laurentEvalOne p hp S
  apply Algebra.FormallySmooth.of_retract iota retract
  apply AlgHom.ext
  intro x
  exact LaurentPolynomial.eval₂_C (RingHom.id S) 1 x

/-- The first invariant principal chart of the represented integral PGL₂ is
smooth over `Z_(p)`. -/
theorem integralChartU_smooth (five_le_p : 5 ≤ p) :
    Algebra.Smooth O
      (Localization.Away (integralChartU p hp five_le_p)) := by
  let AU := Localization.Away (integralChartU p hp five_le_p)
  let BU := Localization.Away
    (integralAdjointQuotientAlgHom p hp
      (integralChartU p hp five_le_p))
  let LU := LaurentPolynomial AU
  letI : Algebra.Smooth O B :=
    StandardModularZariskiClosure.generalLinearTwo_isSmooth O
  letI : Algebra.Smooth B BU :=
    Algebra.Smooth.of_isLocalization_Away
      (integralAdjointQuotientAlgHom p hp
        (integralChartU p hp five_le_p))
  letI : Algebra.Smooth O BU := Algebra.Smooth.comp O B BU
  letI : Algebra AU BU :=
    (integralChartUMap p hp five_le_p).toRingHom.toAlgebra
  letI : IsScalarTower O AU BU :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      ((integralChartUMap p hp five_le_p).commutes r).symm
  letI : Algebra.Smooth O LU :=
    Algebra.Smooth.of_equiv
      ((integralChartUAlgEquiv p hp five_le_p).symm.restrictScalars O)
  exact
    { formallySmooth := laurent_formallySmooth_retract p hp AU
      finitePresentation :=
        (Algebra.FinitePresentation.of_finiteType).mp inferInstance }

/-- The complementary invariant principal chart of the represented integral
PGL₂ is smooth over `Z_(p)`. -/
theorem integralChartV_smooth (five_le_p : 5 ≤ p) :
    Algebra.Smooth O
      (Localization.Away (integralChartV p hp five_le_p)) := by
  let AV := Localization.Away (integralChartV p hp five_le_p)
  let BV := Localization.Away
    (integralAdjointQuotientAlgHom p hp
      (integralChartV p hp five_le_p))
  let LV := LaurentPolynomial AV
  letI : Algebra.Smooth O B :=
    StandardModularZariskiClosure.generalLinearTwo_isSmooth O
  letI : Algebra.Smooth B BV :=
    Algebra.Smooth.of_isLocalization_Away
      (integralAdjointQuotientAlgHom p hp
        (integralChartV p hp five_le_p))
  letI : Algebra.Smooth O BV := Algebra.Smooth.comp O B BV
  letI : Algebra AV BV :=
    (integralChartVMap p hp five_le_p).toRingHom.toAlgebra
  letI : IsScalarTower O AV BV :=
    IsScalarTower.of_algebraMap_eq fun r ↦
      ((integralChartVMap p hp five_le_p).commutes r).symm
  letI : Algebra.Smooth O LV :=
    Algebra.Smooth.of_equiv
      ((integralChartVAlgEquiv p hp five_le_p).symm.restrictScalars O)
  exact
    { formallySmooth := laurent_formallySmooth_retract p hp AV
      finitePresentation :=
        (Algebra.FinitePresentation.of_finiteType).mp inferInstance }

/-- The actual represented integral PGL₂ is smooth over `Z_(p)`. -/
theorem integralPGL2_isSmooth (five_le_p : 5 ≤ p) :
    (integralPGL2 p hp).IsSmooth := by
  change Algebra.Smooth O A
  rw [← RingHom.smooth_algebraMap]
  apply RingHom.Smooth.ofLocalizationSpanTarget
    (algebraMap O A)
    ({integralChartU p hp five_le_p,
      integralChartV p hp five_le_p} : Set A)
    (integralChartU_integralChartV_span_eq_top p hp five_le_p)
  rintro ⟨r, hr⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · change RingHom.Smooth
      (algebraMap O
        (Localization.Away (integralChartU p hp five_le_p)))
    rw [RingHom.smooth_algebraMap]
    exact integralChartU_smooth p hp five_le_p
  · change RingHom.Smooth
      (algebraMap O
        (Localization.Away (integralChartV p hp five_le_p)))
    rw [RingHom.smooth_algebraMap]
    exact integralChartV_smooth p hp five_le_p

end GL2AdjointIntegralModel
end VasiuICM
