import RequestProject.Vasiu.IdentityDivisorCanonicalSection

/-! A positive frame from a supplied regular equation, without rechoosing its parameter. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors
namespace VasiuICM

theorem regularEquation_positiveFrame {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (t : Γ(X, U.1))
    (ht : t ∈ nonZeroDivisors Γ(X, U.1))
    (hI : I.ideal U = Ideal.span {t}) (n : ℕ) :
    ∃ η : Γ(Scheme.Modules.dual ((I ^ n).toModules), U.1),
      Scheme.Modules.IsFrameOn η U.1 ∧
      Scheme.Modules.Hom.app (I ^ n).unitToDualModules U.1 (1 : Γ(X, U.1)) =
        (t ^ n) • η := by
  have hpow : (I ^ n).ideal U = Ideal.span {t ^ n} := by
    change (I.ideal U) ^ n = Ideal.span {t ^ n}
    rw [hI, Ideal.span_singleton_pow]
  let ξ := (I ^ n).regularEquationSection U (t ^ n) hpow
  have hξ : Scheme.Modules.IsFrameOn ξ U.1 :=
    (I ^ n).isFrameOn_regularEquationSection U
      ((nonZeroDivisors Γ(X, U.1)).pow_mem ht n) hpow
  refine ⟨Scheme.Modules.dualFrame ξ hξ,
    Scheme.Modules.isFrameOn_dualFrame ξ hξ, ?_⟩
  rw [(I ^ n).unitToDualModules_app_one_dualFrame ξ hξ]
  rw [(I ^ n).toModulesι_regularEquationSection U (t ^ n) hpow]

end VasiuICM
#print axioms VasiuICM.regularEquation_positiveFrame
