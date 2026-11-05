import RequestProject.Reuse.TwistedVerschiebungIteration
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Quotient.Defs
noncomputable section
namespace VasiuICM
universe uW uP
variable (W : Type uW) [CommRing W] (σ : W →+* W)
variable (P : Type uP) [AddCommGroup P] [Module W P]
/-- Optional range condition in the outer scalar action, with genuine twisted target. -/
def twistedVerschiebungRangeInIdeal (J : Ideal W) (n : ℕ) :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    (P →ₗ[W] ringHomTensorCarrier W W σ P) → Prop := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  intro V
  letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P
  letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P
  exact LinearMap.range (twistedVerschiebungIterate W σ P V n) ≤ J • ⊤

def twistedVerschiebungOptionalNilpotent (J : Ideal W) :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    (P →ₗ[W] ringHomTensorCarrier W W σ P) → Prop := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  exact fun V => ∃ n, twistedVerschiebungRangeInIdeal W σ P J n V

theorem twistedVerschiebungRangeInIdeal_succ (J : Ideal W) (n : ℕ) :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P),
      twistedVerschiebungRangeInIdeal W σ P J n V →
      twistedVerschiebungRangeInIdeal W σ P J (n+1) V := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  intro V h
  letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P
  letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P
  letI := ringHomTensorAddCommGroup W W ((twistedCoefficientPower W σ n).comp σ) P
  letI := ringHomTensorTargetModule W W ((twistedCoefficientPower W σ n).comp σ) P
  let S := twistedVerschiebungStep W σ P (twistedCoefficientPower W σ n) V
  have hm : (J • (⊤ : Submodule W (ringHomTensorCarrier W W
      (twistedCoefficientPower W σ n) P))).map S ≤ J • ⊤ := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  exact hm (Submodule.mem_map_of_mem (h (LinearMap.mem_range_self _ x)))

theorem twistedVerschiebungOptionalNilpotent_iff_positive (J : Ideal W) :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P),
      twistedVerschiebungOptionalNilpotent W σ P J V ↔
      ∃ n, 0 < n ∧ twistedVerschiebungRangeInIdeal W σ P J n V := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  intro V
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n+1, Nat.zero_lt_succ n, twistedVerschiebungRangeInIdeal_succ W σ P J n V hn⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩

theorem twistedVerschiebungRangeInIdeal_iff_quotient_zero (J : Ideal W) (n : ℕ) :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ (V : P →ₗ[W] ringHomTensorCarrier W W σ P),
    letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P
    letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P
    twistedVerschiebungRangeInIdeal W σ P J n V ↔
      (J • (⊤ : Submodule W (ringHomTensorCarrier W W
        (twistedCoefficientPower W σ n) P))).mkQ.comp
          (twistedVerschiebungIterate W σ P V n) = 0 := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  intro V
  letI := ringHomTensorAddCommGroup W W (twistedCoefficientPower W σ n) P
  letI := ringHomTensorTargetModule W W (twistedCoefficientPower W σ n) P
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h (LinearMap.mem_range_self _ x))
  · intro h y hy
    obtain ⟨x, rfl⟩ := hy
    exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h x)

end VasiuICM
set_option pp.universes true
#check @VasiuICM.twistedVerschiebungRangeInIdeal
#print axioms VasiuICM.twistedVerschiebungRangeInIdeal
#check @VasiuICM.twistedVerschiebungOptionalNilpotent
#print axioms VasiuICM.twistedVerschiebungOptionalNilpotent
#check @VasiuICM.twistedVerschiebungRangeInIdeal_succ
#print axioms VasiuICM.twistedVerschiebungRangeInIdeal_succ
#check @VasiuICM.twistedVerschiebungOptionalNilpotent_iff_positive
#print axioms VasiuICM.twistedVerschiebungOptionalNilpotent_iff_positive
#check @VasiuICM.twistedVerschiebungRangeInIdeal_iff_quotient_zero
#print axioms VasiuICM.twistedVerschiebungRangeInIdeal_iff_quotient_zero
