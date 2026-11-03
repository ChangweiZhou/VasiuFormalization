import RequestProject.Reuse.WittCoordinateAuxiliaryKernel

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))

def wittCoordinateQuotientStep (n : ℕ) : (S ⧸ J^(n+1)) →+* (S ⧸ J^n) :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))

theorem wittCoordinateQuotientStep_mk (n : ℕ) (f : S) :
    wittCoordinateQuotientStep p k n (Ideal.Quotient.mk (J^(n+1)) f) = Ideal.Quotient.mk (J^n) f := rfl

theorem wittCoordinateQuotientStep_surjective (n : ℕ) :
    Function.Surjective (wittCoordinateQuotientStep p k n) := Ideal.Quotient.factor_surjective _

theorem wittCoordinateQuotientStep_kernel (n : ℕ) :
    RingHom.ker (wittCoordinateQuotientStep p k n) = Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n) := by
  ext x
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (J^n) f = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,wittCoordinateQuotient_mem_image_iff]

theorem wittCoordinateQuotientStep_frobenius (n : ℕ) (x : S ⧸ J^(n+1)) :
    wittCoordinateQuotientStep p k n (wittCoordinateQuotientFrobenius p k (n+1) x) =
      wittCoordinateQuotientFrobenius p k n (wittCoordinateQuotientStep p k n x) := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

end VasiuICM
