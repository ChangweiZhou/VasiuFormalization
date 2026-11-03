import RequestProject.Reuse.WittCoordinateQuotientStep

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))

def wittCoordinateStepPrincipal (n : ℕ) (z : Ideal.span {Ideal.Quotient.mk (J^(n+1)) E}) :
    Ideal.span {Ideal.Quotient.mk (J^n) E} :=
  wittCoordinateQuotientRelationCoordinate p k n
    (wittCoordinateQuotientStep p k n ((wittCoordinateQuotientRelationCoordinate p k (n+1)).symm z))

theorem wittCoordinateStepPrincipal_coe (n : ℕ) (z : Ideal.span {Ideal.Quotient.mk (J^(n+1)) E}) :
    (wittCoordinateStepPrincipal p k n z : S ⧸ J^n) = wittCoordinateQuotientStep p k n (z : S ⧸ J^(n+1)) := by
  change wittCoordinateQuotientStep p k n ((wittCoordinateQuotientRelationCoordinate p k (n+1)).symm z) * Ideal.Quotient.mk (J^n) E = wittCoordinateQuotientStep p k n (z : S ⧸ J^(n+1))
  rw [← wittCoordinateQuotientStep_mk p k n E,← map_mul]
  exact congrArg (wittCoordinateQuotientStep p k n) (regularPrincipalIdealCoordinateEquiv_symm_mul _ _ (wittCoordinateQuotient_relation_regular p k (n+1)) z)

theorem wittCoordinateStepPrincipal_divided (n : ℕ) (z : Ideal.span {Ideal.Quotient.mk (J^(n+1)) E}) :
    (wittCoordinateQuotientFrameData p k n).divided (wittCoordinateStepPrincipal p k n z) =
      wittCoordinateQuotientStep p k n ((wittCoordinateQuotientFrameData p k (n+1)).divided z) := by
  change regularPrincipalDividedFrobenius _ _ _ _ (regularPrincipalIdealCoordinateEquiv _ _ _ _) = _
  rw [regularPrincipalDividedFrobenius_coordinate]
  exact (wittCoordinateQuotientStep_frobenius p k n _).symm

def wittCoordinateAuxiliaryProjectionIdeal (n : ℕ)
    (z : ↥(Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n))) :
    Ideal.span {Ideal.Quotient.mk (J^n) E} :=
  ⟨wittCoordinateQuotientStep p k n (z : S ⧸ J^(n+1)), by
    obtain ⟨h,hh,t,ht,he⟩ := Submodule.mem_sup.mp z.property
    rw [← he,map_add]
    have ht0 : wittCoordinateQuotientStep p k n t = 0 := by
      change t ∈ RingHom.ker _
      rw [wittCoordinateQuotientStep_kernel]
      exact ht
    rw [ht0,add_zero,← wittCoordinateStepPrincipal_coe p k n ⟨h,hh⟩]
    exact (wittCoordinateStepPrincipal p k n ⟨h,hh⟩).property⟩

theorem wittCoordinateAuxiliaryProjectionIdeal_add (n : ℕ)
    (z : Ideal.span {Ideal.Quotient.mk (J^(n+1)) E})
    (t : Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)) :
    wittCoordinateAuxiliaryProjectionIdeal p k n (submoduleSupAddition _ _ _ _ (z,t)) =
      wittCoordinateStepPrincipal p k n z := by
  apply Subtype.ext
  change wittCoordinateQuotientStep p k n ((z : S ⧸ J^(n+1)) + t) = _
  rw [map_add,wittCoordinateStepPrincipal_coe]
  have ht : wittCoordinateQuotientStep p k n (t : S ⧸ J^(n+1)) = 0 := by
    change (t : S ⧸ J^(n+1)) ∈ RingHom.ker _
    rw [wittCoordinateQuotientStep_kernel]
    exact t.property
  rw [ht,add_zero]

theorem wittCoordinateAuxiliaryProjection_divided (n : ℕ) (hn : 1 ≤ n)
    (z : ↥(Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n))) :
    (wittCoordinateQuotientFrameData p k n).divided (wittCoordinateAuxiliaryProjectionIdeal p k n z) =
      wittCoordinateQuotientStep p k n ((wittCoordinateAuxiliaryFrameData p k n hn).divided z) := by
  obtain ⟨⟨h,t⟩,rfl⟩ := submoduleSupAddition_surjective _ _ _ _ z
  rw [wittCoordinateAuxiliaryProjectionIdeal_add,wittCoordinateStepPrincipal_divided]
  change _ = wittCoordinateQuotientStep p k n (wittCoordinateAuxiliaryDivided p k n hn _)
  rw [wittCoordinateAuxiliaryDivided_add]

end VasiuICM
