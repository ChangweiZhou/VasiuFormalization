import RequestProject.Reuse.WittCoordinateQuotientOperators
import RequestProject.Reuse.RegularPrincipalDividedFrobenius
import RequestProject.Reuse.FrobeniusFrameData

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
local notation "σ" => wittPowerSeriesFrobenius 2 p k

theorem wittCoordinateQuotientFrobenius_mod_p (n : ℕ) (x : S ⧸ J^n) :
    wittCoordinateQuotientFrobenius p k n x - x^p ∈ Ideal.span {(p:S ⧸ J^n)} := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [wittCoordinateQuotientFrobenius_mk, ← map_pow, ← map_sub]
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (wittFinTwoFrobenius_mod_p p k f)
  rw [hb,map_mul,map_natCast]
  exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk (J^n) b,rfl⟩

theorem wittCoordinateQuotient_relation_prime_le_jacobson (n : ℕ) :
    Ideal.span {Ideal.Quotient.mk (J^n) E} ⊔ Ideal.span {(p:S ⧸ J^n)} ≤ Ring.jacobson (S ⧸ J^n) := by
  have hm := Ring.le_comap_jacobson (Ideal.Quotient.mk (J^n))
  have hE : E ∈ Ring.jacobson S :=
    wittFinTwoRelation_prime_le_jacobson p k ((show Ideal.span {E} ≤ Ideal.span {E} ⊔ Ideal.span {(p:S)} from le_sup_left) (Ideal.subset_span (Set.mem_singleton E)))
  have hp : (p:S) ∈ Ring.jacobson S :=
    wittFinTwoRelation_prime_le_jacobson p k ((show Ideal.span {(p:S)} ≤ Ideal.span {E} ⊔ Ideal.span {(p:S)} from le_sup_right) (Ideal.subset_span (Set.mem_singleton (p:S))))
  apply sup_le
  · apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact hm hE
  · apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    simpa only [Ideal.mem_comap,map_natCast] using! hm hp

def wittCoordinateQuotientFrameData (n : ℕ) :
    FrobeniusFrameData p (S ⧸ J^n) (Ideal.span {Ideal.Quotient.mk (J^n) E})
      (wittCoordinateQuotientFrobenius p k n) where
  divided := regularPrincipalDividedFrobenius (S ⧸ J^n) _
    (wittCoordinateQuotient_relation_regular p k n) (wittCoordinateQuotientFrobenius p k n)
  image_span := regularPrincipalDividedFrobenius_span_range (S ⧸ J^n) _ _ _
  frobenius_mod := wittCoordinateQuotientFrobenius_mod_p p k n
  jacobson := wittCoordinateQuotient_relation_prime_le_jacobson p k n

end VasiuICM
