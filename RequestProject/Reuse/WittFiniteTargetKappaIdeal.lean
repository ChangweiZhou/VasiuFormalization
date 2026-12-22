import RequestProject.Reuse.WittFiniteTargetKappaQuotient
import RequestProject.Reuse.WittFiniteTargetDividedFrobenius
import RequestProject.Reuse.WittFrobeniusQuotientMap

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteKappaIdealLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
local notation "π" => Ideal.Quotient.mk (Ideal.span {E})
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ) (hn : 1≤n)
local notation "Bn" => wittFiniteTargetRestrictedSubring p k n hn
local notation "Rn" => Q ⧸ m^n
-- Mathlib v4.31: state the map through `Ideal.Quotient.commRing`, the structure that
-- `WittVector.map` expects.
local notation "q" => (Ideal.Quotient.mk (m^n) : @RingHom Q Rn _
  (@Semiring.toNonAssocSemiring _ (@CommSemiring.toSemiring _
    (@CommRing.toCommSemiring _ (Ideal.Quotient.commRing (m^n))))))
local notation "Sn" => S ⧸ J^n
local notation "In" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
local notation "Hn" => Ideal.span {Ideal.Quotient.mk (J^n) E}

theorem wittFiniteTargetKappaMap_constantCoeff (a : S) :
    wittFiniteTargetConstantCoeff p k n hn (wittFiniteTargetKappaMap p k n hn a) = q (π a) := by
  have h := congrArg q (wittFinTwoFullWittKappa_coeff_zero p k a)
  exact h

theorem wittFiniteTargetKappaQuotient_relation_mem :
    wittFiniteTargetKappaQuotient p k n hn (Ideal.Quotient.mk (J^n) E) ∈ In := by
  have hE : π E = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton E))
  have hc := wittFiniteTargetKappaMap_constantCoeff p k n hn E
  have hz := (congrArg q hE).trans (map_zero q)
  exact hc.trans hz

theorem wittFiniteTargetKappaQuotient_ideal_le :
    Hn ≤ (In).comap (wittFiniteTargetKappaQuotient p k n hn) := by
  apply Ideal.span_le.mpr
  intro a ha
  have he : a = Ideal.Quotient.mk (J^n) E := Set.mem_singleton_iff.mp ha
  subst a
  exact wittFiniteTargetKappaQuotient_relation_mem p k n hn

def wittFiniteTargetKappaIdealMap : Hn →ₛₗ[wittFiniteTargetKappaQuotient p k n hn] In where
  toFun z := ⟨wittFiniteTargetKappaQuotient p k n hn (z:Sn),
    wittFiniteTargetKappaQuotient_ideal_le p k n hn z.property⟩
  map_add' z w := by
    apply Subtype.ext
    exact map_add (wittFiniteTargetKappaQuotient p k n hn) (z:Sn) (w:Sn)
  map_smul' a z := by
    apply Subtype.ext
    exact map_mul (wittFiniteTargetKappaQuotient p k n hn) a (z:Sn)

theorem wittFiniteTargetKappaIdealMap_coe (z : Hn) :
    (wittFiniteTargetKappaIdealMap p k n hn z : Bn) =
      wittFiniteTargetKappaQuotient p k n hn (z:Sn) := rfl
end VasiuICM
