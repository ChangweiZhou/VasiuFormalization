import RequestProject.Reuse.WittFiniteTargetFrobeniusVerschiebung

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local instance finiteOperatorsLocal : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
local notation "m" => IsLocalRing.maximalIdeal Q
variable (n : ℕ) (hn : 1≤n)
local notation "A" => Q ⧸ m^n
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn

def wittFiniteTargetFrobenius : B →+* B :=
  ((WittVector.frobenius (p:=p) (R:=A)).comp (wittFiniteTargetRestrictedSubring p k n hn).subtype).codRestrict B
    (fun w => wittFiniteTargetRestrictedSubring_frobenius_mem p k n hn w w.property)

theorem wittFiniteTargetFrobenius_coe (w : B) :
    (wittFiniteTargetFrobenius p k n hn w : WittVector p A) = WittVector.frobenius (w : WittVector p A) := rfl

def wittFiniteTargetVerschiebung (hp : 3≤p) : B →+ B where
  toFun w := ⟨WittVector.verschiebung (w : WittVector p A),
    wittFiniteTargetRestrictedSubring_verschiebung_mem p k hp n hn w w.property⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_add' a b := by apply Subtype.ext; exact map_add _ _ _

theorem wittFiniteTargetVerschiebung_coe (hp : 3≤p) (w : B) :
    (wittFiniteTargetVerschiebung p k n hn hp w : WittVector p A) = WittVector.verschiebung (w : WittVector p A) := rfl

theorem wittFiniteTarget_frobenius_verschiebung (hp : 3≤p) (w : B) :
    wittFiniteTargetFrobenius p k n hn (wittFiniteTargetVerschiebung p k n hn hp w) = w*p := by
  apply Subtype.ext
  exact WittVector.frobenius_verschiebung (w : WittVector p A)
end VasiuICM
