import RequestProject.Reuse.IdealPowerResidueMap
import Mathlib.RingTheory.WittVector.Basic

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A k : Type*) [CommRing A] [CommRing k]

def wittIdealPowerSection (m : Ideal A) (s : WittVector p k →+* WittVector p A) (n : ℕ) :
    WittVector p k →+* WittVector p (A ⧸ m^n) :=
  (WittVector.map (Ideal.Quotient.mk (m^n))).comp s

theorem wittIdealPowerSection_coeff (m : Ideal A) (s : WittVector p k →+* WittVector p A)
    (n : ℕ) (a : WittVector p k) (i : ℕ) :
    (wittIdealPowerSection p A k m s n a).coeff i =
      Ideal.Quotient.mk (m^n) ((s a).coeff i) := rfl

theorem wittIdealPowerSection_splitting (m : Ideal A) (ρ : A →+* k)
    (hm : RingHom.ker ρ = m) (s : WittVector p k →+* WittVector p A)
    (hs : (WittVector.map ρ).comp s = RingHom.id (WittVector p k)) (n : ℕ) (hn : 1≤n) :
    (WittVector.map (idealPowerResidueMap A k m ρ hm n hn)).comp
      (wittIdealPowerSection p A k m s n) = RingHom.id (WittVector p k) := by
  apply RingHom.ext
  intro a
  apply WittVector.ext
  intro i
  have h := congrArg (fun w : WittVector p k => w.coeff i) (RingHom.congr_fun hs a)
  simpa only [RingHom.comp_apply,RingHom.id_apply,WittVector.map_coeff,
    wittIdealPowerSection_coeff,idealPowerResidueMap_mk] using h
end VasiuICM
