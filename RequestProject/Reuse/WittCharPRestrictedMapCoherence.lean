import RequestProject.Reuse.WittCharPRestrictedDividedNaturality

noncomputable section
namespace VasiuICM
universe uA uB uC uK uL uM
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (B : Type uB) [CommRing B] [CharP B p]
  (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
  (C : Type uC) [CommRing C] [CharP C p]
  (m : Type uM) [Field m] [CharP m p] [PerfectRing m p]
  (ρA : A →+* k) (hA : Function.Surjective ρA)
  (ρB : B →+* l) (hB : Function.Surjective ρB)
  (ρC : C →+* m) (hC : Function.Surjective ρC)
  (N M L : ℕ) (hN : (RingHom.ker ρA)^N = ⊥)
  (hM : (RingHom.ker ρB)^M = ⊥) (hL : (RingHom.ker ρC)^L = ⊥)
  (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)
  (g : B →+* C) (s : l →+* m) (hgs : ρC.comp g = s.comp ρB)

include hft hgs in
/-- Residue squares compose by the original ring maps. -/
theorem wittTestResidueSquare_comp : ρC.comp (g.comp f) = (s.comp t).comp ρA := by
  ext a
  change ρC (g (f a)) = s (t (ρA a))
  exact (DFunLike.congr_fun hgs (f a)).trans (congrArg s (DFunLike.congr_fun hft a))

/-- Identity on the actual restricted Witt ring. -/
theorem wittCharPRestrictedMap_id :
    wittCharPRestrictedMap p A k A k ρA hA ρA hA N N hN hN
      (RingHom.id A) (RingHom.id k) (by ext; rfl) =
      RingHom.id (wittCharPRestrictedSubring p A k ρA hA N hN) := by
  apply RingHom.ext
  intro w
  apply Subtype.ext
  apply WittVector.ext
  intro i
  rfl

/-- Composition on the actual restricted Witt rings, with no supplied map equality. -/
theorem wittCharPRestrictedMap_comp :
    (wittCharPRestrictedMap p B l C m ρB hB ρC hC M L hM hL g s hgs).comp
      (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) =
    wittCharPRestrictedMap p A k C m ρA hA ρC hC N L hN hL
      (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l C m ρA ρB ρC f t hft g s hgs) := by
  apply RingHom.ext
  intro w
  apply Subtype.ext
  apply WittVector.ext
  intro i
  rfl

end VasiuICM
