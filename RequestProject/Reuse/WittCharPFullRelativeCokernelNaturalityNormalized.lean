import RequestProject.Reuse.WittCharPFullRelativeCokernelNaturality
import RequestProject.Reuse.WittCharPFullCompatibleRelativeNormalized
import RequestProject.Reuse.WittCharPCompatibleRelativeNormalized
noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uC uK uL uM uP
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
  (q : B →+* C) (v : l →+* m) (hqv : ρC.comp q = v.comp ρB)
  (a : B →+* A) (r : l →+* k) (har : ρA.comp a = r.comp ρB)
  (b : C →+* A) (s : m →+* k) (hbs : ρA.comp b = s.comp ρC)
  (hba : b.comp q = a)

variable (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)

variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]

variable
  [Module.Finite (wittCharPRestrictedSubring p A k ρA hA N hN) P] [Module.Projective (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρA hA N hN)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρA hA N hN) (Set.range D) = ⊤)

variable (f' : A →+* C) (t' : k →+* m) (hft' : ρC.comp f' = t'.comp ρA)
  (hff : q.comp f = f') (htt : v.comp t = t')
include hB hC hM hL hqv har hbs hft hba hact hD hff htt in
theorem wittCharPFullRelativeCokernelEquiv_natural_normalized :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  let GX := wittCharPRelativeCokernel p A k B l ρA hA ρB hB N M hN hM f t hft A k ρA hA N hN a r har P Q hIP D F hact hD hproj;
  let GXF := wittCharPFullRelativeCokernel p A k B l ρA hA ρB hB N M hN hM f t hft A k ρA hA N hN a r har P Q hIP D F hact hD hproj;
  let GY := wittCharPRelativeCokernel p A k C m ρA hA ρC hC N L hN hL f' t' hft' A k ρA hA N hN b s hbs P Q hIP D F hact hD hproj;
  let GYF := wittCharPFullRelativeCokernel p A k C m ρA hA ρC hC N L hN hL f' t' hft' A k ρA hA N hN b s hbs P Q hIP D F hact hD hproj;
  let E1 : GX → GXF := (wittCharPFullRelativeCokernelEquiv p A k B l ρA hA ρB hB N M hN hM f t hft A k ρA hA N hN a r har P Q hIP D F hact hD hproj);
  let E2 : GY → GYF := (wittCharPFullRelativeCokernelEquiv p A k C m ρA hA ρC hC N L hN hL f' t' hft' A k ρA hA N hN b s hbs P Q hIP D F hact hD hproj);
  let map1 : GX → GY := (wittCharPCompatibleRelativeCokernelMapNormalized p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P f' t' hft' hff htt Q hIP D F hact hD hproj);
  let map2 : GXF → GYF := (wittCharPFullCompatibleRelativeCokernelMapNormalized p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P Q hIP D F hact hD f' t' hft' hff htt hproj);
  ∀ z : GX, E2 (map1 z) = map2 (E1 z) := by
  subst f'
  subst t'
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  intro hproj
  exact wittCharPFullRelativeCokernelEquiv_natural p A k B l C m ρA hA ρB hB ρC hC N M L hN hM hL q v hqv a r har b s hbs hba f t hft P Q hIP D F hact hD hproj
end VasiuICM
