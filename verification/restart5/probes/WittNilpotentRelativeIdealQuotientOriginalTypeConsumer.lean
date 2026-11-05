import RequestProject.Reuse.WittNilpotentRelativeIdealQuotient

set_option pp.universes true
noncomputable section
namespace WittNilpotentRelativeIdealQuotientOriginalConsumer
open VasiuICM
universe uA uB
variable (p : ℕ) [Fact p.Prime] (A : Type uA) (B : Type uB)
  [CommRing A] [CommRing B] (f : A →+* B) (J : Ideal A)

def consume_wittRestrictedRelativeIdealMap :
    wittRestrictedIdeal p A J →ₛₗ[WittVector.map (p := p) f]
      wittRestrictedIdeal p B (Ideal.map f J) :=
  VasiuICM.wittRestrictedRelativeIdealMap p A B f J

theorem consume_wittRestrictedRelativeIdealMap_coe (z : wittRestrictedIdeal p A J) :
    (wittRestrictedRelativeIdealMap p A B f J z : WittVector p B) = WittVector.map f z :=
  VasiuICM.wittRestrictedRelativeIdealMap_coe p A B f J z

theorem consume_wittRestrictedRelativeIdealMap_surjective (hf : Function.Surjective f)
    (n : ℕ) (hn : (Ideal.map f J)^n = ⊥) :
    Function.Surjective (wittRestrictedRelativeIdealMap p A B f J) :=
  VasiuICM.wittRestrictedRelativeIdealMap_surjective p A B f J hf n hn

theorem consume_wittRestrictedRelative_lift_zero_head_finite_tail (hf : Function.Surjective f)
    (w : WittVector p B) (hw : ∀ n, w.coeff n ∈ Ideal.map f J)
    (M : ℕ) (ht : ∀ n ≥ M, w.coeff n = 0) (hzero : w.coeff 0 = 0) :
    ∃ u : WittVector p A, u ∈ wittRestrictedIdeal p A J ∧
      (∀ n ≥ M, u.coeff n = 0) ∧ u.coeff 0 = 0 ∧ WittVector.map f u = w :=
  VasiuICM.wittRestrictedRelative_lift_zero_head_finite_tail p A B f J hf w hw M ht hzero

theorem consume_wittRestrictedRelativeIdealMap_zero_head_surjective (hf : Function.Surjective f)
    (n : ℕ) (hn : (Ideal.map f J)^n = ⊥)
    (w : wittRestrictedIdeal p B (Ideal.map f J)) (hw : (w : WittVector p B).coeff 0 = 0) :
    ∃ u : wittRestrictedIdeal p A J, (u : WittVector p A).coeff 0 = 0 ∧
      wittRestrictedRelativeIdealMap p A B f J u = w :=
  VasiuICM.wittRestrictedRelativeIdealMap_zero_head_surjective p A B f J hf n hn w hw

theorem consume_wittRestrictedRelativeIdealMap_kernel_coeff_iff (z : wittRestrictedIdeal p A J) :
    wittRestrictedRelativeIdealMap p A B f J z = 0 ↔
      ∀ n, (z : WittVector p A).coeff n ∈ RingHom.ker f :=
  VasiuICM.wittRestrictedRelativeIdealMap_kernel_coeff_iff p A B f J z

theorem consume_wittRestrictedRelativeIdealMap_kernel_restricted_iff (n : ℕ) (hn : J^n = ⊥)
    (z : wittRestrictedIdeal p A J) :
    wittRestrictedRelativeIdealMap p A B f J z = 0 ↔
      (z : WittVector p A) ∈ wittRestrictedIdeal p A (RingHom.ker f) :=
  VasiuICM.wittRestrictedRelativeIdealMap_kernel_restricted_iff p A B f J n hn z

end WittNilpotentRelativeIdealQuotientOriginalConsumer
