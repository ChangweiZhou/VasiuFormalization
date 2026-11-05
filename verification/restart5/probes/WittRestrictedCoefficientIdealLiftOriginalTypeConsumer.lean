import RequestProject.Reuse.WittRestrictedCoefficientIdealLift
set_option pp.universes true
noncomputable section
namespace WittRestrictedCoefficientIdealLiftConsumer
open VasiuICM
universe uA uB
variable (p : ℕ) [Fact p.Prime] (A : Type uA) (B : Type uB)
  [CommRing A] [CommRing B] (f : A →+* B) (J : Ideal A) (K : Ideal B)
  (hmap : Ideal.map f J ≤ K)
def consume_wittRestrictedCoefficientIdealMap :
    wittRestrictedIdeal p A J →ₛₗ[WittVector.map (p := p) f] wittRestrictedIdeal p B K :=
  VasiuICM.wittRestrictedCoefficientIdealMap p A B f J K hmap

def consume_wittRestrictedCoefficientIdealMap_coe (z : wittRestrictedIdeal p A J) :
    (wittRestrictedCoefficientIdealMap p A B f J K hmap z : WittVector p B) = WittVector.map f z :=
  VasiuICM.wittRestrictedCoefficientIdealMap_coe p A B f J K hmap z

def consume_wittRestrictedCoefficientIdealMap_coeff (z : wittRestrictedIdeal p A J) (i : ℕ) :
    (wittRestrictedCoefficientIdealMap p A B f J K hmap z : WittVector p B).coeff i = f ((z : WittVector p A).coeff i) :=
  VasiuICM.wittRestrictedCoefficientIdealMap_coeff p A B f J K hmap z i

def consume_wittRestrictedCoefficientIdealMap_injective (hf : Function.Injective f) :
    Function.Injective (wittRestrictedCoefficientIdealMap p A B f J K hmap) :=
  VasiuICM.wittRestrictedCoefficientIdealMap_injective p A B f J K hmap hf

def consume_wittRestrictedCoefficient_lift_finite_tail (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y)
    (w : WittVector p B) (hw : ∀ i, w.coeff i ∈ K)
    (M : ℕ) (ht : ∀ i ≥ M, w.coeff i = 0) :
    ∃ u : WittVector p A, u ∈ wittRestrictedIdeal p A J ∧
      (∀ i ≥ M, u.coeff i = 0) ∧ WittVector.map f u = w :=
  VasiuICM.wittRestrictedCoefficient_lift_finite_tail p A B f J K hlift w hw M ht

def consume_wittRestrictedCoefficient_lift_zero_head_finite_tail (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y)
    (w : WittVector p B) (hw : ∀ n, w.coeff n ∈ K)
    (M : ℕ) (ht : ∀ n ≥ M, w.coeff n = 0) (hzero : w.coeff 0 = 0) :
    ∃ u : WittVector p A, u ∈ wittRestrictedIdeal p A J ∧
      (∀ n ≥ M, u.coeff n = 0) ∧ u.coeff 0 = 0 ∧ WittVector.map f u = w :=
  VasiuICM.wittRestrictedCoefficient_lift_zero_head_finite_tail p A B f J K hlift w hw M ht hzero

def consume_wittRestrictedCoefficientIdealMap_surjective (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y) (n : ℕ) (hn : K^n = ⊥) :
    Function.Surjective (wittRestrictedCoefficientIdealMap p A B f J K hmap) :=
  VasiuICM.wittRestrictedCoefficientIdealMap_surjective p A B f J K hmap hlift n hn

def consume_wittRestrictedCoefficientIdealMap_zero_head_surjective (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y) (n : ℕ) (hn : K^n = ⊥)
    (w : wittRestrictedIdeal p B K) (hw : (w : WittVector p B).coeff 0 = 0) :
    ∃ u : wittRestrictedIdeal p A J, (u : WittVector p A).coeff 0 = 0 ∧
      wittRestrictedCoefficientIdealMap p A B f J K hmap u = w :=
  VasiuICM.wittRestrictedCoefficientIdealMap_zero_head_surjective p A B f J K hmap hlift n hn w hw

end WittRestrictedCoefficientIdealLiftConsumer
