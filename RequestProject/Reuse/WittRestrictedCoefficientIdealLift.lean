import RequestProject.Reuse.WittNilpotentRelativeIdealQuotient
noncomputable section
namespace VasiuICM
universe uA uB
variable (p : ℕ) [Fact p.Prime] (A : Type uA) (B : Type uB)
  [CommRing A] [CommRing B] (f : A →+* B) (J : Ideal A) (K : Ideal B)
  (hmap : Ideal.map f J ≤ K)

def wittRestrictedCoefficientIdealMap :
    wittRestrictedIdeal p A J →ₛₗ[WittVector.map (p := p) f] wittRestrictedIdeal p B K where
  toFun z := ⟨WittVector.map f z, wittRestrictedIdeal_map p A B f J K hmap z z.property⟩
  map_add' x y := Subtype.ext (map_add (WittVector.map f) (x : WittVector p A) (y : WittVector p A))
  map_smul' a z := Subtype.ext (map_mul (WittVector.map f) a (z : WittVector p A))

theorem wittRestrictedCoefficientIdealMap_coe (z : wittRestrictedIdeal p A J) :
    (wittRestrictedCoefficientIdealMap p A B f J K hmap z : WittVector p B) = WittVector.map f z := rfl

theorem wittRestrictedCoefficientIdealMap_coeff (z : wittRestrictedIdeal p A J) (i : ℕ) :
    (wittRestrictedCoefficientIdealMap p A B f J K hmap z : WittVector p B).coeff i = f ((z : WittVector p A).coeff i) := rfl

theorem wittRestrictedCoefficientIdealMap_injective (hf : Function.Injective f) :
    Function.Injective (wittRestrictedCoefficientIdealMap p A B f J K hmap) := by
  intro x y hxy
  apply Subtype.ext
  apply WittVector.ext
  intro i
  apply hf
  exact congrArg (fun z : wittRestrictedIdeal p B K => (z : WittVector p B).coeff i) hxy

theorem wittRestrictedCoefficient_lift_finite_tail (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y)
    (w : WittVector p B) (hw : ∀ i, w.coeff i ∈ K)
    (M : ℕ) (ht : ∀ i ≥ M, w.coeff i = 0) :
    ∃ u : WittVector p A, u ∈ wittRestrictedIdeal p A J ∧
      (∀ i ≥ M, u.coeff i = 0) ∧ WittVector.map f u = w := by
  classical
  have hl (i : ℕ) : ∃ a : A, a ∈ J ∧ f a = w.coeff i := hlift _ (hw i)
  choose g hg he using hl
  let u : WittVector p A := WittVector.mk p (fun i => if i < M then g i else 0)
  have hc : ∀ i, u.coeff i ∈ J := by
    intro i
    change (if i < M then g i else 0) ∈ J
    split_ifs
    · exact hg i
    · exact J.zero_mem
  have hu : ∀ i ≥ M, u.coeff i = 0 := by
    intro i hi
    change (if i < M then g i else 0) = 0
    simp [Nat.not_lt_of_ge hi]
  refine ⟨u, wittRestrictedIdeal_mem_of_finite_support p A J u hc ⟨M, hu⟩, hu, ?_⟩
  apply WittVector.ext
  intro i
  change f (if i < M then g i else 0) = w.coeff i
  by_cases hi : i < M
  · rw [if_pos hi, he]
  · rw [if_neg hi, map_zero, ht i (Nat.le_of_not_gt hi)]

theorem wittRestrictedCoefficient_lift_zero_head_finite_tail (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y)
    (w : WittVector p B) (hw : ∀ n, w.coeff n ∈ K)
    (M : ℕ) (ht : ∀ n ≥ M, w.coeff n = 0) (hzero : w.coeff 0 = 0) :
    ∃ u : WittVector p A, u ∈ wittRestrictedIdeal p A J ∧
      (∀ n ≥ M, u.coeff n = 0) ∧ u.coeff 0 = 0 ∧ WittVector.map f u = w := by
  classical
  have hl (n : ℕ) : ∃ a : A, a ∈ J ∧ f a = w.coeff n :=
    hlift _ (hw n)
  choose g hg he using hl
  let u : WittVector p A := WittVector.mk p (fun n => if n = 0 then 0 else if n < M then g n else 0)
  have hc : ∀ n, u.coeff n ∈ J := by
    intro n
    change (if n = 0 then 0 else if n < M then g n else 0) ∈ J
    split_ifs
    · exact J.zero_mem
    · exact hg n
    · exact J.zero_mem
  have hu : ∀ n ≥ M, u.coeff n = 0 := by
    intro n hn
    change (if n = 0 then 0 else if n < M then g n else 0) = 0
    simp [Nat.not_lt_of_ge hn]
  refine ⟨u, wittRestrictedIdeal_mem_of_finite_support p A J u hc ⟨M, hu⟩, hu, ?_, ?_⟩
  · change (if (0 : ℕ) = 0 then (0 : A) else if 0 < M then g 0 else 0) = 0
    simp
  · apply WittVector.ext
    intro n
    change f (if n = 0 then 0 else if n < M then g n else 0) = w.coeff n
    by_cases h0 : n = 0
    · subst n
      simp [hzero]
    · rw [if_neg h0]
      by_cases hn : n < M
      · rw [if_pos hn, he]
      · rw [if_neg hn, map_zero, ht n (Nat.le_of_not_gt hn)]

theorem wittRestrictedCoefficientIdealMap_surjective (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y) (n : ℕ) (hn : K^n = ⊥) :
    Function.Surjective (wittRestrictedCoefficientIdealMap p A B f J K hmap) := by
  intro w
  obtain ⟨M, hM⟩ := wittRestrictedIdeal_nilpotent_finite_support p B K n hn w w.property
  obtain ⟨u, hu, _ht, he⟩ := wittRestrictedCoefficient_lift_finite_tail p A B f J K hlift w w.property.1 M hM
  exact ⟨⟨u, hu⟩, Subtype.ext he⟩

theorem wittRestrictedCoefficientIdealMap_zero_head_surjective (hlift : ∀ y : B, y ∈ K → ∃ x : A, x ∈ J ∧ f x = y) (n : ℕ) (hn : K^n = ⊥)
    (w : wittRestrictedIdeal p B K) (hw : (w : WittVector p B).coeff 0 = 0) :
    ∃ u : wittRestrictedIdeal p A J, (u : WittVector p A).coeff 0 = 0 ∧
      wittRestrictedCoefficientIdealMap p A B f J K hmap u = w := by
  obtain ⟨M, hM⟩ := wittRestrictedIdeal_nilpotent_finite_support p B K n hn w w.property
  obtain ⟨u, hu, _ht, hzero, he⟩ :=
    wittRestrictedCoefficient_lift_zero_head_finite_tail p A B f J K hlift w w.property.1 M hM hw
  exact ⟨⟨u, hu⟩, hzero, Subtype.ext he⟩
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittRestrictedCoefficientIdealMap
#print axioms VasiuICM.wittRestrictedCoefficientIdealMap
#check @VasiuICM.wittRestrictedCoefficientIdealMap_coe
#print axioms VasiuICM.wittRestrictedCoefficientIdealMap_coe
#check @VasiuICM.wittRestrictedCoefficientIdealMap_coeff
#print axioms VasiuICM.wittRestrictedCoefficientIdealMap_coeff
#check @VasiuICM.wittRestrictedCoefficientIdealMap_injective
#print axioms VasiuICM.wittRestrictedCoefficientIdealMap_injective
#check @VasiuICM.wittRestrictedCoefficient_lift_finite_tail
#print axioms VasiuICM.wittRestrictedCoefficient_lift_finite_tail
#check @VasiuICM.wittRestrictedCoefficient_lift_zero_head_finite_tail
#print axioms VasiuICM.wittRestrictedCoefficient_lift_zero_head_finite_tail
#check @VasiuICM.wittRestrictedCoefficientIdealMap_surjective
#print axioms VasiuICM.wittRestrictedCoefficientIdealMap_surjective
#check @VasiuICM.wittRestrictedCoefficientIdealMap_zero_head_surjective
#print axioms VasiuICM.wittRestrictedCoefficientIdealMap_zero_head_surjective
