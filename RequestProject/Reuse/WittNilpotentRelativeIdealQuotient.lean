import RequestProject.Reuse.WittRestrictedFiniteTailLift
import RequestProject.Reuse.WittRestrictedIdealMap
import RequestProject.Reuse.WittRelativeMapKernel

noncomputable section
namespace VasiuICM
universe uA uB
variable (p : ℕ) [Fact p.Prime] (A : Type uA) (B : Type uB)
  [CommRing A] [CommRing B] (f : A →+* B) (J : Ideal A)

/-- The actual Witt map on restricted relative ideals, with its native semilinearity. -/
def wittRestrictedRelativeIdealMap :
    wittRestrictedIdeal p A J →ₛₗ[WittVector.map (p := p) f]
      wittRestrictedIdeal p B (Ideal.map f J) where
  toFun z := ⟨WittVector.map f z,
    wittRestrictedIdeal_map p A B f J (Ideal.map f J) le_rfl z z.property⟩
  map_add' x y := Subtype.ext (map_add (WittVector.map f) (x : WittVector p A) (y : WittVector p A))
  map_smul' a z := Subtype.ext (map_mul (WittVector.map f) a (z : WittVector p A))

theorem wittRestrictedRelativeIdealMap_coe (z : wittRestrictedIdeal p A J) :
    (wittRestrictedRelativeIdealMap p A B f J z : WittVector p B) = WittVector.map f z := rfl

/-- Target nilpotence suffices for surjectivity; a ring section is not assumed. -/
theorem wittRestrictedRelativeIdealMap_surjective (hf : Function.Surjective f)
    (n : ℕ) (hn : (Ideal.map f J)^n = ⊥) :
    Function.Surjective (wittRestrictedRelativeIdealMap p A B f J) := by
  intro w
  obtain ⟨u, hu, he⟩ := wittRestrictedIdeal_lift_finite_tail p A B f hf J w w.property.1
    (wittRestrictedIdeal_nilpotent_finite_support p B (Ideal.map f J) n hn w w.property)
  exact ⟨⟨u, hu⟩, Subtype.ext he⟩

/-- A zero-head finite-support vector lifts with exactly the same support bound. -/
theorem wittRestrictedRelative_lift_zero_head_finite_tail (hf : Function.Surjective f)
    (w : WittVector p B) (hw : ∀ n, w.coeff n ∈ Ideal.map f J)
    (M : ℕ) (ht : ∀ n ≥ M, w.coeff n = 0) (hzero : w.coeff 0 = 0) :
    ∃ u : WittVector p A, u ∈ wittRestrictedIdeal p A J ∧
      (∀ n ≥ M, u.coeff n = 0) ∧ u.coeff 0 = 0 ∧ WittVector.map f u = w := by
  classical
  have hl (n : ℕ) : ∃ a : A, a ∈ J ∧ f a = w.coeff n :=
    (Ideal.mem_map_iff_of_surjective f hf).mp (hw n)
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

/-- Surjectivity also holds on the actual zero-head intersection. -/
theorem wittRestrictedRelativeIdealMap_zero_head_surjective (hf : Function.Surjective f)
    (n : ℕ) (hn : (Ideal.map f J)^n = ⊥)
    (w : wittRestrictedIdeal p B (Ideal.map f J)) (hw : (w : WittVector p B).coeff 0 = 0) :
    ∃ u : wittRestrictedIdeal p A J, (u : WittVector p A).coeff 0 = 0 ∧
      wittRestrictedRelativeIdealMap p A B f J u = w := by
  obtain ⟨M, hM⟩ := wittRestrictedIdeal_nilpotent_finite_support p B (Ideal.map f J) n hn w w.property
  obtain ⟨u, hu, _ht, hzero, he⟩ :=
    wittRestrictedRelative_lift_zero_head_finite_tail p A B f J hf w w.property.1 M hM hw
  exact ⟨⟨u, hu⟩, hzero, Subtype.ext he⟩

/-- Exact kernel coefficients, before any nilpotence assumption. -/
theorem wittRestrictedRelativeIdealMap_kernel_coeff_iff (z : wittRestrictedIdeal p A J) :
    wittRestrictedRelativeIdealMap p A B f J z = 0 ↔
      ∀ n, (z : WittVector p A).coeff n ∈ RingHom.ker f := by
  constructor
  · intro hz
    apply (WittVector.map_eq_zero_iff f).mp
    exact congrArg (fun w : wittRestrictedIdeal p B (Ideal.map f J) => (w : WittVector p B)) hz
  · intro hz
    apply Subtype.ext
    exact (WittVector.map_eq_zero_iff f).mpr hz

/-- In a nilpotent source ideal, the kernel is precisely the restricted kernel ideal. -/
theorem wittRestrictedRelativeIdealMap_kernel_restricted_iff (n : ℕ) (hn : J^n = ⊥)
    (z : wittRestrictedIdeal p A J) :
    wittRestrictedRelativeIdealMap p A B f J z = 0 ↔
      (z : WittVector p A) ∈ wittRestrictedIdeal p A (RingHom.ker f) := by
  constructor
  · intro hz
    exact wittRestrictedIdeal_mem_of_finite_support p A (RingHom.ker f) z
      ((wittRestrictedRelativeIdealMap_kernel_coeff_iff p A B f J z).mp hz)
      (wittRestrictedIdeal_nilpotent_finite_support p A J n hn z z.property)
  · intro hz
    exact (wittRestrictedRelativeIdealMap_kernel_coeff_iff p A B f J z).mpr hz.1

end VasiuICM

set_option pp.universes true
#check @VasiuICM.wittRestrictedRelativeIdealMap
#print axioms VasiuICM.wittRestrictedRelativeIdealMap
#check @VasiuICM.wittRestrictedRelativeIdealMap_surjective
#print axioms VasiuICM.wittRestrictedRelativeIdealMap_surjective
#check @VasiuICM.wittRestrictedRelative_lift_zero_head_finite_tail
#print axioms VasiuICM.wittRestrictedRelative_lift_zero_head_finite_tail
#check @VasiuICM.wittRestrictedRelativeIdealMap_zero_head_surjective
#print axioms VasiuICM.wittRestrictedRelativeIdealMap_zero_head_surjective
#check @VasiuICM.wittRestrictedRelativeIdealMap_kernel_coeff_iff
#print axioms VasiuICM.wittRestrictedRelativeIdealMap_kernel_coeff_iff
#check @VasiuICM.wittRestrictedRelativeIdealMap_kernel_restricted_iff
#print axioms VasiuICM.wittRestrictedRelativeIdealMap_kernel_restricted_iff
