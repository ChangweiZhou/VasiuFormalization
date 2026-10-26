import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Ring

/-! Localization of an annihilator for a genuinely finitely generated ideal.
Denominators may be zero divisors; no localization injectivity is assumed. -/
noncomputable section
namespace VasiuICM

theorem finite_common_annihilation_denominator
    {R : Type*} [CommRing R] (M : Submonoid R) (a : R) (s : Finset R)
    (h : ∀ x ∈ s, ∃ m : M, (m : R)*(x*a) = 0) :
    ∃ m : M, ∀ x ∈ s, ((m : R)*a)*x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨1,?_⟩
      intro x hx
      simp at hx
  | @insert x s hx ih =>
      obtain ⟨m,hm⟩ := h x (Finset.mem_insert_self _ _)
      obtain ⟨n,hn⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      refine ⟨m*n,?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with hy | hy
      · subst y
        change (((m:R)*(n:R))*a)*x=0
        calc
          (((m:R)*(n:R))*a)*x = (n:R)*((m:R)*(x*a)) := by ring
          _ = 0 := by rw [hm,mul_zero]
      · change (((m:R)*(n:R))*a)*y=0
        calc
          (((m:R)*(n:R))*a)*y = (m:R)*(((n:R)*a)*y) := by ring
          _ = 0 := by rw [hn y hy,mul_zero]

theorem finiteIdeal_annihilator_localization
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (I : Ideal R) (hI : I.FG) :
    I.annihilator.map (algebraMap R S) =
      (I.map (algebraMap R S)).annihilator := by
  apply le_antisymm
  · apply Submodule.le_annihilator_iff.mpr
    change I.annihilator.map (algebraMap R S) * I.map (algebraMap R S) = ⊥
    rw [← Ideal.map_mul,Submodule.annihilator_mul,Ideal.map_bot]
  · intro z hz
    obtain ⟨a,d,rfl⟩ := IsLocalization.exists_mk'_eq M z
    obtain ⟨s,hs⟩ := hI
    have hden : ∀ x ∈ s, ∃ m : M, (m:R)*(x*a)=0 := by
      intro x hx
      have hxI : x ∈ I := by
        rw [← hs]
        exact Submodule.subset_span hx
      have hxmap := Ideal.mem_map_of_mem (algebraMap R S) hxI
      have hzero := Submodule.mem_annihilator.mp hz (algebraMap R S x) hxmap
      change IsLocalization.mk' S a d * algebraMap R S x = 0 at hzero
      have hmk : IsLocalization.mk' S (x*a) d = 0 := by
        rw [← IsLocalization.mul_mk'_eq_mk'_of_mul]
        exact (mul_comm _ _).trans hzero
      exact (IsLocalization.mk'_eq_zero_iff (M := M) (S := S) (x*a) d).mp hmk
    obtain ⟨m,hm⟩ := finite_common_annihilation_denominator M a s hden
    apply (IsLocalization.mk'_mem_map_algebraMap_iff M S I.annihilator a d).mpr
    refine ⟨m,m.property,?_⟩
    rw [← hs]
    apply (Submodule.mem_annihilator_span (s : Set R) ((m:R)*a)).mpr
    rintro ⟨x,hx⟩
    exact hm x hx

end VasiuICM
#print axioms VasiuICM.finiteIdeal_annihilator_localization

