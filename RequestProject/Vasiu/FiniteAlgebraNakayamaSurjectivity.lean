import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Localization.Away.Basic

/-! Native finite-algebra Nakayama and the actual ring-localization
bridge. No module/ring localized-map identification is assumed. -/
noncomputable section
universe u v w z
open scoped Pointwise
namespace VasiuICM

/-- A single denominator clearing the cokernel forces surjectivity of the
literal induced map between ANY actual away-localization rings. -/
theorem away_algebraMap_surjective_of_smul_top_le_range
    {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
    (r : R) (hr : r • (⊤ : Submodule R B) ≤ LinearMap.range (Algebra.linearMap R B))
    (Rr : Type w) [CommRing Rr] [Algebra R Rr] [IsLocalization.Away r Rr]
    (Br : Type z) [CommRing Br] [Algebra B Br]
    [IsLocalization.Away (algebraMap R B r) Br] :
    Function.Surjective (IsLocalization.Away.map Rr Br (algebraMap R B) r) := by
  apply (IsLocalization.Away.map_surjective_iff Rr Br (algebraMap R B) r).mpr
  intro b
  have hb : r • b ∈ r • (⊤ : Submodule R B) := ⟨b, trivial, rfl⟩
  obtain ⟨a,ha⟩ := hr hb
  refine ⟨a,1,?_⟩
  simpa only [Algebra.linearMap_apply,pow_one,Algebra.smul_def] using! ha

/-- Finite algebra with surjective reduction along J: on one principal
neighborhood of V(J), its actual localized ring map is surjective. -/
theorem exists_sub_one_mem_and_away_algebraMap_surjective
    {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] (J : Ideal R)
    (hJ : (⊤ : Submodule R B) ≤
      LinearMap.range (Algebra.linearMap R B) ⊔ J • (⊤ : Submodule R B)) :
    ∃ r : R, r - 1 ∈ J ∧
      Function.Surjective (Localization.awayMap (algebraMap R B) r) := by
  obtain ⟨r,hrJ,hr⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top (R := R) (M := B)) (le_refl (⊤ : Submodule R B)) hJ
  refine ⟨r,hrJ,?_⟩
  exact away_algebraMap_surjective_of_smul_top_le_range r hr
    (Localization.Away r) (Localization.Away (algebraMap R B r))

/-- Stronger output retaining the actual denominator-clearing fact, so the
first receiver applies directly to coordinate-ring localizations of opens. -/
theorem exists_sub_one_mem_and_algebraMap_cokernel_cleared
    {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] (J : Ideal R)
    (hJ : (⊤ : Submodule R B) ≤
      LinearMap.range (Algebra.linearMap R B) ⊔ J • (⊤ : Submodule R B)) :
    ∃ r : R, r - 1 ∈ J ∧
      r • (⊤ : Submodule R B) ≤ LinearMap.range (Algebra.linearMap R B) :=
  Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.Finite.fg_top (R := R) (M := B)) (le_refl (⊤ : Submodule R B)) hJ

end VasiuICM

#print axioms VasiuICM.away_algebraMap_surjective_of_smul_top_le_range
#print axioms VasiuICM.exists_sub_one_mem_and_away_algebraMap_surjective
#print axioms VasiuICM.exists_sub_one_mem_and_algebraMap_cokernel_cleared
