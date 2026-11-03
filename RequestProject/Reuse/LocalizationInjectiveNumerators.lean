import Mathlib.RingTheory.Localization.Defs

noncomputable section
namespace VasiuICM
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable (M : Submonoid A) [Algebra A B] [IsLocalization M B]

include M in
theorem localizationMap_injective_of_numerators (f : B →+* C)
    (hf : Function.Injective (f.comp (algebraMap A B))) : Function.Injective f := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq M f).mpr
  intro x y
  exact ⟨congrArg f, fun h => congrArg (algebraMap A B) (hf h)⟩
end VasiuICM
#print axioms VasiuICM.localizationMap_injective_of_numerators
