import Mathlib.RingTheory.Kaehler.Basic

/-! Functoriality of the native differential map along an actual scalar tower. -/
noncomputable section
namespace VasiuICM
variable (K A B C : Type*) [CommRing K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C]
  [Algebra A B] [Algebra B C] [Algebra A C]
  [IsScalarTower K A B] [IsScalarTower K A C]
  [IsScalarTower K B C] [IsScalarTower A B C]

theorem kaehlerMap_comp (ω : Ω[A⁄K]) :
    KaehlerDifferential.map K K B C (KaehlerDifferential.map K K A B ω) =
      KaehlerDifferential.map K K A C ω := by
  have h : ((KaehlerDifferential.map K K B C).restrictScalars A).comp
      (KaehlerDifferential.map K K A B) = KaehlerDifferential.map K K A C := by
    apply (KaehlerDifferential.linearMapEquivDerivation K A (M := Ω[C⁄K])).injective
    ext a
    simp only [KaehlerDifferential.linearMapEquivDerivation_apply_apply,
      LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      KaehlerDifferential.map_D, IsScalarTower.algebraMap_apply A B C]
  exact LinearMap.congr_fun h ω

end VasiuICM
#print axioms VasiuICM.kaehlerMap_comp
