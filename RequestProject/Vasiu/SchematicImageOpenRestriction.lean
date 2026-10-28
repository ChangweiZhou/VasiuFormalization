import RequestProject.Vasiu.SchematicImageDominance

/-! Genuine schematic dominance on EVERY target-open restriction of the
actual schematic-image map. Open base change is flat; reducedness is not
used and no arbitrary dense map is substituted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]

theorem schematicImage_openRestriction_isSchemeTheoreticallyDominant
    (V : f.image.Opens) : IsSchemeTheoreticallyDominant (f.toImage ∣_ V) := by
  letI : IsSchemeTheoreticallyDominant f.toImage :=
    schematicImage_isSchemeTheoreticallyDominant f
  exact IsSchemeTheoreticallyDominant.of_isPullback
    (isPullback_morphismRestrict f.toImage V).flip

theorem schematicImage_openRestriction_ker_eq_bot (V : f.image.Opens) :
    (f.toImage ∣_ V).ker = ⊥ := by
  letI := schematicImage_openRestriction_isSchemeTheoreticallyDominant f V
  exact (f.toImage ∣_ V).ker_eq_bot

end VasiuICM
#print axioms VasiuICM.schematicImage_openRestriction_isSchemeTheoreticallyDominant
