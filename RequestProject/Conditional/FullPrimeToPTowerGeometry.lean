import RequestProject.Conditional.LevelProjectionProEtale

/-!
# Full-model geometry from a finite quotient comparison

These unbundled lemmas apply before constructing a full canonical-model
record. Flatness follows from the actual smooth quotient tower. Surjectivity
follows from one surjective finite model identified with a sufficiently small
quotient. No extension property or generic comparison is used.
-/

noncomputable section
namespace VasiuICM.FiniteLevel
open AlgebraicGeometry CategoryTheory

universe u
variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {S M : Scheme.{u}} {f : M ⟶ S} {ρ : HeckeAction Γ f}
  (D : FiniteLevelSystem ρ) {H₀ H : CompactOpenSubgroup Γ}
  (hD : IsSmoothLevelTower D H₀) (hlim : IsLimitOfLevels D)

include hD hlim

/-- The full model is flat because it is a flat inverse-limit projection
followed by the smooth structure morphism of the base quotient. -/
theorem fullModel_flat_of_levelTower : Flat f := by
  rw [← (D H₀).proj_structMor]
  letI : Flat (D H₀).proj := flat_proj D hD hlim
  letI : Smooth (D H₀).structMor := hD.smooth le_rfl
  infer_instance

/-- A finite quotient comparison proves surjectivity of the full model.
The full-model surjectivity field is not an input to this argument. -/
theorem fullModel_surjective_of_quotient_iso
    (hH : H.toSubgroup ≤ H₀.toSubgroup)
    {Q : Scheme.{u}} (q : Q ⟶ S) (e : (D H).Q ≅ Q)
    (he : e.hom ≫ q = (D H).structMor) (hq : Surjective q) :
    Surjective f := by
  letI : Surjective q := hq
  letI : Surjective (D H).structMor := by
    rw [← he]
    infer_instance
  letI : Surjective (D H).proj := surjective_proj_of_le D hD hlim hH
  rw [← (D H).proj_structMor]
  infer_instance

end VasiuICM.FiniteLevel
