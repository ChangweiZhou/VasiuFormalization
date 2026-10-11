import RequestProject.Vasiu.IdentityPrincipalPartsSectionKernel

/-! # The literal overlap function of two positive-divisor lifts

Two actual lifts with the same principal part differ by a unique original
regular function on their common open. This is the actual Cech difference
used in the global lifting problem.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem identityPrincipalParts_unique_lift_difference
    (n : ℕ) (U : A.carrier.Opens)
    (x y : Γ(A.identityDivisorModule n, U))
    (hxy : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U x =
      Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U y) :
    ∃! a : Γ(A.carrier, U), Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U a = x - y := by
  have hz : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨a, ha⟩ := A.identityPrincipalPartsProjection_section_kernel n U (x - y) hz
  exact ⟨a, ha, fun b hb => A.unitToIdentityDivisor_app_injective n U (hb.trans ha.symm)⟩

theorem identityPrincipalParts_overlap_function
    (n : ℕ) (U V : A.carrier.Opens)
    (x : Γ(A.identityDivisorModule n, U)) (y : Γ(A.identityDivisorModule n, V))
    (hxy : (A.identityPrincipalPartsModule n).presheaf.map (homOfLE inf_le_left).op
        (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U x) =
      (A.identityPrincipalPartsModule n).presheaf.map (homOfLE inf_le_right).op
        (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) V y)) :
    ∃! a : Γ(A.carrier, U ⊓ V),
      Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) (U ⊓ V) a =
        (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_left).op x -
          (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_right).op y := by
  apply A.identityPrincipalParts_unique_lift_difference
  have hx := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf (A.identityPrincipalPartsProjection n)).naturality
      (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op) x
  have hy := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf (A.identityPrincipalPartsProjection n)).naturality
      (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op) y
  exact hx.trans (hxy.trans hy.symm)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_unique_lift_difference
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_overlap_function
