import RequestProject.Vasiu.IdentityPrincipalPartsDerivedObstruction
import RequestProject.Vasiu.IdentityPrincipalPartsCechLifting

/-! # The literal Cech difference detects the actual derived obstruction

For an actual two-open cover and actual local lifts, vanishing of the
constructed Ext connecting class is equivalent to their difference being
a literal coboundary of original regular functions.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem identityPrincipalPartsDerivedObstruction_eq_zero_iff_cech
    (n : ℕ) (U V : A.carrier.Opens) (hcover : ⊤ ≤ U ⊔ V)
    (z : Γ(A.identityPrincipalPartsModule n, ⊤))
    (x : Γ(A.identityDivisorModule n, U)) (y : Γ(A.identityDivisorModule n, V))
    (hx : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U x =
      (A.identityPrincipalPartsModule n).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op z)
    (hy : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) V y =
      (A.identityPrincipalPartsModule n).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op z) :
    A.identityPrincipalPartsDerivedObstruction n z = 0 ↔
    ∃ (a : Γ(A.carrier, U)) (b : Γ(A.carrier, V)),
      (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_left).op x -
        (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_right).op y =
      Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) (U ⊓ V)
        (A.carrier.presheaf.map (homOfLE inf_le_left).op a -
          A.carrier.presheaf.map (homOfLE inf_le_right).op b) :=
  (A.identityPrincipalPartsDerivedObstruction_eq_zero_iff n z).trans
    (A.identityPrincipalParts_lift_iff_cech_coboundary n ⊤ U V le_top le_top hcover z x y hx hy)

end VasiuICM.AbelianSchemeCore

