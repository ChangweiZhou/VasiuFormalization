import RequestProject.Vasiu.OriginalFinitePrincipalOverlap
import Mathlib.RingTheory.Localization.Basic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual R-algebra transitions of common principal pieces, obtained from
literal original section restrictions. No descended family is supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

/-- The canonical localization equivalence to the actual common section ring,
restricted to the ORIGINAL structural R action (not just an abstract ring iso). -/
def affineAtlasLocalizationEquiv (U : A.carrier.affineOpens)
    (W : A.carrier.Opens) (hWU : W ≤ U.1) (f : Γ(A.carrier,U.1))
    (hef : W = A.carrier.basicOpen f) :
    letI := A.hom.sectionsAlgebra U.1
    letI := A.hom.sectionsAlgebra W
    Localization.Away f ≃ₐ[R] Γ(A.carrier,W) := by
  letI := A.hom.sectionsAlgebra U.1
  letI := A.hom.sectionsAlgebra W
  letI : Algebra Γ(A.carrier,U.1) Γ(A.carrier,W) :=
    (A.carrier.presheaf.map (homOfLE hWU).op).hom.toAlgebra
  letI : IsScalarTower R Γ(A.carrier,U.1) Γ(A.carrier,W) :=
    IsScalarTower.of_algebraMap_eq fun r =>
      (A.affineAtlasRestriction U.1 W hWU).commutes r |>.symm
  letI : IsLocalization.Away f Γ(A.carrier,W) :=
    U.2.isLocalization_of_eq_basicOpen f (homOfLE hWU) hef
  exact (IsLocalization.algEquiv (Submonoid.powers f)
    (Localization.Away f) Γ(A.carrier,W)).restrictScalars R

/-- Exact readback on the actual original restriction map, not a supplied
scalar square. -/
theorem affineAtlasLocalizationEquiv_algebraMap (U : A.carrier.affineOpens)
    (W : A.carrier.Opens) (hWU : W ≤ U.1) (f : Γ(A.carrier,U.1))
    (hef : W = A.carrier.basicOpen f) (a : Γ(A.carrier,U.1)) :
    letI := A.hom.sectionsAlgebra U.1
    letI := A.hom.sectionsAlgebra W
    A.affineAtlasLocalizationEquiv U W hWU f hef
      (algebraMap Γ(A.carrier,U.1) (Localization.Away f) a) =
      A.carrier.presheaf.map (homOfLE hWU).op a := by
  letI := A.hom.sectionsAlgebra U.1
  letI := A.hom.sectionsAlgebra W
  letI : Algebra Γ(A.carrier,U.1) Γ(A.carrier,W) :=
    (A.carrier.presheaf.map (homOfLE hWU).op).hom.toAlgebra
  letI : IsLocalization.Away f Γ(A.carrier,W) :=
    U.2.isLocalization_of_eq_basicOpen f (homOfLE hWU) hef
  exact (IsLocalization.algEquiv (Submonoid.powers f)
    (Localization.Away f) Γ(A.carrier,W)).commutes a

/-- Explicit transition between the two abstract Away rings is obtained via
ONE actual carrier open W. Its R-linearity is genuine structural compatibility. -/
def affineAtlasPrincipalTransition (U V : A.carrier.affineOpens)
    (f : Γ(A.carrier,U.1)) (g : Γ(A.carrier,V.1))
    (heq : A.carrier.basicOpen f = A.carrier.basicOpen g) :
    letI := A.hom.sectionsAlgebra U.1
    letI := A.hom.sectionsAlgebra V.1
    Localization.Away f ≃ₐ[R] Localization.Away g := by
  let W := A.carrier.basicOpen f
  letI := A.hom.sectionsAlgebra U.1
  letI := A.hom.sectionsAlgebra V.1
  letI := A.hom.sectionsAlgebra W
  exact (A.affineAtlasLocalizationEquiv U W (A.carrier.basicOpen_le f) f rfl).trans
    (A.affineAtlasLocalizationEquiv V W
      (heq.le.trans (A.carrier.basicOpen_le g)) g heq).symm

/-- The two transitions meet in the SAME actual section ring. This is the
literal compatibility needed to descend inverse maps and their equations. -/
theorem affineAtlasPrincipalTransition_readback (U V : A.carrier.affineOpens)
    (f : Γ(A.carrier,U.1)) (g : Γ(A.carrier,V.1))
    (heq : A.carrier.basicOpen f = A.carrier.basicOpen g)
    (z : Localization.Away f) :
    letI := A.hom.sectionsAlgebra U.1
    letI := A.hom.sectionsAlgebra V.1
    letI := A.hom.sectionsAlgebra (A.carrier.basicOpen f)
    A.affineAtlasLocalizationEquiv V (A.carrier.basicOpen f)
      (heq.le.trans (A.carrier.basicOpen_le g)) g heq
      (A.affineAtlasPrincipalTransition U V f g heq z) =
    A.affineAtlasLocalizationEquiv U (A.carrier.basicOpen f)
      (A.carrier.basicOpen_le f) f rfl z := by
  letI := A.hom.sectionsAlgebra U.1
  letI := A.hom.sectionsAlgebra V.1
  letI := A.hom.sectionsAlgebra (A.carrier.basicOpen f)
  dsimp only [affineAtlasPrincipalTransition,AlgEquiv.trans_apply]
  exact (A.affineAtlasLocalizationEquiv V (A.carrier.basicOpen f)
    (heq.le.trans (A.carrier.basicOpen_le g)) g heq).apply_symm_apply _

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affineAtlasLocalizationEquiv
#print axioms VasiuICM.AbelianSchemeCore.affineAtlasLocalizationEquiv_algebraMap
#print axioms VasiuICM.AbelianSchemeCore.affineAtlasPrincipalTransition
#print axioms VasiuICM.AbelianSchemeCore.affineAtlasPrincipalTransition_readback
