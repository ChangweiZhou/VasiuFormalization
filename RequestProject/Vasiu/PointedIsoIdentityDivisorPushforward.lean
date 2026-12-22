import RequestProject.Vasiu.PointedIsoIdentityDivisorComparison
import RequestProject.Vasiu.CanonicalOpenBaseChange

/-! Same-base pushforward comparison from the actual pointed carrier iso.
The comparison uses the native identity-pullback and open Cartesian
base-change isomorphisms; no cohomology or finite-rank input is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

def pushforwardModuleIso_of_over_base_iso
    {X Y S : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S)
    (e : Y ≅ X) (he : e.hom ≫ p = q)
    (M : X.Modules) (N : Y.Modules)
    (J : (Scheme.Modules.pullback e.hom).obj M ≅ N) :
    (pushforward p).obj M ≅ (pushforward q).obj N := by
  let H : IsPullback q e.hom (𝟙 S) p :=
    IsPullback.of_vert_isIso ⟨by simpa only [Category.comp_id] using! he.symm⟩
  exact ((Scheme.Modules.pullbackId S).app ((pushforward p).obj M)).symm ≪≫
    canonicalOpenBaseChangeIso p q e.hom (𝟙 S) H M ≪≫
      (pushforward q).mapIso J

namespace AbelianSchemeCore
variable {S : Scheme.{u}} (A B : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom] [SmoothOfRelativeDimension 1 B.hom]

theorem exists_identityDivisor_pointedIso_pushforward_iso
    (e : B.carrier ≅ A.carrier) (hover : e.hom ≫ A.hom = B.hom)
    (hpoint : B.one ≫ e.hom = A.one) (n : ℕ) :
    Nonempty ((pushforward A.hom).obj (A.identityDivisorModule n) ≅
      (pushforward B.hom).obj (B.identityDivisorModule n)) := by
  obtain ⟨J,hJ⟩ := A.exists_identityDivisor_pointedIso_pullback_iso B e hpoint n
  exact ⟨pushforwardModuleIso_of_over_base_iso A.hom B.hom e hover
    (A.identityDivisorModule n) (B.identityDivisorModule n) J⟩

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.pushforwardModuleIso_of_over_base_iso
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_pointedIso_pushforward_iso
