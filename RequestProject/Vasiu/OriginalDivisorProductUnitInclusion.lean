import RequestProject.Vasiu.OriginalDivisorGlobalMultiplication
import RequestProject.Vasiu.OriginalDivisorHomCancellation
import RequestProject.Vasiu.OriginalDivisorFiltrationMaps

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
open Scheme.Modules
namespace LocalBilinearMap
variable {X : Scheme.{u}} {M N P : X.Modules}

/-- Fixing the first variable to an ACTUAL effective section gives a genuine
module-sheaf morphism, using the proven bilinear restriction law. -/
def fixEffectiveLeft (F : LocalBilinearMap M N P ⊤)
    (μ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M) : N ⟶ P where
  val :=
    { app W := ModuleCat.ofHom (F.app W.unop le_top
        (Hom.app μ W.unop (1 : Γ(X,W.unop))))
      naturality {A B} i := by
        ext s
        have hμ : M.presheaf.map i
            (Hom.app μ A.unop (1 : Γ(X,A.unop))) =
            Hom.app μ B.unop (1 : Γ(X,B.unop)) := by
          have hh := ConcreteCategory.congr_hom ((Hom.mapPresheaf μ).naturality i)
            (1 : Γ(X,A.unop))
          change Hom.app μ B.unop (X.presheaf.map i (1 : Γ(X,A.unop))) =
            M.presheaf.map i (Hom.app μ A.unop (1 : Γ(X,A.unop))) at hh
          simpa only [map_one] using! hh.symm
        have hn := F.naturality i.unop.le (show A.unop ≤ ⊤ from le_top)
          (Hom.app μ A.unop (1 : Γ(X,A.unop))) s
        have hi : (homOfLE i.unop.le).op = i := Subsingleton.elim _ _
        rw [hi,hμ] at hn
        exact hn.symm }

@[simp] theorem fixEffectiveLeft_app
    (F : LocalBilinearMap M N P ⊤)
    (μ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (W : X.Opens) (s : Γ(N,W)) :
    Hom.app (F.fixEffectiveLeft μ) W s =
      F.app W le_top (Hom.app μ W (1 : Γ(X,W))) s := rfl

end LocalBilinearMap

namespace AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

def identityDivisorProductUnitLeftHom (m n : ℕ) :
    A.identityDivisorModule n ⟶ A.identityDivisorModule (m+n) :=
  (A.identityDivisorBilinearProduct m n).fixEffectiveLeft (A.unitToIdentityDivisor m)

/-- Multiplication by the actual unit of pole order m is the actual original
inclusion from order n to m+n. Regular cancellation, not a basis count,
identifies the module morphisms. -/
theorem identityDivisorProductUnitLeftHom_eq_orderMap (m n : ℕ) :
    A.identityDivisorProductUnitLeftHom m n =
      A.identityDivisorOrderMap (show n ≤ m+n by omega) := by
  apply A.identityDivisor_hom_ext_of_unit_comp n (m+n)
  rw [A.unitToIdentityDivisor_comp_orderMap]
  apply globalSectionHomEquiv.symm.injective
  exact A.identityDivisorBilinearProduct_unit m n ⊤

/-- Literal section readback, on every open of the original carrier. -/
theorem identityDivisorBilinearProduct_unit_left (m n : ℕ)
    (W : A.carrier.Opens) (s : Γ(A.identityDivisorModule n,W)) :
    (A.identityDivisorBilinearProduct m n).app W le_top
        (Hom.app (A.unitToIdentityDivisor m) W (1 : Γ(A.carrier,W))) s =
      Hom.app (A.identityDivisorOrderMap (show n ≤ m+n by omega)) W s := by
  exact congrArg (fun φ => Hom.app φ W s)
    (A.identityDivisorProductUnitLeftHom_eq_orderMap m n)

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.LocalBilinearMap.fixEffectiveLeft
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorBilinearProduct_unit_left
