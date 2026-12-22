import RequestProject.Vasiu.AffineBasisSheafTrivialization
import RequestProject.Vasiu.OriginalDivisorLocalSectionBasis
import RequestProject.Vasiu.OriginalDivisorGlobalPushforwardQuasicoherent
import RequestProject.Vasiu.DonorAffineDenominators

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact affine scalar comparison and actual original
positive-divisor pushforward local trivialization of rank n+1. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
open Scheme.Modules
variable {X : Scheme.{u}} (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)

def affineChartSectionsIso (V : (Spec Γ(X, U)).Opens) (W : X.Opens)
    (hW : W = hU.fromSpec ''ᵁ V) :
    Γ(F.restrict hU.fromSpec, V) ≅ Γ(F, W) :=
  F.restrictAppIso hU.fromSpec V ≪≫ F.presheaf.mapIso (eqToIso hW).op

lemma affineChartSectionsIso_smul (V : (Spec Γ(X, U)).Opens) (W : X.Opens)
    (hW : W = hU.fromSpec ''ᵁ V) (hWU : W ≤ U) (r : Γ(X, U))
    (s : Γ(F.restrict hU.fromSpec, V)) :
    (affineChartSectionsIso F hU V W hW).hom (r • s) =
      X.presheaf.map (homOfLE hWU).op r •
        (affineChartSectionsIso F hU V W hW).hom s := by
  have hVU : V ≤ hU.fromSpec ⁻¹ᵁ U := by rw [hU.fromSpec_preimage_self]; exact le_top
  have happ : hU.fromSpec.appLE U V hVU =
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map V.leTop.op := by
    simp only [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc,
      ← Functor.map_comp]
    rfl
  have hring :
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map V.leTop.op ≫
        (hU.fromSpec.appIso V).inv ≫ X.presheaf.map (eqToHom hW).op =
          X.presheaf.map (homOfLE hWU).op := by
    rw [← Category.assoc, ← happ, Scheme.Hom.appLE_appIso_inv_assoc,
      ← X.presheaf.map_comp]
    rfl
  change F.presheaf.map (eqToHom hW).op
    ((F.restrictAppIso hU.fromSpec V).hom (r • s)) = _
  rw [Scheme.Modules.smul_Spec_def, Scheme.Modules.smul_restrictAppIso_hom_apply,
    F.map_smul]
  have hr := congrArg (fun k : Γ(X, U) ⟶ Γ(X, W) ↦ k r) hring
  change X.presheaf.map (eqToHom hW).op ((hU.fromSpec.appIso V).inv
    ((Spec Γ(X, U)).presheaf.map V.leTop.op ((Scheme.ΓSpecIso Γ(X, U)).inv r))) =
      X.presheaf.map (homOfLE hWU).op r at hr
  rw [hr]
  rfl

/-- The native Spec coefficient action is identified with the original
Γ(X,U) action by the actual fromSpec app map, not a ring identification. -/
def affineChartGlobalSectionsLinearEquiv :
    ((moduleSpecΓFunctor (R := Γ(X,U))).obj (F.restrict hU.fromSpec)) ≃ₗ[Γ(X,U)] Γ(F,U) := by
  have htop : U = hU.fromSpec ''ᵁ ⊤ := by simp
  let e := affineChartSectionsIso F hU ⊤ U htop
  refine
    { toFun := e.hom
      invFun := e.inv
      left_inv := Iso.hom_inv_id_apply e
      right_inv := Iso.inv_hom_id_apply e
      map_add' := fun x y => map_add _ x y
      map_smul' := ?_ }
  intro r x
  have h := affineChartSectionsIso_smul F hU ⊤ U htop le_rfl r x
  simp only [homOfLE_refl,op_id] at h
  rw [X.presheaf.map_id] at h
  exact h

/-- An actual basis on an affine open of a quasicoherent sheaf yields an
actual sheaf isomorphism to a coproduct of unit modules on that open. -/
def affineChartBasisIsoFree [F.IsQuasicoherent] {ι : Type u}
    (b : Module.Basis ι Γ(X,U) Γ(F,U)) :
    F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) ι := by
  let M := F.restrict hU.fromSpec
  letI : M.IsQuasicoherent :=
    ArithCoh.TwistGeneration.restrict_isQuasicoherent F hU.fromSpec
  let b' := b.map (affineChartGlobalSectionsLinearEquiv F hU).symm
  let e := specQuasicoherentBasisIsoFree M b'
  have hcomp : hU.isoSpec.hom ≫ hU.fromSpec = U.ι := by
    rw [← hU.isoSpec_inv_ι]
    simp only [Iso.hom_inv_id_assoc]
  exact ((restrictFunctorCongr hcomp).app F).symm ≪≫
    (restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app F ≪≫
    restrictIsoFree hU.isoSpec.hom M e

namespace AbelianSchemeCore
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

theorem exists_identityDivisor_positive_original_local_trivialization
    (s : Spec (.of R)) (n : ℕ) :
    ∃ W : (Spec (.of R)).Opens, IsAffineOpen W ∧ s ∈ W ∧
      Nonempty ((((pushforward A.hom).obj (A.identityDivisorModule (n+1))).restrict W.ι) ≅
        SheafOfModules.free (R := W.toScheme.ringCatSheaf) (ULift.{u} (Fin (n+1)))) := by
  obtain ⟨W,hW,hs,⟨b⟩⟩ := A.exists_identityDivisor_positive_original_local_basis s n
  let F := (pushforward A.hom).obj (A.identityDivisorModule (n+1))
  letI : F.IsQuasicoherent := A.identityDivisor_pushforward_isQuasicoherent (n+1)
  exact ⟨W,hW,hs,⟨affineChartBasisIsoFree F hW (b.reindex Equiv.ulift.symm)⟩⟩
end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.affineChartGlobalSectionsLinearEquiv
#print axioms VasiuICM.affineChartBasisIsoFree
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_positive_original_local_trivialization
