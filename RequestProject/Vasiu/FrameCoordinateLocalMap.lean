import RequestProject.Vasiu.ModuleCoverHomGluing
import RequestProject.Vasiu.ModuleGlobalFrameIso

/-! Local maps produced directly from genuine frame coordinates. This avoids
restriction-site transport and retains literal original section maps. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
open ModuleLocalGlue
variable {X : Scheme.{u}} {M N : X.Modules} {U : X.Opens}

def frameCoordinateLocalMap (p : Γ(M,U)) (q : Γ(N,U))
    (hp : Scheme.Modules.IsFrameOn p U) (hq : Scheme.Modules.IsFrameOn q U) :
    LocalMap M N U where
  app W hW := (Scheme.Modules.frameSectionsEquiv q hq (Over.mk (homOfLE hW))).toLinearMap.comp
    (Scheme.Modules.frameSectionsEquiv p hp (Over.mk (homOfLE hW))).symm.toLinearMap
  naturality {A B} hAB hBU s := by
    let i : Over.mk (homOfLE (hAB.trans hBU)) ⟶ Over.mk (homOfLE hBU) :=
      Over.homMk (homOfLE hAB) (Subsingleton.elim _ _)
    have hc := Scheme.Modules.frameCoordinates_naturality p hp i s
    change N.presheaf.map (homOfLE hAB).op
      ((show Γ(X,B) from
          (Scheme.Modules.frameSectionsEquiv p hp (Over.mk (homOfLE hBU))).symm s) •
        (show Γ(N,B) from N.presheaf.map (homOfLE hBU).op q)) =
      (show Γ(X,A) from
        (Scheme.Modules.frameSectionsEquiv p hp (Over.mk (homOfLE (hAB.trans hBU)))).symm
          (M.presheaf.map (homOfLE hAB).op s)) •
        (show Γ(N,A) from N.presheaf.map (homOfLE (hAB.trans hBU)).op q)
    rw [N.map_smul, res_comp]
    exact congrArg (fun a : Γ(X,A) => a • (show Γ(N,A) from N.presheaf.map
      (homOfLE (hAB.trans hBU)).op q)) hc.symm

 theorem frameCoordinateLocalMap_restrict_frame
    (p : Γ(M,U)) (q : Γ(N,U))
    (hp : Scheme.Modules.IsFrameOn p U) (hq : Scheme.Modules.IsFrameOn q U)
    (W : X.Opens) (hW : W ≤ U) :
    (frameCoordinateLocalMap p q hp hq).app W hW
      (M.presheaf.map (homOfLE hW).op p) = N.presheaf.map (homOfLE hW).op q := by
  have h1 : Scheme.Modules.frameSectionsEquiv p hp (Over.mk (homOfLE hW))
      (1 : Γ(X,W)) = M.presheaf.map (homOfLE hW).op p := by
    change (1 : Γ(X,W)) • (show Γ(M,W) from M.presheaf.map (homOfLE hW).op p) = _
    exact one_smul (Γ(X,W)) _
  change Scheme.Modules.frameSectionsEquiv q hq (Over.mk (homOfLE hW))
    ((Scheme.Modules.frameSectionsEquiv p hp (Over.mk (homOfLE hW))).symm
      (M.presheaf.map (homOfLE hW).op p)) = _
  rw [← h1, LinearEquiv.symm_apply_apply]
  change (1 : Γ(X,W)) • (show Γ(N,W) from N.presheaf.map (homOfLE hW).op q) = _
  exact one_smul (Γ(X,W)) _

 theorem frameCoordinateLocalMap_frame
    (p : Γ(M,U)) (q : Γ(N,U))
    (hp : Scheme.Modules.IsFrameOn p U) (hq : Scheme.Modules.IsFrameOn q U) :
    (frameCoordinateLocalMap p q hp hq).app U le_rfl p = q := by
  have h := frameCoordinateLocalMap_restrict_frame p q hp hq U le_rfl
  have he : (homOfLE (show U ≤ U from le_rfl)).op = 𝟙 (op U) := Subsingleton.elim _ _
  simpa only [he, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] using! h

 theorem frameCoordinateLocalMap_preserves_section
    (p : Γ(M,U)) (q : Γ(N,U))
    (hp : Scheme.Modules.IsFrameOn p U) (hq : Scheme.Modules.IsFrameOn q U)
    (s : Γ(M,⊤)) (t : Γ(N,⊤)) (r : Γ(X,U))
    (hs : M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s = r • p)
    (ht : N.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op t = r • q)
    (W : X.Opens) (hW : W ≤ U) :
    (frameCoordinateLocalMap p q hp hq).app W hW
      (M.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op s) =
        N.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op t := by
  have hsW := congrArg (M.presheaf.map (homOfLE hW).op) hs
  have htW := congrArg (N.presheaf.map (homOfLE hW).op) ht
  rw [res_comp, M.map_smul] at hsW
  rw [res_comp, N.map_smul] at htW
  rw [hsW, map_smul, frameCoordinateLocalMap_restrict_frame, ← htW]

end VasiuICM
#print axioms VasiuICM.frameCoordinateLocalMap
#print axioms VasiuICM.frameCoordinateLocalMap_preserves_section
