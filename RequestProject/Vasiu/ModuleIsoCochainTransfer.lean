import RequestProject.Vasiu.ModuleGlobalFrameIso
import Mathlib.Tactic.Abel

/-! Transfer an actual two-open coboundary through an actual module-sheaf
isomorphism, then add an original local-lift difference. No cohomology or
section-surjectivity premise is hidden in this elementary receiver. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

private theorem cochainHom_app_restrict {X : Scheme.{u}} {M N : X.Modules}
    (φ : M ⟶ N) {U V : X.Opens} (h : V ≤ U) (s : Γ(M,U)) :
    Scheme.Modules.Hom.app φ V (M.presheaf.map (homOfLE h).op s) =
      N.presheaf.map (homOfLE h).op (Scheme.Modules.Hom.app φ U s) :=
  ConcreteCategory.congr_hom ((Scheme.Modules.Hom.mapPresheaf φ).naturality (homOfLE h).op) s

private theorem moduleIso_inv_hom_app {X : Scheme.{u}} {M N : X.Modules}
    (E : M ≅ N) (U : X.Opens) (s : Γ(M,U)) :
    Scheme.Modules.Hom.app E.inv U (Scheme.Modules.Hom.app E.hom U s) = s := by
  have h := congrArg (fun f : M ⟶ M => Scheme.Modules.Hom.app f U s) E.hom_inv_id
  simpa only [Scheme.Modules.Hom.comp_app, ModuleCat.comp_apply,
    Scheme.Modules.Hom.id_app, ModuleCat.id_apply] using! h

theorem moduleIso_add_lift_difference {X : Scheme.{u}} {M N P : X.Modules}
    (E : M ≅ N) (J : M ⟶ P) (U V : X.Opens)
    (c : Γ(P,U ⊓ V)) (u v : Γ(M,U ⊓ V))
    (left : Γ(P,U)) (right : Γ(P,V))
    (hu : Scheme.Modules.Hom.app J (U ⊓ V) u = c)
    (hv : Scheme.Modules.Hom.app J (U ⊓ V) v =
      P.presheaf.map (homOfLE inf_le_left).op left -
        P.presheaf.map (homOfLE inf_le_right).op right)
    (a : Γ(N,U)) (b : Γ(N,V))
    (hab : N.presheaf.map (homOfLE inf_le_left).op a -
      N.presheaf.map (homOfLE inf_le_right).op b =
        Scheme.Modules.Hom.app E.hom (U ⊓ V) (u-v)) :
    ∃ a' : Γ(P,U), ∃ b' : Γ(P,V),
      P.presheaf.map (homOfLE inf_le_left).op a' -
        P.presheaf.map (homOfLE inf_le_right).op b' = c := by
  let a0 := Scheme.Modules.Hom.app E.inv U a
  let b0 := Scheme.Modules.Hom.app E.inv V b
  have hdiff : M.presheaf.map (homOfLE inf_le_left).op a0 -
      M.presheaf.map (homOfLE inf_le_right).op b0 = u-v := by
    have h := congrArg (Scheme.Modules.Hom.app E.inv (U ⊓ V)) hab
    rw [map_sub, cochainHom_app_restrict, cochainHom_app_restrict,
      moduleIso_inv_hom_app] at h
    exact h
  have hJ : P.presheaf.map (homOfLE inf_le_left).op (Scheme.Modules.Hom.app J U a0) -
      P.presheaf.map (homOfLE inf_le_right).op (Scheme.Modules.Hom.app J V b0) =
      Scheme.Modules.Hom.app J (U ⊓ V) (u-v) := by
    calc
      _ = Scheme.Modules.Hom.app J (U ⊓ V)
          (M.presheaf.map (homOfLE inf_le_left).op a0 -
            M.presheaf.map (homOfLE inf_le_right).op b0) := by
        rw [map_sub, cochainHom_app_restrict, cochainHom_app_restrict]
      _ = _ := congrArg (Scheme.Modules.Hom.app J (U ⊓ V)) hdiff
  refine ⟨Scheme.Modules.Hom.app J U a0 + left,
    Scheme.Modules.Hom.app J V b0 + right, ?_⟩
  calc
    _ = (P.presheaf.map (homOfLE inf_le_left).op (Scheme.Modules.Hom.app J U a0) -
        P.presheaf.map (homOfLE inf_le_right).op (Scheme.Modules.Hom.app J V b0)) +
        (P.presheaf.map (homOfLE inf_le_left).op left -
          P.presheaf.map (homOfLE inf_le_right).op right) := by
      simp only [map_add]
      abel
    _ = Scheme.Modules.Hom.app J (U ⊓ V) (u-v) +
        Scheme.Modules.Hom.app J (U ⊓ V) v := by rw [hJ, ← hv]
    _ = Scheme.Modules.Hom.app J (U ⊓ V) u := by rw [map_sub]; abel
    _ = c := hu

end VasiuICM
#print axioms VasiuICM.moduleIso_add_lift_difference
