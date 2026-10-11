import RequestProject.Reuse.AnthropicModuleFramePullback
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski

/-! # Canonical sections on affine pullbacks

These maps are the actual pullback-adjunction unit, restricted to the top
open. On an affine open immersion they are isomorphisms. Their composition
formula is the one for Mathlib's actual pullback associator.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace VasiuICM.AffineModuleSections

theorem hom_app_map {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N)
    {U V : X.Opens} (i : V ⟶ U) (s : Γ(M, U)) :
    f.app V (M.presheaf.map i.op s) = N.presheaf.map i.op (f.app U s) := by
  exact ConcreteCategory.congr_hom (f.mapPresheaf.naturality i.op) s

variable {X Y Z : Scheme.{u}}

def toTop (f : X ⟶ Y) (M : Y.Modules) (U : Y.Opens)
    (hf : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U) :
    Γ(M, U) ⟶ Γ((Scheme.Modules.pullback f).obj M, ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U ≫
    ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hf).op

theorem toTop_apply (f : X ⟶ Y) (M : Y.Modules) (U : Y.Opens)
    (hf : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U) (s : Γ(M, U)) :
    toTop f M U hf s =
      ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hf).op
        (Scheme.Modules.pullbackLocalSection f s) := rfl

theorem toTop_smul (f : X ⟶ Y) (M : Y.Modules) (U : Y.Opens)
    (hf : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U) (r : Γ(Y, U)) (s : Γ(M, U)) :
    toTop f M U hf (r • s) =
      X.presheaf.map (homOfLE hf).op (f.app U r) •
        (show Γ((Scheme.Modules.pullback f).obj M, ⊤) from toTop f M U hf s) := by
  rw [toTop_apply, Scheme.Modules.pullbackLocalSection_smul,
    Scheme.Modules.map_smul]
  rfl

theorem toTop_app (f : X ⟶ Y) {M N : Y.Modules} (k : M ⟶ N)
    (U : Y.Opens) (hf : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U) (s : Γ(M, U)) :
    toTop f N U hf (k.app U s) =
      ((Scheme.Modules.pullback f).map k).app ⊤ (toTop f M U hf s) := by
  rw [toTop_apply, Scheme.Modules.pullbackLocalSection_app, toTop_apply]
  exact (hom_app_map _ _ _).symm

theorem toTop_congr {f f' : X ⟶ Y} (h : f = f') (M : Y.Modules)
    (U : Y.Opens) (hf : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U)
    (hf' : (⊤ : X.Opens) ≤ f' ⁻¹ᵁ U) (s : Γ(M, U)) :
    ((Scheme.Modules.pullbackCongr h).hom.app M).app ⊤ (toTop f M U hf s) =
      toTop f' M U hf' s := by
  subst f'
  simp [Scheme.Modules.pullbackCongr]

theorem toTop_comp (f : Y ⟶ Z) (h : X ⟶ Y) (M : Z.Modules)
    (U : Z.Opens) (hf : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ U)
    (hh : (⊤ : X.Opens) ≤ h ⁻¹ᵁ (⊤ : Y.Opens))
    (hc : (⊤ : X.Opens) ≤ (h ≫ f) ⁻¹ᵁ U) (s : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp h f).hom.app M).app ⊤
      (toTop h ((Scheme.Modules.pullback f).obj M) ⊤ hh
        (toTop f M U hf s)) = toTop (h ≫ f) M U hc s := by
  let L := (Scheme.Modules.pullback f).obj M
  let P := (Scheme.Modules.pullback h).obj L
  let k : P ⟶ (Scheme.Modules.pullback (h ≫ f)).obj M :=
    (Scheme.Modules.pullbackComp h f).hom.app M
  let t := Scheme.Modules.pullbackLocalSection h
    (Scheme.Modules.pullbackLocalSection f s)
  have he :
      toTop h L ⊤ hh (toTop f M U hf s) =
        P.presheaf.map (homOfLE hc).op t := by
    rw [toTop_apply, toTop_apply,
      ← Scheme.Modules.map_pullbackLocalSection h (homOfLE hf)]
    change (P.presheaf.map _ ≫ P.presheaf.map _) t = _
    rw [← P.presheaf.map_comp]
    rfl
  change k.app ⊤ (toTop h L ⊤ hh (toTop f M U hf s)) = _
  rw [he]
  rw [hom_app_map (M := P) (N := (Scheme.Modules.pullback (h ≫ f)).obj M)
    k (homOfLE hc) t]
  change ((Scheme.Modules.pullback (h ≫ f)).obj M).presheaf.map (homOfLE hc).op
    (k.app ((h ≫ f) ⁻¹ᵁ U) t) = _
  have hk : k.app ((h ≫ f) ⁻¹ᵁ U) t =
      Scheme.Modules.pullbackLocalSection (h ≫ f) s :=
    AnthropicModuleFramePullback.pullbackComp_hom_app_app_pullbackLocalSection h f M U s
  exact congrArg (fun z : Γ((Scheme.Modules.pullback (h ≫ f)).obj M, (h ≫ f) ⁻¹ᵁ U) =>
    ((Scheme.Modules.pullback (h ≫ f)).obj M).presheaf.map (homOfLE hc).op z) hk

variable (M : X.Modules) (U : X.AffineZariskiSite)

/-- The actual adjunction unit on the original affine open. -/
def affine : Γ(M, U.toOpens) ⟶
    Γ((Scheme.Modules.pullback U.2.fromSpec).obj M, ⊤) :=
  toTop U.2.fromSpec M U.toOpens (by rw [U.2.fromSpec_preimage_self])

instance affine_isIso : IsIso (affine M U) := by
  let a := U.2.fromSpec
  have hpre : a ⁻¹ᵁ U.toOpens = ⊤ := U.2.fromSpec_preimage_self
  have himage : a ''ᵁ (a ⁻¹ᵁ U.toOpens) = U.toOpens := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, U.2.opensRange_fromSpec, inf_idem]
  haveI : IsIso (homOfLE (a.image_preimage_le U.toOpens)) := by
    change IsIso (eqToHom himage)
    infer_instance
  have hunit : ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M).app U.toOpens =
      ((Scheme.Modules.restrictAdjunction a).unit.app M).app U.toOpens ≫
        ((Scheme.Modules.restrictFunctorIsoPullback a).hom.app M).app (a ⁻¹ᵁ U.toOpens) := by
    ext s
    exact AnthropicModuleFramePullback.pullbackLocalSection_openImmersion a M U.toOpens s
  haveI : IsIso (((Scheme.Modules.restrictAdjunction a).unit.app M).app U.toOpens) := by
    rw [Scheme.Modules.restrictAdjunction_unit_app_app]
    infer_instance
  haveI : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M).app U.toOpens) := by
    rw [hunit]
    infer_instance
  change IsIso (toTop a M U.toOpens _)
  unfold toTop
  haveI : IsIso (homOfLE (show (⊤ : (Spec Γ(X, U.toOpens)).Opens) ≤ a ⁻¹ᵁ U.toOpens by
      rw [hpre])) := by
    change IsIso (eqToHom hpre.symm)
    infer_instance
  infer_instance

def affineIso : Γ(M, U.toOpens) ≅
    Γ((Scheme.Modules.pullback U.2.fromSpec).obj M, ⊤) :=
  asIso (affine M U)

end VasiuICM.AffineModuleSections

#print axioms VasiuICM.AffineModuleSections.toTop_comp
#print axioms VasiuICM.AffineModuleSections.affineIso
