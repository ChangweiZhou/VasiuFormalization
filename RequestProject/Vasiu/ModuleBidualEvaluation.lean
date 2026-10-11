import RequestProject.Vasiu.ModuleDualFrames
import RequestProject.Reuse.AnthropicModuleFrameIsomorphism

/-! # Canonical bidual evaluation on the original module sheaf

Evaluation on actual local sections constructs the canonical map to the
bidual sheaf. It commutes with every original restriction and uses no
finite-dimensionality, frame, or cohomology input.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

/-- Evaluation commutes with simultaneous restriction of the local map and section. -/
theorem localHomEval_restrict {U V : X.Opens} (i : V ⟶ U)
    (f : Γ(localHom M N, U)) (s : Γ(M, U)) :
    localHomEval ((localHom M N).presheaf.map i.op f) (M.presheaf.map i.op s) =
      N.presheaf.map i.op (localHomEval f s) := by
  exact (show LocalLinearHom M N U from f).app_naturality
    (Over.homMk i : Over.mk i ⟶ Over.mk (𝟙 U)) s

/-- The canonical local double-dual section evaluates every local functional
on the restriction of the original section. -/
def bidualSection {U : X.Opens} (s : Γ(M, U)) : Γ(dual (dual M), U) :=
  ⟨{ app := fun V => AddCommGrpCat.ofHom
        { toFun := fun f => localHomEval f
            (M.presheaf.map (homOfLE V.unop.hom.le).op s)
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
     naturality := by
       intro V W i
       ext f
       have hr : M.presheaf.map i.unop.left.op
           (M.presheaf.map (homOfLE V.unop.hom.le).op s) =
           M.presheaf.map (homOfLE W.unop.hom.le).op s := by
         have hi : (homOfLE V.unop.hom.le).op ≫ i.unop.left.op =
             (homOfLE W.unop.hom.le).op := Subsingleton.elim _ _
         have hm := M.presheaf.map_comp (homOfLE V.unop.hom.le).op i.unop.left.op
         rw [hi] at hm
         exact (ConcreteCategory.congr_hom hm s).symm
       change localHomEval ((dual M).presheaf.map i.unop.left.op f)
           (M.presheaf.map (homOfLE W.unop.hom.le).op s) =
         X.presheaf.map i.unop.left.op
           (localHomEval f (M.presheaf.map (homOfLE V.unop.hom.le).op s))
       rw [← hr]
       exact localHomEval_restrict i.unop.left f _ }, by
     intro V r f
     exact localHomEval_smul r f _⟩

@[simp]
theorem bidualSection_app {U : X.Opens} (s : Γ(M, U)) (V : Over U)
    (f : Γ(dual M, V.left)) :
    (show LocalLinearHom (dual M) (SheafOfModules.unit X.ringCatSheaf) U from
      bidualSection s).app V f =
      localHomEval f (M.presheaf.map (homOfLE V.hom.le).op s) := rfl

/-- The canonical bidual sections respect the actual restriction maps. -/
theorem bidualSection_restrict {U V : X.Opens} (i : V ⟶ U) (s : Γ(M, U)) :
    (dual (dual M)).presheaf.map i.op (bidualSection s) =
      bidualSection (M.presheaf.map i.op s) := by
  apply LocalLinearHom.ext'
  intro W f
  change localHomEval f
      (M.presheaf.map (homOfLE ((Over.map i).obj W).hom.le).op s) =
    localHomEval f (M.presheaf.map (homOfLE W.hom.le).op (M.presheaf.map i.op s))
  have hr := AnthropicModuleFrameIsomorphism.map_map M i.le W.hom.le s
  exact congrArg (localHomEval f) hr.symm

/-- The genuine O-linear bidual map on each original open. -/
def bidualSectionLinearMap (U : X.Opens) :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(dual (dual M), U) where
  toFun := bidualSection
  map_add' s t := by
    apply LocalLinearHom.ext'
    intro V f
    change localHomEval f (M.presheaf.map (homOfLE V.hom.le).op (s + t)) = _
    rw [map_add, map_add]
    rfl
  map_smul' a s := by
    apply LocalLinearHom.ext'
    intro V f
    change localHomEval f (M.presheaf.map (homOfLE V.hom.le).op (a • s)) =
      (a • (show LocalLinearHom (dual M)
        (SheafOfModules.unit X.ringCatSheaf) U from bidualSection s)).app V f
    rw [M.map_smul, (localHomEval f).map_smul, LocalLinearHom.smul_app]
    rfl

/-- The canonical evaluation morphism into the double local-Hom dual. -/
def toBidual (M : X.Modules) : M ⟶ dual (dual M) where
  val :=
    { app U := ModuleCat.ofHom (R := Γ(X, U.unop))
        (X := Γ(M, U.unop)) (Y := Γ(dual (dual M), U.unop))
        (bidualSectionLinearMap U.unop)
      naturality := by
        intro U V i
        ext s
        exact (bidualSection_restrict i.unop s).symm }

@[simp]
theorem toBidual_app (M : X.Modules) (U : X.Opens) (s : Γ(M, U)) :
    Scheme.Modules.Hom.app (toBidual M) U s = bidualSection s := rfl

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.localHomEval_restrict
#print axioms AlgebraicGeometry.Scheme.Modules.toBidual
