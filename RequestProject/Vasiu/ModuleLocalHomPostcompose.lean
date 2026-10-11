import RequestProject.Vasiu.ModuleLocalHomFromMorphism

/-! # Actual covariant functoriality of the local-Hom sheaf

Postcomposition acts on the original local linear maps on all subopens.
The construction preserves identities and composition, hence transports
actual isomorphisms of target module sheaves.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) {N P Q : X.Modules}

/-- Postcompose every actual local component by the given module morphism. -/
def localHomPostcomposeSection (φ : N ⟶ P) (U : X.Opens)
    (f : Γ(localHom M N, U)) : Γ(localHom M P, U) :=
  ⟨f.val ≫ Functor.whiskerLeft (Over.forget U).op φ.mapPresheaf, by
    intro V r s
    change Scheme.Modules.Hom.app φ V.left
        ((show LocalLinearHom M N U from f).app V (r • s)) =
      r • (show Γ(P, V.left) from Scheme.Modules.Hom.app φ V.left
        ((show LocalLinearHom M N U from f).app V s))
    rw [((show LocalLinearHom M N U from f).app V).map_smul,
      Scheme.Modules.Hom.app_smul]⟩

@[simp]
theorem localHomPostcomposeSection_app (φ : N ⟶ P) (U : X.Opens)
    (f : Γ(localHom M N, U)) (V : Over U) (s : Γ(M, V.left)) :
    (show LocalLinearHom M P U from localHomPostcomposeSection M φ U f).app V s =
      Scheme.Modules.Hom.app φ V.left
        ((show LocalLinearHom M N U from f).app V s) := rfl

/-- Postcomposition is linear for the original structure-sheaf action. -/
def localHomPostcomposeLinear (φ : N ⟶ P) (U : X.Opens) :
    Γ(localHom M N, U) →ₗ[Γ(X, U)] Γ(localHom M P, U) where
  toFun := localHomPostcomposeSection M φ U
  map_add' f g := by
    apply LocalLinearHom.ext'
    intro V s
    change Scheme.Modules.Hom.app φ V.left
      (((show LocalLinearHom M N U from f).app V s) +
        ((show LocalLinearHom M N U from g).app V s)) = _
    exact (φ.val.app (op V.left)).hom.map_add _ _
  map_smul' r f := by
    apply LocalLinearHom.ext'
    intro V s
    change Scheme.Modules.Hom.app φ V.left
        ((r • (show LocalLinearHom M N U from f)).app V s) =
      (r • (show LocalLinearHom M P U from
        localHomPostcomposeSection M φ U f)).app V s
    rw [LocalLinearHom.smul_app, LocalLinearHom.smul_app, Scheme.Modules.Hom.app_smul]
    rfl

/-- Postcomposition is a morphism of the actual local-Hom module sheaves. -/
def localHomPostcompose (φ : N ⟶ P) : localHom M N ⟶ localHom M P where
  val :=
    { app U := ModuleCat.ofHom (R := Γ(X, U.unop))
        (X := Γ(localHom M N, U.unop)) (Y := Γ(localHom M P, U.unop))
        (localHomPostcomposeLinear M φ U.unop)
      naturality := by
        intro U V i
        ext f
        apply LocalLinearHom.ext'
        intro W s
        rfl }

/-- The genuine internal-Hom covariant functor in its second module. -/
def localHomCovariant : X.Modules ⥤ X.Modules where
  obj N := localHom M N
  map φ := localHomPostcompose M φ
  map_id N := by
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro f
    apply LocalLinearHom.ext'
    intro V s
    rfl
  map_comp φ ψ := by
    apply Scheme.Modules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro f
    apply LocalLinearHom.ext'
    intro V s
    rfl

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.localHomPostcompose
#print axioms AlgebraicGeometry.Scheme.Modules.localHomCovariant
