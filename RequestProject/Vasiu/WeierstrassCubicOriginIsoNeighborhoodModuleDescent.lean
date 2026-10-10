import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski

/-! # Descent of actual module morphisms from the affine basis

The existing cover-dense functor extends the underlying additive morphism.
Linearity is checked after restriction to affine opens. No geometric
comparison or trivialization is assumed by this generic descent lemma.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace VasiuICM.AffineModuleDescent

variable {X : Scheme.{u}}

abbrev affineBasis := Scheme.AffineZariskiSite.toOpensFunctor X

/-- Sections of a module sheaf are determined on all affine subopens. -/
theorem section_ext (N : X.Modules) (U : X.Opens) {s t : Γ(N, U)}
    (h : ∀ (V : X.AffineZariskiSite) (i : V.toOpens ⟶ U),
      N.presheaf.map i.op s = N.presheaf.map i.op t) : s = t := by
  let F : Sheaf (_root_.Opens.grothendieckTopology X) (Type u) :=
    ⟨N.presheaf ⋙ forget AddCommGrpCat,
      CategoryTheory.Presheaf.isSheaf_comp_of_isSheaf _ _ _ N.isSheaf⟩
  exact Functor.IsCoverDense.ext (affineBasis (X := X)) F U h

variable (M N : X.Modules)
    (a : (affineBasis (X := X)).op ⋙ M.presheaf ⟶
      (affineBasis (X := X)).op ⋙ N.presheaf)

/-- The canonical additive extension furnished by affine cover density. -/
def additiveHom : M.presheaf ⟶ N.presheaf :=
  Functor.IsCoverDense.sheafHom
    (G := affineBasis (X := X))
    (ℱ' := (⟨N.presheaf, N.isSheaf⟩ :
      Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat)) a

theorem additiveHom_app (V : X.AffineZariskiSite) :
    (additiveHom M N a).app (op V.toOpens) = a.app (op V) := by
  exact congr_app (Functor.IsCoverDense.sheafHom_restrict_eq
    (G := affineBasis (X := X))
    (ℱ' := (⟨N.presheaf, N.isSheaf⟩ :
      Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat)) a) (op V)

theorem additiveHom_restrict (U : X.Opens) (V : X.AffineZariskiSite)
    (i : V.toOpens ⟶ U) (s : Γ(M, U)) :
    N.presheaf.map i.op ((additiveHom M N a).app (op U) s) =
      a.app (op V) (M.presheaf.map i.op s) := by
  have h := ConcreteCategory.congr_hom ((additiveHom M N a).naturality i.op) s
  change (additiveHom M N a).app (op V.toOpens) (M.presheaf.map i.op s) =
    N.presheaf.map i.op ((additiveHom M N a).app (op U) s) at h
  rw [additiveHom_app] at h
  exact h.symm

/-- Scalar compatibility on affine opens suffices for a global module map. -/
def hom
    (ha : ∀ (V : X.AffineZariskiSite) (r : Γ(X, V.toOpens))
      (s : Γ(M, V.toOpens)), a.app (op V) (r • s) =
        r • (show Γ(N, V.toOpens) from a.app (op V) s)) :
    M ⟶ N :=
  ⟨PresheafOfModules.homMk (additiveHom M N a) (by
    intro U r s
    change Γ(X, U.unop) at r
    change Γ(M, U.unop) at s
    change (additiveHom M N a).app (op U.unop) (r • s) =
      r • (show Γ(N, U.unop) from (additiveHom M N a).app (op U.unop) s)
    apply section_ext N U.unop
    intro V i
    rw [additiveHom_restrict, M.map_smul, ha, N.map_smul,
      additiveHom_restrict])⟩

theorem hom_app
    (ha : ∀ (V : X.AffineZariskiSite) (r : Γ(X, V.toOpens))
      (s : Γ(M, V.toOpens)), a.app (op V) (r • s) =
        r • (show Γ(N, V.toOpens) from a.app (op V) s))
    (V : X.AffineZariskiSite) :
    (hom M N a ha).app V.toOpens = a.app (op V) :=
  additiveHom_app M N a V

/-- An affine natural isomorphism which is linear extends to a module
isomorphism on the original scheme. -/
def iso
    (e : (affineBasis (X := X)).op ⋙ M.presheaf ≅
      (affineBasis (X := X)).op ⋙ N.presheaf)
    (he : ∀ (V : X.AffineZariskiSite) (r : Γ(X, V.toOpens))
      (s : Γ(M, V.toOpens)), e.hom.app (op V) (r • s) =
        r • (show Γ(N, V.toOpens) from e.hom.app (op V) s)) : M ≅ N := by
  let f := hom M N e.hom he
  have hi : IsIso f.mapPresheaf := by
    change IsIso (additiveHom M N e.hom)
    exact (Functor.IsCoverDense.presheafIso
      (G := affineBasis (X := X))
      (ℱ := (⟨M.presheaf, M.isSheaf⟩ :
        Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat))
      (ℱ' := (⟨N.presheaf, N.isSheaf⟩ :
        Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat)) e).isIso_hom
  letI : IsIso ((Scheme.Modules.toPresheaf X).map f) := hi
  letI : IsIso f := isIso_of_reflects_iso f (Scheme.Modules.toPresheaf X)
  exact asIso f

end VasiuICM.AffineModuleDescent

#print axioms VasiuICM.AffineModuleDescent.iso
