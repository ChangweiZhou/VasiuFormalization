-- Affine-basis criterion on arbitrary schemes.
-- Affine intersections are NOT assumed affine (no separatedness assumption).
import RequestProject.Vasiu.ModuleCoverHomGluing
import Mathlib.AlgebraicGeometry.AffineScheme

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
namespace VasiuICM
open Scheme.Modules

private theorem exists_affine_subopen_cover {X : Scheme.{u}} (W : X.Opens) :
    ∃ V : W → X.affineOpens, (∀ i, (V i).1 ≤ W) ∧ W ≤ ⨆ i, (V i).1 := by
  classical
  have hloc (x : W) : ∃ V : X.affineOpens, (x : X) ∈ V.1 ∧ V.1 ≤ W := by
    obtain ⟨V,hV,hx,hVW⟩ :=
      (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) x.property
    exact ⟨⟨V,hV⟩,hx,hVW⟩
  choose V hx hV using hloc
  refine ⟨V,hV,?_⟩
  intro x hxW
  exact Opens.mem_iSup.mpr ⟨⟨x,hxW⟩,hx ⟨x,hxW⟩⟩

/-- Affine injectivity already implies injectivity on EVERY open, including
nonaffine intersections used later in the gluing argument. -/
theorem moduleHom_app_injective_of_affine_basis
    {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (hlocal : ∀ V : X.affineOpens, Function.Injective (Hom.app φ V.1))
    (W : X.Opens) : Function.Injective (Hom.app φ W) := by
  classical
  obtain ⟨V,hV,hcover⟩ := exists_affine_subopen_cover W
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  intro x y hxy
  apply F.eq_of_locally_eq' (fun i => (V i).1) W
    (fun i => homOfLE (hV i)) hcover
  intro i
  apply hlocal (V i)
  have hn (s : Γ(M,W)) :
      Hom.app φ (V i).1 (M.presheaf.map (homOfLE (hV i)).op s) =
        N.presheaf.map (homOfLE (hV i)).op (Hom.app φ W s) :=
    ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE (hV i)).op) s
  rw [hn,hn,hxy]

/-- Surjectivity glues on affine subopens; compatibility follows from the
already established arbitrary-open injectivity, NOT affine intersections. -/
theorem moduleHom_app_bijective_of_affine_basis
    {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (hlocal : ∀ V : X.affineOpens, Function.Bijective (Hom.app φ V.1))
    (W : X.Opens) : Function.Bijective (Hom.app φ W) := by
  classical
  have hinj (Z : X.Opens) : Function.Injective (Hom.app φ Z) :=
    moduleHom_app_injective_of_affine_basis φ (fun V => (hlocal V).1) Z
  have hn {A B : X.Opens} (hAB : A ≤ B) (s : Γ(M,B)) :
      Hom.app φ A (M.presheaf.map (homOfLE hAB).op s) =
        N.presheaf.map (homOfLE hAB).op (Hom.app φ B s) :=
    ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE hAB).op) s
  refine ⟨hinj W,?_⟩
  intro s
  obtain ⟨V,hV,hcover⟩ := exists_affine_subopen_cover W
  have hlift (i : W) : ∃ t : Γ(M,(V i).1), Hom.app φ (V i).1 t =
      N.presheaf.map (homOfLE (hV i)).op s := (hlocal (V i)).2 _
  choose t ht using hlift
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  have hc : TopCat.Presheaf.IsCompatible F.1 (fun i => (V i).1) t := by
    intro i j
    change M.presheaf.map (homOfLE inf_le_left).op (t i) =
      M.presheaf.map (homOfLE inf_le_right).op (t j)
    apply hinj ((V i).1 ⊓ (V j).1)
    rw [hn,hn,ht i,ht j]
    simp only [ModuleLocalGlue.res_comp]
  obtain ⟨x,hx,hunique⟩ := F.existsUnique_gluing' (fun i => (V i).1) W
    (fun i => homOfLE (hV i)) hcover t hc
  refine ⟨x,?_⟩
  let G : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  apply G.eq_of_locally_eq' (fun i => (V i).1) W (fun i => homOfLE (hV i)) hcover
  intro i
  rw [← hn,hx i,ht i]

/-- Exact affine-target criterion needed by the canonical BC construction. -/
theorem moduleHom_isIso_of_affine_basis
    {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (hlocal : ∀ V : X.affineOpens, Function.Bijective (Hom.app φ V.1)) :
    IsIso φ := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro W
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (moduleHom_app_bijective_of_affine_basis φ hlocal W)

end VasiuICM

#print axioms VasiuICM.moduleHom_isIso_of_affine_basis
