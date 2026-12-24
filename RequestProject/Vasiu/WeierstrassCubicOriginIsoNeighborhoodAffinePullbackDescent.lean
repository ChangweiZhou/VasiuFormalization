import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodModuleDescent
import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodAffineSections

/-! # Descent of compatible isomorphisms on the actual affine pullbacks -/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace VasiuICM.AffineModuleSections

variable {X Y Z : Scheme.{u}}

theorem toTop_restrict (f : X ⟶ Y) (M : Y.Modules) {U V : Y.Opens}
    (i : V ⟶ U) (hU : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U)
    (hV : (⊤ : X.Opens) ≤ f ⁻¹ᵁ V) (s : Γ(M, U)) :
    toTop f M V hV (M.presheaf.map i.op s) = toTop f M U hU s := by
  rw [toTop_apply, ← Scheme.Modules.map_pullbackLocalSection f i, toTop_apply]
  change (((Scheme.Modules.pullback f).obj M).presheaf.map _ ≫
    ((Scheme.Modules.pullback f).obj M).presheaf.map _) _ = _
  rw [← Functor.map_comp]
  rfl

theorem toTop_comp_congr (f : Y ⟶ Z) (h : X ⟶ Y) (k : X ⟶ Z)
    (he : h ≫ f = k) (M : Z.Modules) (U : Z.Opens)
    (hf : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ U)
    (hh : (⊤ : X.Opens) ≤ h ⁻¹ᵁ (⊤ : Y.Opens))
    (hk : (⊤ : X.Opens) ≤ k ⁻¹ᵁ U) (s : Γ(M, U)) :
    (((Scheme.Modules.pullbackComp h f).app M ≪≫
      (Scheme.Modules.pullbackCongr he).app M).hom).app ⊤
      (toTop h ((Scheme.Modules.pullback f).obj M) ⊤ hh
        (toTop f M U hf s)) = toTop k M U hk s := by
  have hc : (⊤ : X.Opens) ≤ (h ≫ f) ⁻¹ᵁ U := by rw [he]; exact hk
  let p : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback f).obj M) ⟶
      (Scheme.Modules.pullback (h ≫ f)).obj M :=
    (Scheme.Modules.pullbackComp h f).hom.app M
  let q : (Scheme.Modules.pullback (h ≫ f)).obj M ⟶
      (Scheme.Modules.pullback k).obj M :=
    (Scheme.Modules.pullbackCongr he).hom.app M
  have hp : p.app ⊤ (toTop h ((Scheme.Modules.pullback f).obj M) ⊤ hh
      (toTop f M U hf s)) = toTop (h ≫ f) M U hc s :=
    toTop_comp f h M U hf hh hc s
  have hq : q.app ⊤ (toTop (h ≫ f) M U hc s) = toTop k M U hk s :=
    toTop_congr he M U hc hk s
  change q.app ⊤ (p.app ⊤ _) = _
  exact (congrArg (q.app ⊤) hp).trans hq

/-- Keep the section-map and comparison-isomorphism conversions abstract.
This prevents the affine specialization from unfolding all three pullbacks
while checking the composition and restriction calculation. -/
theorem toTop_comp_congr_restrict (f : Y ⟶ Z) (h : X ⟶ Y) (k : X ⟶ Z)
    (he : h ≫ f = k) (M : Z.Modules) {U V : Z.Opens} (j : V ⟶ U)
    (hf : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ U)
    (hh : (⊤ : X.Opens) ≤ h ⁻¹ᵁ (⊤ : Y.Opens))
    (hU : (⊤ : X.Opens) ≤ k ⁻¹ᵁ U)
    (hV : (⊤ : X.Opens) ≤ k ⁻¹ᵁ V)
    (a : Γ(M, U) ⟶ Γ((Scheme.Modules.pullback f).obj M, ⊤))
    (b : Γ(M, V) ⟶ Γ((Scheme.Modules.pullback k).obj M, ⊤))
    (c : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback f).obj M) ≅
      (Scheme.Modules.pullback k).obj M)
    (ha : a = toTop f M U hf) (hb : b = toTop k M V hV)
    (hc : c = (Scheme.Modules.pullbackComp h f).app M ≪≫
      (Scheme.Modules.pullbackCongr he).app M) (s : Γ(M, U)) :
    c.hom.app ⊤
      (toTop h ((Scheme.Modules.pullback f).obj M) ⊤ hh (a s)) =
        b (M.presheaf.map j.op s) := by
  subst a b c
  exact (toTop_comp_congr f h k he M U hf hh hU s).trans
    (toTop_restrict k M j hU hV s).symm

variable {U V : X.AffineZariskiSite} (i : V ⟶ U)

def refinement : Spec Γ(X, V.1) ⟶ Spec Γ(X, U.1) :=
  Spec.map (X.presheaf.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map i).op)

theorem refinement_fromSpec : refinement i ≫ U.2.fromSpec = V.2.fromSpec :=
  U.2.map_fromSpec V.2 ((Scheme.AffineZariskiSite.toOpensFunctor X).map i).op

def refinementIso (M : X.Modules) :
    (Scheme.Modules.pullback (refinement i)).obj
      ((Scheme.Modules.pullback U.2.fromSpec).obj M) ≅
        (Scheme.Modules.pullback V.2.fromSpec).obj M :=
  (Scheme.Modules.pullbackComp (refinement i) U.2.fromSpec).app M ≪≫
    (Scheme.Modules.pullbackCongr (refinement_fromSpec i)).app M

theorem refinement_fromSpec_preimage (i : V ⟶ U) :
    (⊤ : (Spec Γ(X, V.1)).Opens) ≤ V.2.fromSpec ⁻¹ᵁ U.toOpens := by
  intro x hx
  apply ((Scheme.AffineZariskiSite.toOpensFunctor X).map i).le
  have hxV : x ∈ V.2.fromSpec ⁻¹ᵁ V.toOpens := by
    rw [V.2.fromSpec_preimage_self]
    trivial
  exact hxV

theorem refinementIso_toTop (M : X.Modules) (s : Γ(M, U.toOpens)) :
    (refinementIso i M).hom.app ⊤
      (toTop (refinement i) ((Scheme.Modules.pullback U.2.fromSpec).obj M) ⊤
        (by intro x hx; trivial) (affine M U s)) =
      affine M V
        (M.presheaf.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map i).op s) := by
  let j : V.toOpens ⟶ U.toOpens :=
    (Scheme.AffineZariskiSite.toOpensFunctor X).map i
  have hf : (⊤ : (Spec Γ(X, U.1)).Opens) ≤ U.2.fromSpec ⁻¹ᵁ U.toOpens := by
    rw [U.2.fromSpec_preimage_self]
  have hh : (⊤ : (Spec Γ(X, V.1)).Opens) ≤
      refinement i ⁻¹ᵁ (⊤ : (Spec Γ(X, U.1)).Opens) := by
    intro x hx
    trivial
  have hU : (⊤ : (Spec Γ(X, V.1)).Opens) ≤ V.2.fromSpec ⁻¹ᵁ U.toOpens :=
    refinement_fromSpec_preimage i
  have hV : (⊤ : (Spec Γ(X, V.1)).Opens) ≤ V.2.fromSpec ⁻¹ᵁ V.toOpens := by
    rw [V.2.fromSpec_preimage_self]
  exact toTop_comp_congr_restrict U.2.fromSpec (refinement i) V.2.fromSpec
    (refinement_fromSpec i) M j hf hh hU hV
    (affine M U) (affine M V) (refinementIso i M) rfl rfl rfl s

variable (M N : X.Modules)
    (e : ∀ U : X.AffineZariskiSite,
      (Scheme.Modules.pullback U.2.fromSpec).obj M ≅
        (Scheme.Modules.pullback U.2.fromSpec).obj N)

def sectionIso (U : X.AffineZariskiSite) : Γ(M, U.toOpens) ≅ Γ(N, U.toOpens) :=
  affineIso M U ≪≫ ((Scheme.Modules.toPresheaf _).mapIso (e U)).app (op ⊤) ≪≫
    (affineIso N U).symm

theorem sectionIso_affine (U : X.AffineZariskiSite) (s : Γ(M, U.toOpens)) :
    affine N U ((sectionIso M N e U).hom s) =
      (e U).hom.app ⊤ (affine M U s) := by
  change (((affineIso M U).hom ≫ (e U).hom.app ⊤ ≫ (affineIso N U).inv) ≫
    (affineIso N U).hom) s = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem sectionIso_smul (U : X.AffineZariskiSite) (r : Γ(X, U.1))
    (s : Γ(M, U.toOpens)) :
    (sectionIso M N e U).hom (r • s) =
      r • (show Γ(N, U.toOpens) from (sectionIso M N e U).hom s) := by
  apply (ConcreteCategory.bijective_of_isIso (affine N U)).1
  rw [sectionIso_affine]
  change (e U).hom.app ⊤ (toTop U.2.fromSpec M U.toOpens _ (r • s)) =
    toTop U.2.fromSpec N U.toOpens _ (r • _)
  rw [toTop_smul, Scheme.Modules.Hom.app_smul, toTop_smul]
  congr 1
  exact (sectionIso_affine M N e U s).symm

/-- A commuting square of module morphisms, applied to one section. Stated over free variables
so that the kernel never unfolds the concrete sheaves (Mathlib Dec 2026 port). -/
theorem square_app_aux {Y : Scheme.{u}} {P Q R S : Y.Modules} (α : P ⟶ Q) (β : Q ⟶ S)
    (γ : P ⟶ R) (δ : R ⟶ S) (h : α ≫ β = γ ≫ δ) (W : Y.Opens) (x : Γ(P, W)) (y : Γ(Q, W))
    (hy : α.app W x = y) : δ.app W (γ.app W x) = β.app W y := by
  subst hy
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Scheme.Modules.Hom.comp_app, ← Scheme.Modules.Hom.comp_app, h]

theorem sectionIso_naturality
    (he : ∀ {U V : X.AffineZariskiSite} (i : V ⟶ U),
      (refinementIso i M).hom ≫ (e V).hom =
        (Scheme.Modules.pullback (refinement i)).map (e U).hom ≫
          (refinementIso i N).hom)
    {U V : X.AffineZariskiSite} (i : V ⟶ U)
    (s : Γ(M, U.toOpens)) :
    N.presheaf.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map i).op
        ((sectionIso M N e U).hom s) =
      (sectionIso M N e V).hom
        (M.presheaf.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map i).op s) := by
  apply (ConcreteCategory.bijective_of_isIso (affine N V)).1
  rw [← refinementIso_toTop, sectionIso_affine, sectionIso_affine,
    toTop_app]
  exact square_app_aux _ _ _ _ (he i) _ _ _ (refinementIso_toTop i M s)

def affineNaturalIso
    (he : ∀ {U V : X.AffineZariskiSite} (i : V ⟶ U),
      (refinementIso i M).hom ≫ (e V).hom =
        (Scheme.Modules.pullback (refinement i)).map (e U).hom ≫
          (refinementIso i N).hom) :
    (AffineModuleDescent.affineBasis (X := X)).op ⋙ M.presheaf ≅
      (AffineModuleDescent.affineBasis (X := X)).op ⋙ N.presheaf :=
  NatIso.ofComponents (fun U => sectionIso M N e U.unop) (by
    intro U V i
    ext s
    exact (sectionIso_naturality M N e he i.unop s).symm)

/-- A compatible family on all genuine affine pullbacks descends to the
original module sheaves. -/
def globalIso
    (he : ∀ {U V : X.AffineZariskiSite} (i : V ⟶ U),
      (refinementIso i M).hom ≫ (e V).hom =
        (Scheme.Modules.pullback (refinement i)).map (e U).hom ≫
          (refinementIso i N).hom) : M ≅ N :=
  AffineModuleDescent.iso M N (affineNaturalIso M N e he)
    (fun U r s => sectionIso_smul M N e U r s)

end VasiuICM.AffineModuleSections

#print axioms VasiuICM.AffineModuleSections.globalIso
