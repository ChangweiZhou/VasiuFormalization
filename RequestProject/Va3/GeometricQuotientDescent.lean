import RequestProject.Va3.InvarianceTransfer
import Mathlib.AlgebraicGeometry.Cover.Directed

/-!
# Geometric quotients are categorical quotients (the route to `IsGood`, Va3 3.2.15 / 6.2.3)

`q : X ⟶ Y` affine and universally closed, surjective, injective on sections over affine opens, with
fibres the orbits of endomorphisms `τ k` over `Y` and with the `τ`-invariant sections over the
preimage of each affine open pulled back from `Y` (a geometric quotient). Then every `τ`-invariant
morphism `g : X ⟶ T` factors uniquely through `q`: Mumford's Proposition 0.1 for this situation.

* `ext_of_surjective`: `q` is an epimorphism (surjective, injective on affine sections).
* `ext_restrict`: the same over any open of `Y`.
* `exists_desc`: the factorisation, glued along the basis of affine opens `U` of `Y` whose preimage
  maps into an affine open of `T`.
-/

noncomputable section

namespace VasiuICM.GeometricQuotient

open AlgebraicGeometry CategoryTheory TopologicalSpace VasiuICM.InvarianceTransfer

universe u

variable {X Y : Scheme.{u}} (q : X ⟶ Y)

theorem appLE_congr' {X' Y' : Scheme.{u}} {f f' : X' ⟶ Y'} (h : f = f') (U : Y'.Opens)
    (V : X'.Opens) (e e') : f.appLE U V e = f'.appLE U V e' := by
  subst h; rfl

/-- **`q` is an epimorphism.** -/
theorem ext_of_surjective (hsurj : Function.Surjective q)
    (hinj : ∀ W : Y.Opens, IsAffineOpen W → Function.Injective (q.app W))
    {T : Scheme.{u}} (a b : Y ⟶ T) (h : q ≫ a = q ≫ b) : a = b := by
  have hpt : ∀ y, a y = b y := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    change (q ≫ a) x = (q ≫ b) x
    rw [h]
  have hnbhd : ∀ y : Y, ∃ (W : Y.Opens) (V : T.Opens), IsAffineOpen W ∧ IsAffineOpen V ∧
      y ∈ W ∧ W ≤ a ⁻¹ᵁ V := by
    intro y
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (a y)) isOpen_univ
    obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWV⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (show y ∈ a ⁻¹ᵁ V from hyV)
        (a ⁻¹ᵁ V).isOpen
    exact ⟨W, V, hW, hV, hyW, hWV⟩
  choose W V hW hV hyW hWV using hnbhd
  have hcov : IsOpenCover W := by
    apply IsOpenCover.mk
    rw [eq_top_iff]
    intro y _
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨y, hyW y⟩
  refine (Y.openCoverOfIsOpenCover _ hcov).hom_ext _ _ (fun y => ?_)
  change (W y).ι ≫ a = (W y).ι ≫ b
  have hWVb : W y ≤ b ⁻¹ᵁ V y := fun z hz => by
    change b z ∈ V y; rw [← hpt]; exact hWV y hz
  have key : a.appLE (V y) (W y) (hWV y) = b.appLE (V y) (W y) hWVb := by
    have hq1 : ∀ c : Y ⟶ T, ∀ e : W y ≤ c ⁻¹ᵁ V y,
        c.appLE (V y) (W y) e ≫ q.app (W y) =
          (q ≫ c).appLE (V y) (q ⁻¹ᵁ W y) (fun x hx => e hx) := by
      intro c e
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    have h2 : a.appLE (V y) (W y) (hWV y) ≫ q.app (W y) =
        b.appLE (V y) (W y) hWVb ≫ q.app (W y) := by
      rw [hq1, hq1]
      exact appLE_congr' h _ _ _ _
    ext t
    apply hinj (W y) (hW y)
    exact congrArg (fun φ => φ t) h2
  have : IsAffine (W y) := hW y
  have : IsAffine (V y) := hV y
  have hres : a.resLE (V y) (W y) (hWV y) = b.resLE (V y) (W y) hWVb := by
    apply ext_of_isAffine
    dsimp only [Scheme.Hom.appTop]
    rw [Scheme.Hom.resLE_app_top, Scheme.Hom.resLE_app_top, key]
  rw [← Scheme.Hom.resLE_comp_ι a (hWV y), ← Scheme.Hom.resLE_comp_ι b hWVb, hres]

/-- **`q` is an epimorphism over every open of `Y`.** -/
theorem ext_restrict (hsurj : Function.Surjective q)
    (hinj : ∀ W : Y.Opens, IsAffineOpen W → Function.Injective (q.app W))
    (O : Y.Opens) {T : Scheme.{u}} (a b : (O : Scheme) ⟶ T) (h : q ∣_ O ≫ a = q ∣_ O ≫ b) :
    a = b := by
  refine ext_of_surjective (q ∣_ O) ?_ ?_ a b h
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨⟨x, hy⟩, ?_⟩
    rw [morphismRestrict_base]
    rfl
  · intro W' hW'
    rw [morphismRestrict_app]
    have h1 := hinj (O.ι ''ᵁ W') (hW'.image_of_isOpenImmersion O.ι)
    have h2 := (ConcreteCategory.bijective_of_isIso
      (X.presheaf.map (eqToHom (image_morphismRestrict_preimage q O W')).op)).1
    intro s t hst
    exact h1 (h2 hst)

/-! ## Descent of invariant morphisms -/

/-- A ring map into `C` whose image lies in the image of an injective ring map `ι : B → C` factors
through `ι`. -/
def factorThrough {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (ψ : A →+* C)
    (ι : B →+* C) (hι : Function.Injective ι) (h : ∀ a, ψ a ∈ ι.range) : A →+* B :=
  (RingEquiv.ofBijective ι.rangeRestrict ⟨fun x y hxy => hι (congrArg Subtype.val hxy),
    ι.rangeRestrict_surjective⟩).symm.toRingHom.comp (ψ.codRestrict ι.range h)

theorem factorThrough_spec {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (ψ : A →+* C)
    (ι : B →+* C) (hι : Function.Injective ι) (h : ∀ a, ψ a ∈ ι.range) (a : A) :
    ι (factorThrough ψ ι hι h a) = ψ a := by
  set e := RingEquiv.ofBijective ι.rangeRestrict ⟨fun x y hxy => hι (congrArg Subtype.val hxy),
    ι.rangeRestrict_surjective⟩
  have : ι.rangeRestrict (e.symm (ψ.codRestrict ι.range h a)) = ψ.codRestrict ι.range h a :=
    e.apply_symm_apply _
  exact congrArg Subtype.val this

variable [IsAffineHom q] [UniversallyClosed q] {K : Type*} (τ : K → (X ⟶ X))
  (hτq : ∀ k, τ k ≫ q = q)
  (hsurj : Function.Surjective q)
  (hinj : ∀ W : Y.Opens, IsAffineOpen W → Function.Injective (q.app W))
  (hfib : ∀ x y : X, q x = q y → ∃ k, (τ k) x = y)
  (hinv : ∀ W : Y.Opens, IsAffineOpen W → ∀ b : Γ(X, q ⁻¹ᵁ W),
    (∀ k, secMap τ q hτq k W b = b) → ∃ a : Γ(Y, W), q.app W a = b)
  {T : Scheme.{u}} (g : X ⟶ T) (hg : ∀ k, τ k ≫ g = g)

/-- The affine opens of `Y` whose preimage maps into an affine open of `T`. -/
def Good (U : Y.Opens) : Prop :=
  IsAffineOpen U ∧ ∃ V : T.Opens, IsAffineOpen V ∧ q ⁻¹ᵁ U ≤ g ⁻¹ᵁ V

include hsurj hfib hg in
theorem isBasis_good : Opens.IsBasis {U : Y.Opens | Good q g U} := by
  rw [Opens.isBasis_iff_nbhd]
  intro O y hy
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨W, V, hW, hV, hxW, hWV⟩ := exists_nbhd τ (fun _ => True) q hfib
    (fun i z => ⟨i, trivial, rfl⟩) g (fun j _ => hg j) x
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, hUO⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (show q x ∈ W ⊓ O from ⟨hxW, hy⟩)
      (W ⊓ O).isOpen
  refine ⟨U, ⟨hU, V, hV, fun z hz => hWV (hUO hz).1⟩, hyU, fun z hz => (hUO hz).2⟩

/-- The ring map `Γ(T, V) → Γ(Y, U)` on a good affine open. -/
def ringMap (U : Y.Opens) (V : T.Opens) (hUV : q ⁻¹ᵁ U ≤ g ⁻¹ᵁ V) (hU : IsAffineOpen U) :
    Γ(T, V) ⟶ Γ(Y, U) :=
  CommRingCat.ofHom <| factorThrough (g.appLE V (q ⁻¹ᵁ U) hUV).hom (q.app U).hom
    (hinj U hU) (fun t => by
      obtain ⟨a, ha⟩ := hinv U hU (g.appLE V (q ⁻¹ᵁ U) hUV t) (fun k => by
        have h1 : (τ k ≫ g).appLE V (q ⁻¹ᵁ U) ((preimage_le τ q hτq k U).trans
            (fun z hz => hUV hz)) = g.appLE V (q ⁻¹ᵁ U) hUV ≫ secMap τ q hτq k U := by
          rw [secMap, Scheme.Hom.appLE_comp_appLE]
        rw [appLE_congr' (hg k)] at h1
        exact (congrArg (fun φ => φ t) h1).symm)
      exact ⟨a, ha⟩)

theorem ringMap_comp (U : Y.Opens) (V : T.Opens) (hUV : q ⁻¹ᵁ U ≤ g ⁻¹ᵁ V)
    (hU : IsAffineOpen U) :
    ringMap q τ hτq hinj hinv g hg U V hUV hU ≫ q.app U = g.appLE V (q ⁻¹ᵁ U) hUV := by
  ext t
  exact factorThrough_spec _ _ (hinj U hU) _ t

/-- The local factorisation on a good affine open. -/
def localDesc (U : Y.Opens) (V : T.Opens) (hUV : q ⁻¹ᵁ U ≤ g ⁻¹ᵁ V) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) : (U : Scheme) ⟶ T :=
  hU.isoSpec.hom ≫ Spec.map (ringMap q τ hτq hinj hinv g hg U V hUV hU) ≫ hV.fromSpec

theorem restrict_localDesc (U : Y.Opens) (V : T.Opens) (hUV : q ⁻¹ᵁ U ≤ g ⁻¹ᵁ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    q ∣_ U ≫ localDesc q τ hτq hinj hinv g hg U V hUV hU hV = (q ⁻¹ᵁ U).ι ≫ g := by
  rw [localDesc, IsAffineOpen.isoSpec_hom, ← Category.assoc,
    ← Scheme.Opens.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp_assoc,
    ringMap_comp, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, IsAffineOpen.toSpecΓ_fromSpec,
    Scheme.Hom.resLE_comp_ι]

omit [IsAffineHom q] [UniversallyClosed q] in
@[reassoc] theorem restrict_homOfLE {U U' : Y.Opens} (e : U ≤ U') :
    q ∣_ U ≫ Y.homOfLE e = X.homOfLE (q.preimage_mono e) ≫ q ∣_ U' := by
  rw [← cancel_mono U'.ι, Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι, Category.assoc,
    morphismRestrict_ι, Scheme.homOfLE_ι_assoc]

/-- The good affine opens as an index type. -/
def GoodIdx : Type u := {U : Y.Opens // Good q g U}

include hsurj hfib hg in
theorem exists_good (y : Y) : ∃ U : GoodIdx q g, y ∈ U.1 := by
  obtain ⟨U, hU, hyU, -⟩ := (Opens.isBasis_iff_nbhd.mp
    (isBasis_good q τ hsurj hfib g hg)) (show y ∈ (⊤ : Y.Opens) from trivial)
  exact ⟨⟨U, hU⟩, hyU⟩

/-- The cover of `Y` by good affine opens. -/
def goodCover : Y.OpenCover :=
  Scheme.Cover.mkOfCovers (GoodIdx q g) (fun U => (U.1 : Scheme)) (fun U => U.1.ι) (fun y => by
    obtain ⟨U, hU⟩ := exists_good q τ hsurj hfib g hg y
    exact ⟨U, ⟨y, hU⟩, rfl⟩)

instance : Preorder (goodCover q τ hsurj hfib g hg).I₀ :=
  inferInstanceAs (Preorder {U : Y.Opens // Good q g U})

theorem goodCover_le_iff {i j : (goodCover q τ hsurj hfib g hg).I₀} :
    i ≤ j ↔ ((goodCover q τ hsurj hfib g hg).f i).opensRange ≤
      ((goodCover q τ hsurj hfib g hg).f j).opensRange := by
  change i.1 ≤ j.1 ↔ (i.1.ι).opensRange ≤ (j.1.ι).opensRange
  rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]

theorem goodCover_isBasis : Opens.IsBasis
    (Set.range fun i => ((goodCover q τ hsurj hfib g hg).f i).opensRange) := by
  convert isBasis_good q τ hsurj hfib g hg using 1
  ext U
  constructor
  · rintro ⟨i, rfl⟩
    change Good q g (i.1.ι).opensRange
    rw [Scheme.Opens.opensRange_ι]; exact i.2
  · intro hU
    refine ⟨⟨U, hU⟩, ?_⟩
    exact Scheme.Opens.opensRange_ι (X := Y) U

/-- The local factorisation on a good affine open, with the chosen affine target. -/
def descLocal (i : GoodIdx q g) : (i.1 : Scheme) ⟶ T :=
  localDesc q τ hτq hinj hinv g hg i.1 i.2.2.choose i.2.2.choose_spec.2 i.2.1
    i.2.2.choose_spec.1

theorem restrict_descLocal (i : GoodIdx q g) :
    q ∣_ i.1 ≫ descLocal q τ hτq hinj hinv g hg i = (q ⁻¹ᵁ i.1).ι ≫ g :=
  restrict_localDesc q τ hτq hinj hinv g hg _ _ _ _ _

include hsurj in
theorem homOfLE_descLocal {i j : GoodIdx q g} (hle : i.1 ≤ j.1) :
    Y.homOfLE hle ≫ descLocal q τ hτq hinj hinv g hg j = descLocal q τ hτq hinj hinv g hg i := by
  apply ext_restrict q hsurj hinj i.1
  rw [restrict_homOfLE_assoc, restrict_descLocal, restrict_descLocal, Scheme.homOfLE_ι_assoc]

theorem goodCover_trans
    [(goodCover q τ hsurj hfib g hg).LocallyDirected]
    {i j : (goodCover q τ hsurj hfib g hg).I₀} (hij : i ⟶ j) :
    (goodCover q τ hsurj hfib g hg).trans hij =
      Y.homOfLE (show (i : GoodIdx q g).1 ≤ (j : GoodIdx q g).1 from leOfHom hij) := by
  have hw := Scheme.Cover.LocallyDirected.w (𝒰 := goodCover q τ hsurj hfib g hg) hij
  refine (cancel_mono ((goodCover q τ hsurj hfib g hg).f j)).1 (hw.trans ?_)
  exact (Scheme.homOfLE_ι Y _).symm

include hτq hsurj hinj hfib hinv hg in
/-- **Descent.** A `τ`-invariant morphism out of `X` factors through the geometric quotient `q`. -/
theorem exists_desc : ∃ h : Y ⟶ T, q ≫ h = g := by
  letI : (goodCover q τ hsurj hfib g hg).LocallyDirected :=
    .ofIsBasisOpensRange (goodCover_le_iff q τ hsurj hfib g hg)
      (goodCover_isBasis q τ hsurj hfib g hg)
  have hcompat : ∀ {i j : (goodCover q τ hsurj hfib g hg).I₀} (hij : i ⟶ j),
      (goodCover q τ hsurj hfib g hg).trans hij ≫ descLocal q τ hτq hinj hinv g hg j =
        descLocal q τ hτq hinj hinv g hg i := fun {i j} hij =>
    (congrArg (· ≫ descLocal q τ hτq hinj hinv g hg j) (goodCover_trans q τ hsurj hfib g hg hij)).trans
      (homOfLE_descLocal q τ hτq hsurj hinj hinv g hg _)
  let glued := (goodCover q τ hsurj hfib g hg).glueMorphismsOfLocallyDirected
    (fun i => descLocal q τ hτq hinj hinv g hg i) hcompat
  have hmap : ∀ i : GoodIdx q g, i.1.ι ≫ glued = descLocal q τ hτq hinj hinv g hg i := fun i =>
    (goodCover q τ hsurj hfib g hg).map_glueMorphismsOfLocallyDirected _ hcompat i
  have hcov : IsOpenCover (fun i : GoodIdx q g => q ⁻¹ᵁ i.1) := by
    apply IsOpenCover.mk
    rw [eq_top_iff]
    intro x _
    rw [TopologicalSpace.Opens.mem_iSup]
    obtain ⟨U, hU⟩ := exists_good q τ hsurj hfib g hg (q x)
    exact ⟨U, hU⟩
  have key : ∀ i : GoodIdx q g, (q ⁻¹ᵁ i.1).ι ≫ q ≫ glued = (q ⁻¹ᵁ i.1).ι ≫ g := fun i => by
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc, hmap, restrict_descLocal]
  exact ⟨glued, (X.openCoverOfIsOpenCover _ hcov).hom_ext _ _ (fun i => key i)⟩

include hτq hsurj hinj hfib hinv hg in
/-- **A geometric quotient is a categorical quotient** (Mumford, Prop. 0.1, in this form). -/
theorem existsUnique_desc : ∃! h : Y ⟶ T, q ≫ h = g := by
  obtain ⟨h, hh⟩ := exists_desc q τ hτq hsurj hinj hfib hinv g hg
  exact ⟨h, hh, fun h' hh' => ext_of_surjective q hsurj hinj _ _ (hh'.trans hh.symm)⟩

end VasiuICM.GeometricQuotient
