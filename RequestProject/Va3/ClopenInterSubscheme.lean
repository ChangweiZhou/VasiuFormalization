import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import RequestProject.Foundations.FlatQuotientDirected

/-!
# The closed subscheme cut out by a family of open and closed subschemes

For a family `W : ι → X.Opens` of open subschemes of a scheme `X`, `inter W` is the closed subscheme
of `X` defined by the ideal sheaf `⨆ i, ker (W i).ι`. A morphism `g : Z ⟶ X` factors through it as
soon as its range lies in every `W i` (`lift`), and when every `W i` is closed the inclusion of
`inter W` factors through every `W i` (`toW`).

This is the closed piece `𝓜 = ⋂ π_{K₂}⁻¹(V_{K₂})` of the full model of `(G₂,X₂)` used for Va3 6.2.3,
direction 1, in place of an open and closed piece, which does not exist in general at infinite level
(`docs/STEP5_PLAN.md`, OPEN-8).
-/

noncomputable section

namespace VasiuICM.ClopenInter

open AlgebraicGeometry CategoryTheory

universe u

variable {X : Scheme.{u}} {ι : Type*} (W : ι → X.Opens)

/-- The ideal sheaf `⨆ i, ker (W i).ι`. -/
abbrev ideal : X.IdealSheafData := ⨆ i, (W i).ι.ker

/-- The closed subscheme cut out by the family. -/
abbrev inter : Scheme.{u} := (ideal W).subscheme

/-- Its closed immersion into `X`. -/
abbrev interι : inter W ⟶ X := (ideal W).subschemeι


theorem ker_interι : (interι W).ker = ideal W := Scheme.IdealSheafData.ker_subschemeι _

/-- A morphism factoring through an open subscheme has kernel containing that of the inclusion. -/
theorem ker_le_of_range_subset {Z : Scheme.{u}} (U : X.Opens) (g : Z ⟶ X)
    (hg : Set.range g ⊆ (U : Set X)) : U.ι.ker ≤ g.ker := by
  have hfac : IsOpenImmersion.lift U.ι g (by rw [Scheme.Opens.range_ι]; exact hg) ≫ U.ι = g :=
    IsOpenImmersion.lift_fac _ _ _
  rw [← hfac, ← Scheme.IdealSheafData.map_ker, ← Scheme.IdealSheafData.map_bot]
  exact Scheme.IdealSheafData.map_mono _ bot_le

/-- **Universal property**: a morphism whose range lies in every `W i` factors through `inter W`. -/
def lift {Z : Scheme.{u}} (g : Z ⟶ X) (hg : ∀ i, Set.range g ⊆ (W i : Set X)) : Z ⟶ inter W :=
  IsClosedImmersion.lift (interι W) g (by
    rw [ker_interι]; exact iSup_le fun i => ker_le_of_range_subset (W i) g (hg i))

@[reassoc (attr := simp)]
theorem lift_interι {Z : Scheme.{u}} (g : Z ⟶ X) (hg : ∀ i, Set.range g ⊆ (W i : Set X)) :
    lift W g hg ≫ interι W = g :=
  IsClosedImmersion.lift_fac _ _ _

theorem lift_unique {Z : Scheme.{u}} (g : Z ⟶ X) (hg : ∀ i, Set.range g ⊆ (W i : Set X))
    (v : Z ⟶ inter W) (hv : v ≫ interι W = g) : v = lift W g hg := by
  rw [← cancel_mono (interι W), hv, lift_interι]

theorem ker_le_interι (i : ι) : (W i).ι.ker ≤ (interι W).ker := by
  rw [ker_interι]; exact le_iSup (fun i => (W i).ι.ker) i

/-- For a closed member `W i`, the inclusion of `inter W` factors through `W i`. -/
def toW (i : ι) (hc : IsClosed ((W i : X.Opens) : Set X)) : inter W ⟶ (W i : Scheme.{u}) :=
  have : IsClosedImmersion (W i).ι :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact hc)
  IsClosedImmersion.lift (W i).ι (interι W) (ker_le_interι W i)

@[reassoc (attr := simp)]
theorem toW_ι (i : ι) (hc : IsClosed ((W i : X.Opens) : Set X)) :
    toW W i hc ≫ (W i).ι = interι W := by
  have : IsClosedImmersion (W i).ι :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact hc)
  exact IsClosedImmersion.lift_fac _ _ _

theorem range_interι_subset (i : ι) (hc : IsClosed ((W i : X.Opens) : Set X)) :
    Set.range (interι W) ⊆ (W i : Set X) := by
  rw [← toW_ι W i hc, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  exact (Set.image_subset_range _ _).trans (by rw [Scheme.Opens.range_ι])

end VasiuICM.ClopenInter

/-! ## Flatness over a Dedekind base -/

namespace VasiuICM.ClopenInter

open AlgebraicGeometry CategoryTheory

universe u

variable {X : Scheme.{u}} {ι : Type*} (W : ι → X.Opens)

theorem ideal_apply (hc : ∀ i, IsClosed ((W i : X.Opens) : Set X)) (U : X.affineOpens) :
    (ideal W).ideal U = ⨆ i, RingHom.ker ((W i).ι.app U).hom := by
  rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply]
  refine iSup_congr fun i => ?_
  have : IsClosedImmersion (W i).ι :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact hc i)
  exact Scheme.Hom.ker_apply _ U

theorem ideal_apply_single (hc : ∀ i, IsClosed ((W i : X.Opens) : Set X)) (i : ι)
    (U : X.affineOpens) : ((W i).ι.ker).ideal U = RingHom.ker ((W i).ι.app U).hom := by
  have : IsClosedImmersion (W i).ι :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact hc i)
  exact Scheme.Hom.ker_apply _ U

theorem ker_mono {i k : ι} (h : W k ≤ W i) : (W i).ι.ker ≤ (W k).ι.ker :=
  ker_le_of_range_subset (W i) (W k).ι (by rw [Scheme.Opens.range_ι]; exact h)

variable {O : Type u} [CommRing O] [IsDedekindDomain O]

/-- **`inter W` is flat** over a Dedekind base when `X` is and the family is directed downwards. -/
theorem flat_inter [Nonempty ι] (hdir : Directed (· ≥ ·) W)
    (hc : ∀ i, IsClosed ((W i : X.Opens) : Set X)) (g : X ⟶ Spec (CommRingCat.of O)) [hg : Flat g] :
    Flat (interι W ≫ g) := by
  have hcov : ⨆ U : X.affineOpens, ((⟨interι W ⁻¹ᵁ U.1, U.2.preimage _⟩ :
      (inter W).affineOpens) : (inter W).Opens) = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top X, Scheme.Hom.preimage_top]
  refine HasRingHomProperty.of_iSup_eq_top (P := @Flat) _ hcov fun U => ?_
  change RingHom.Flat ((interι W ≫ g).appLE ⊤ (interι W ⁻¹ᵁ U.1) le_top).hom
  rw [← Scheme.Hom.appLE_comp_appLE (interι W) g ⊤ U.1 (interι W ⁻¹ᵁ U.1) (by simp) le_rfl,
    Scheme.Hom.appLE_eq_app, CommRingCat.hom_comp]
  rw [show interι W = (ideal W).subschemeι from rfl, Scheme.IdealSheafData.subschemeι_app,
    CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_assoc]
  refine RingHom.Flat.comp ?_ (RingHom.Flat.of_bijective
    ((ideal W).subschemeObjIso U).commRingCatIsoToRingEquiv.symm.bijective)
  -- transfer to the base ring `O`
  set e := (Scheme.ΓSpecIso (CommRingCat.of O)).commRingCatIsoToRingEquiv
  rw [← (RingHom.Flat.comp_iff_of_bijective_right (g := e.symm.toRingHom) e.symm.bijective)]
  rw [ideal_apply W hc U, RingHom.comp_assoc]
  refine VasiuICM.FlatQuotientDirected.flat_quotient_iSup (R := O) (A := Γ(X, U.1)) _ _ ?_
    (fun i => Γ((W i : Scheme.{u}), (W i).ι ⁻¹ᵁ U.1)) (fun i => ((W i).ι.app U).hom)
    (fun _ => rfl) fun i => ?_
  · intro i j
    obtain ⟨k, hki, hkj⟩ := hdir i j
    refine ⟨k, ?_, ?_⟩
    · show RingHom.ker _ ≤ RingHom.ker _
      rw [← ideal_apply_single W hc i U, ← ideal_apply_single W hc k U]
      exact ker_mono W hki U
    · show RingHom.ker _ ≤ RingHom.ker _
      rw [← ideal_apply_single W hc j U, ← ideal_apply_single W hc k U]
      exact ker_mono W hkj U
  · have : IsClosedImmersion (W i).ι :=
      IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact hc i)
    have hfl := HasRingHomProperty.appLE @Flat ((W i).ι ≫ g) inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨(W i).ι ⁻¹ᵁ U.1, U.2.preimage _⟩ le_top
    rw [← Scheme.Hom.appLE_comp_appLE (W i).ι g ⊤ U.1 ((W i).ι ⁻¹ᵁ U.1) (by simp) le_rfl,
      Scheme.Hom.appLE_eq_app, CommRingCat.hom_comp] at hfl
    rw [← RingHom.comp_assoc]
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective e.symm.bijective) hfl

end VasiuICM.ClopenInter
