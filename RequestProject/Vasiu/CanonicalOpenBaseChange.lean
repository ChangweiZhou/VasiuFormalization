import RequestProject.Vasiu.CanonicalBaseChangeSectionReadback

/-! The canonical adjunction mate for an open cartesian
square is the already constructed actual open base-change isomorphism. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
open Scheme.Modules
variable {X S Y T : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ T)
    (f : Y ⟶ X) (g : T ⟶ S) [IsOpenImmersion f] [IsOpenImmersion g]
    (H : IsPullback q f g p)

/-- The concrete open comparison, with restriction converted to native pullback. -/
def canonicalOpenBaseChangeIso (M : X.Modules) :
    (Scheme.Modules.pullback g).obj ((pushforward p).obj M) ≅
      (pushforward q).obj ((Scheme.Modules.pullback f).obj M) :=
  ((restrictFunctorIsoPullback g).app ((pushforward p).obj M)).symm ≪≫
    openPushforwardPullbackIso p q f g H M

/-- Direct mate computation at the restriction adjunction unit. The only
remaining maps after unit comparison are original restriction maps. -/
theorem canonicalOpenBaseChangeIso_unit (M : X.Modules) :
    (pullbackPushforwardAdjunction g).unit.app ((pushforward p).obj M) ≫
      (pushforward g).map (canonicalOpenBaseChangeIso p q f g H M).hom =
        pushforwardBaseChangeAdjoint p q f g H.w.symm M := by
  ext U s
  change Hom.app (canonicalOpenBaseChangeIso p q f g H M).hom (g ⁻¹ᵁ U)
    (pullbackLocalSection g (L := (pushforward p).obj M) (U := U) s) = _
  rw [AnthropicModuleFramePullback.pullbackLocalSection_openImmersion]
  simp only [canonicalOpenBaseChangeIso,Iso.trans_hom,Iso.symm_hom,
    Hom.comp_app,CategoryTheory.comp_apply]
  have hi := AnthropicModuleFramePullback.iso_inv_hom_app_apply
    ((restrictFunctorIsoPullback g).app ((pushforward p).obj M)) (g ⁻¹ᵁ U)
    (Hom.app ((restrictAdjunction g).unit.app ((pushforward p).obj M)) U s)
  refine (congrArg (fun t => Hom.app (openPushforwardPullbackIso p q f g H M).hom
    (g ⁻¹ᵁ U) t) hi).trans ?_
  simp only [openPushforwardPullbackIso,openPushforwardRestrictionIso,
    Iso.trans_hom,asIso_hom,Hom.comp_app,CategoryTheory.comp_apply,
    pushforward_map_app,restrictAdjunction_unit_app_app]
  change Hom.app ((restrictFunctorIsoPullback f).app M).hom
      (q ⁻¹ᵁ (g ⁻¹ᵁ U))
      (M.presheaf.map _ (M.presheaf.map _ s)) = _
  simp only [pushforwardBaseChangeAdjoint,Hom.comp_app,CategoryTheory.comp_apply,
    pushforward_map_app,pushforwardComp_hom_app_app,pushforwardComp_inv_app_app,
    pushforwardCongr_hom_app_app]
  change Hom.app ((restrictFunctorIsoPullback f).app M).hom
      (q ⁻¹ᵁ (g ⁻¹ᵁ U)) (M.presheaf.map _ (M.presheaf.map _ s)) =
    ((Scheme.Modules.pullback f).obj M).presheaf.map _
      (pullbackLocalSection f (L := M) (U := p ⁻¹ᵁ U) s)
  rw [AnthropicModuleFramePullback.pullbackLocalSection_openImmersion,
    restrictAdjunction_unit_app_app]
  let e := baseChangeSectionPreimageEq p q f g H.w.symm U
  let μ := ((restrictFunctorIsoPullback f).app M).hom
  let t := Hom.app ((restrictAdjunction f).unit.app M) (p ⁻¹ᵁ U) s
  have hn := ConcreteCategory.congr_hom
    (μ.mapPresheaf.naturality (eqToHom e.symm).op) t
  change Hom.app μ (q ⁻¹ᵁ (g ⁻¹ᵁ U))
      ((M.restrict f).presheaf.map (eqToHom e.symm).op t) =
    ((Scheme.Modules.pullback f).obj M).presheaf.map (eqToHom e.symm).op
      (Hom.app μ (f ⁻¹ᵁ (p ⁻¹ᵁ U)) t) at hn
  refine (congrArg (fun v => Hom.app μ (q ⁻¹ᵁ (g ⁻¹ᵁ U)) v) ?_).trans hn
  dsimp only [t]
  simp only [restrictAdjunction_unit_app_app, Scheme.Modules.restrict_map,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact ConcreteCategory.congr_hom
    (M.presheaf.map_comp (homOfLE (f.image_preimage_le (p ⁻¹ᵁ U))).op
      ((f.opensFunctor.map (eqToHom e.symm)).op)) s

theorem pushforwardBaseChangeHom_eq_canonicalOpenBaseChangeIso (M : X.Modules) :
    pushforwardBaseChangeHom p q f g H.w.symm M =
      (canonicalOpenBaseChangeIso p q f g H M).hom := by
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit,
    pushforwardBaseChangeHom_unit,canonicalOpenBaseChangeIso_unit]

instance pushforwardBaseChangeHom_isIso_of_open (M : X.Modules) :
    IsIso (pushforwardBaseChangeHom p q f g H.w.symm M) := by
  rw [pushforwardBaseChangeHom_eq_canonicalOpenBaseChangeIso p q f g H M]
  infer_instance

end VasiuICM
#print axioms VasiuICM.pushforwardBaseChangeHom_isIso_of_open
