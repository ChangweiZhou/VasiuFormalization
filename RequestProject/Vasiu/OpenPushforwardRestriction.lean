import RequestProject.Vasiu.OpenImmersionPullbackTop

/-! Actual sheaf-level open base-change.
This is the missing geometric comparison for descending affine pushforward
quasicoherence on a non-affine base. No cohomological assumptions. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
variable {X S Y T : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ T)
    (f : Y ⟶ X) (g : T ⟶ S) [IsOpenImmersion f] [IsOpenImmersion g]
    (H : IsPullback q f g p)

/-- All-open scalar compatibility, with the exact equality-open transport. -/
theorem openPullback_restriction_scalar (W : T.Opens) :
    (g.appIso W).inv ≫ p.app (g ''ᵁ W) ≫
        X.presheaf.map (eqToHom
          (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W)).op =
      q.app W ≫ (f.appIso (q ⁻¹ᵁ W)).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simp only [Category.assoc, Scheme.Hom.app_eq_appLE, Scheme.Hom.appIso_hom',
    Scheme.Hom.map_appLE, Scheme.Hom.appLE_comp_appLE, H.w]

/-- Restriction of native pushforward to an open is actual pushforward of
restriction along the cartesian open immersion. -/
def openPushforwardRestrictionHom (M : X.Modules) :
    ((Scheme.Modules.pushforward p).obj M).restrict g ⟶
      (Scheme.Modules.pushforward q).obj (M.restrict f) where
  val :=
    { app W := ConcreteCategory.ofHom (C := ModuleCat Γ(T,W.unop))
        { toFun := M.presheaf.map (eqToHom
            (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W.unop)).op
          map_add' := fun x y => map_add _ x y
          map_smul' := by
            intro r s
            change M.presheaf.map (eqToHom
                (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W.unop)).op
                (@SMul.smul Γ(X,p ⁻¹ᵁ g ''ᵁ W.unop) Γ(M,p ⁻¹ᵁ g ''ᵁ W.unop) inferInstance
                  (p.app (g ''ᵁ W.unop) ((g.appIso W.unop).inv r)) s) =
              @SMul.smul Γ(X,f ''ᵁ (q ⁻¹ᵁ W.unop)) Γ(M,f ''ᵁ (q ⁻¹ᵁ W.unop)) inferInstance
                ((f.appIso (q ⁻¹ᵁ W.unop)).inv (q.app W.unop r)) _
            refine (Scheme.Modules.map_smul M (eqToHom
              (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W.unop))
              (p.app (g ''ᵁ W.unop) ((g.appIso W.unop).inv r))
              (s : Γ(M,p ⁻¹ᵁ g ''ᵁ W.unop))).trans ?_
            congr 1
            exact ConcreteCategory.congr_hom
              (openPullback_restriction_scalar p q f g H W.unop) r }
      naturality {A B} i := by
        ext s
        change M.presheaf.map _ (M.presheaf.map _ s) =
          M.presheaf.map _ (M.presheaf.map _ s)
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl }

instance openPushforwardRestrictionHom_isIso (M : X.Modules) :
    IsIso (openPushforwardRestrictionHom p q f g H M) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro W
  change IsIso (M.presheaf.map (eqToHom
    (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W)).op)
  infer_instance

/-- Native open base-change iso, before replacing restrict with pullback. -/
def openPushforwardRestrictionIso (M : X.Modules) :
    ((Scheme.Modules.pushforward p).obj M).restrict g ≅
      (Scheme.Modules.pushforward q).obj (M.restrict f) :=
  asIso (openPushforwardRestrictionHom p q f g H M)

/-- Actual native pullback version, ready to compose with the original
identity-divisor pullback isomorphism under open basechange. -/
def openPushforwardPullbackIso (M : X.Modules) :
    ((Scheme.Modules.pushforward p).obj M).restrict g ≅
      (Scheme.Modules.pushforward q).obj ((Scheme.Modules.pullback f).obj M) :=
  openPushforwardRestrictionIso p q f g H M ≪≫
    (Scheme.Modules.pushforward q).mapIso ((restrictFunctorIsoPullback f).app M)

end VasiuICM
#print axioms VasiuICM.openPullback_restriction_scalar
#print axioms VasiuICM.openPushforwardRestrictionIso
#print axioms VasiuICM.openPushforwardPullbackIso
