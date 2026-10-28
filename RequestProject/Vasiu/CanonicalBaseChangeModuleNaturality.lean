import RequestProject.Vasiu.CanonicalBaseChangePasting

/-! Canonical BC is natural in the ACTUAL module sheaf;
its isomorphism property transfers along any genuine module-sheaf iso. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules
variable {X S Y T : Scheme.{u}}
    (p : X ⟶ S) (q : Y ⟶ T) (f : Y ⟶ X) (g : T ⟶ S)
    (h : f ≫ p = q ≫ g)

/-- Both vertical maps are the literal functorial images of μ. -/
theorem pushforwardBaseChangeHom_naturality {M N : X.Modules} (μ : M ⟶ N) :
    (Scheme.Modules.pullback g).map ((pushforward p).map μ) ≫
        pushforwardBaseChangeHom p q f g h N =
      pushforwardBaseChangeHom p q f g h M ≫
        (pushforward q).map ((Scheme.Modules.pullback f).map μ) := by
  apply pullback_hom_ext g
  intro U s
  simp only [Hom.comp_app,CategoryTheory.comp_apply,pushforward_map_app]
  rw [← pullbackLocalSection_app,
    pushforwardBaseChangeHom_pullbackLocalSection,
    pushforwardBaseChangeHom_pullbackLocalSection]
  let e := baseChangeSectionPreimageEq p q f g h U
  change sectionTransport ((Scheme.Modules.pullback f).obj N) e
      (pullbackLocalSection f (L := N) (U := p ⁻¹ᵁ U)
        (Hom.app μ (p ⁻¹ᵁ U) (s : Γ(M,p ⁻¹ᵁ U)))) =
    Hom.app ((Scheme.Modules.pullback f).map μ) (q ⁻¹ᵁ (g ⁻¹ᵁ U))
      (sectionTransport ((Scheme.Modules.pullback f).obj M) e
        (pullbackLocalSection f (L := M) (U := p ⁻¹ᵁ U) (s : Γ(M,p ⁻¹ᵁ U))))
  rw [sectionTransport_hom,pullbackLocalSection_app]

/-- No identification of chosen divisor isomorphisms is required: actual
module naturality alone transports canonical BC invertibility. -/
theorem pushforwardBaseChangeHom_isIso_iff_of_moduleIso
    {M N : X.Modules} (J : M ≅ N) :
    IsIso (pushforwardBaseChangeHom p q f g h M) ↔
      IsIso (pushforwardBaseChangeHom p q f g h N) := by
  have hn := pushforwardBaseChangeHom_naturality p q f g h J.hom
  calc
    IsIso (pushforwardBaseChangeHom p q f g h M) ↔
        IsIso (pushforwardBaseChangeHom p q f g h M ≫
          (pushforward q).map ((Scheme.Modules.pullback f).map J.hom)) :=
      (isIso_comp_right_iff _ _).symm
    _ ↔ IsIso ((Scheme.Modules.pullback g).map ((pushforward p).map J.hom) ≫
        pushforwardBaseChangeHom p q f g h N) := by rw [hn]
    _ ↔ IsIso (pushforwardBaseChangeHom p q f g h N) := isIso_comp_left_iff _ _

end VasiuICM
#print axioms VasiuICM.pushforwardBaseChangeHom_naturality
#print axioms VasiuICM.pushforwardBaseChangeHom_isIso_iff_of_moduleIso
