-- Canonical BC pasting on actual shared
-- schemes. No cohomological hypothesis, no arbitrary divisor isomorphism.
import RequestProject.Vasiu.CanonicalBaseChangeSectionReadback
import RequestProject.Vasiu.PullbackCompositionSectionInverse

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

/-- Explicit equality-open restriction, only to keep the pasting chase small. -/
def sectionTransport {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens}
    (e : U = V) (s : Γ(M,U)) : Γ(M,V) :=
  M.presheaf.map (eqToHom e.symm).op s

@[simp] theorem sectionTransport_refl {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) (s : Γ(M,U)) : sectionTransport M rfl s = s := by
  simp only [sectionTransport,eqToHom_refl,CategoryTheory.op_id,M.presheaf.map_id,
    CategoryTheory.id_apply]

theorem sectionTransport_trans {X : Scheme.{u}} (M : X.Modules)
    {U V W : X.Opens} (e : U = V) (e' : V = W) (s : Γ(M,U)) :
    sectionTransport M e' (sectionTransport M e s) = sectionTransport M (e.trans e') s := by
  subst V
  subst W
  simp only [sectionTransport_refl]

theorem sectionTransport_hom {X : Scheme.{u}} {M N : X.Modules}
    (μ : M ⟶ N) {U V : X.Opens} (e : U = V) (s : Γ(M,U)) :
    Hom.app μ V (sectionTransport M e s) =
      sectionTransport N e (Hom.app μ U s) := by
  subst V
  simp only [sectionTransport_refl]

theorem sectionTransport_pullback {X Y : Scheme.{u}} (a : Y ⟶ X)
    (M : X.Modules) {U V : X.Opens} (e : U = V) (s : Γ(M,U)) :
    pullbackLocalSection a (sectionTransport M e s) =
      sectionTransport ((Scheme.Modules.pullback a).obj M)
        (congrArg (fun W => a ⁻¹ᵁ W) e) (pullbackLocalSection a s) := by
  subst V
  simp only [sectionTransport_refl]

variable {X S Y T Z B : Scheme.{u}}
  (p : X ⟶ S) (q : Y ⟶ T) (f : Y ⟶ X) (g : T ⟶ S)
  (r : Z ⟶ B) (a : Z ⟶ Y) (b : B ⟶ T)
  (h1 : f ≫ p = q ≫ g) (h2 : a ≫ q = r ≫ b)

def baseChangePastingSquare : (a ≫ f) ≫ p = r ≫ (b ≫ g) := by
  calc
    (a ≫ f) ≫ p = a ≫ (f ≫ p) := Category.assoc _ _ _
    _ = a ≫ (q ≫ g) := by rw [h1]
    _ = (a ≫ q) ≫ g := (Category.assoc _ _ _).symm
    _ = (r ≫ b) ≫ g := by rw [h2]
    _ = r ≫ (b ≫ g) := Category.assoc _ _ _

/-- Canonical base change for the outer square equals the pasted canonical
maps, with BOTH native pullback-composition isomorphisms displayed. -/
theorem pushforwardBaseChangeHom_pasting (M : X.Modules) :
    pushforwardBaseChangeHom p r (a ≫ f) (b ≫ g)
        (baseChangePastingSquare p q f g r a b h1 h2) M =
      (Scheme.Modules.pullbackComp b g).inv.app ((Scheme.Modules.pushforward p).obj M) ≫
        (Scheme.Modules.pullback b).map (pushforwardBaseChangeHom p q f g h1 M) ≫
        pushforwardBaseChangeHom q r a b h2 ((Scheme.Modules.pullback f).obj M) ≫
        (Scheme.Modules.pushforward r).map ((Scheme.Modules.pullbackComp a f).hom.app M) := by
  apply pullback_hom_ext (b ≫ g)
  intro U s
  simp only [Hom.comp_app,CategoryTheory.comp_apply,Scheme.Modules.pushforward_map_app]
  simp only [Scheme.Hom.comp_preimage]
  rw [pullbackComp_inv_app_pullbackLocalSection]
  let PF := (Scheme.Modules.pushforward p).obj M
  let F := (Scheme.Modules.pullback f).obj M
  let AF := (Scheme.Modules.pullback a).obj F
  let C := (Scheme.Modules.pullback (a ≫ f)).obj M
  let μ : AF ⟶ C := (Scheme.Modules.pullbackComp a f).hom.app M
  let β1 := pushforwardBaseChangeHom p q f g h1 M
  let β2 := pushforwardBaseChangeHom q r a b h2 F
  let t : Γ((Scheme.Modules.pullback g).obj PF,g ⁻¹ᵁ U) :=
    pullbackLocalSection g (L := PF) (U := U) s
  let e1 := baseChangeSectionPreimageEq p q f g h1 U
  let e2 := baseChangeSectionPreimageEq q r a b h2 (g ⁻¹ᵁ U)
  let eA := congrArg (fun W => a ⁻¹ᵁ W) e1
  let eO := eA.trans e2
  let sf : Γ(F,f ⁻¹ᵁ (p ⁻¹ᵁ U)) :=
    pullbackLocalSection f (L := M) (U := p ⁻¹ᵁ U) (s : Γ(M,p ⁻¹ᵁ U))
  let s1 : Γ((Scheme.Modules.pushforward q).obj F,g ⁻¹ᵁ U) :=
    sectionTransport F e1 sf
  have hNat :
      Hom.app ((Scheme.Modules.pullback b).map β1) (b ⁻¹ᵁ (g ⁻¹ᵁ U))
        (pullbackLocalSection b (L := (Scheme.Modules.pullback g).obj PF)
          (U := g ⁻¹ᵁ U) t) =
      pullbackLocalSection b (L := (Scheme.Modules.pushforward q).obj F)
        (U := g ⁻¹ᵁ U) (Hom.app β1 (g ⁻¹ᵁ U) t) :=
    (pullbackLocalSection_app b β1 t).symm
  have hFirst : Hom.app β1 (g ⁻¹ᵁ U) t = s1 :=
    pushforwardBaseChangeHom_pullbackLocalSection p q f g h1 M U s
  have hInner :
      Hom.app ((Scheme.Modules.pullback b).map β1) (b ⁻¹ᵁ (g ⁻¹ᵁ U))
        (pullbackLocalSection b (L := (Scheme.Modules.pullback g).obj PF)
          (U := g ⁻¹ᵁ U) t) =
      pullbackLocalSection b (L := (Scheme.Modules.pushforward q).obj F)
        (U := g ⁻¹ᵁ U) s1 :=
    hNat.trans (congrArg
      (fun z : Γ((Scheme.Modules.pushforward q).obj F,g ⁻¹ᵁ U) =>
        pullbackLocalSection b (L := (Scheme.Modules.pushforward q).obj F)
          (U := g ⁻¹ᵁ U) z) hFirst)
  have hSecond : Hom.app β2 (b ⁻¹ᵁ (g ⁻¹ᵁ U))
      (pullbackLocalSection b (L := (Scheme.Modules.pushforward q).obj F)
        (U := g ⁻¹ᵁ U) s1) =
      sectionTransport AF e2
        (pullbackLocalSection a (L := F) (U := q ⁻¹ᵁ (g ⁻¹ᵁ U)) s1) :=
    pushforwardBaseChangeHom_pullbackLocalSection q r a b h2 F (g ⁻¹ᵁ U) s1
  have hMid := (congrArg (fun z => Hom.app β2 (b ⁻¹ᵁ (g ⁻¹ᵁ U)) z) hInner).trans hSecond
  have hTail := congrArg
    (fun z => Hom.app μ (r ⁻¹ᵁ (b ⁻¹ᵁ (g ⁻¹ᵁ U))) z) hMid
  refine Eq.trans ?_ hTail.symm
  have hOuter :
      Hom.app (pushforwardBaseChangeHom p r (a ≫ f) (b ≫ g)
        (baseChangePastingSquare p q f g r a b h1 h2) M) (b ⁻¹ᵁ (g ⁻¹ᵁ U))
          (pullbackLocalSection (b ≫ g) (L := PF) (U := U) s) =
      sectionTransport C eO
        (pullbackLocalSection (a ≫ f) (L := M) (U := p ⁻¹ᵁ U) (s : Γ(M,p ⁻¹ᵁ U))) :=
    pushforwardBaseChangeHom_pullbackLocalSection p r (a ≫ f) (b ≫ g)
      (baseChangePastingSquare p q f g r a b h1 h2) M U s
  refine hOuter.trans ?_
  change sectionTransport C eO (pullbackLocalSection (a ≫ f) (s : Γ(M,p ⁻¹ᵁ U))) =
    Hom.app μ (r ⁻¹ᵁ (b ⁻¹ᵁ (g ⁻¹ᵁ U)))
      (sectionTransport AF e2 (pullbackLocalSection a (sectionTransport F e1 sf)))
  rw [sectionTransport_pullback,sectionTransport_trans,sectionTransport_hom]
  congr 1
  exact (AnthropicModuleFramePullback.pullbackComp_hom_app_app_pullbackLocalSection
    a f M (p ⁻¹ᵁ U) (s : Γ(M,p ⁻¹ᵁ U))).symm

end VasiuICM

#print axioms VasiuICM.pushforwardBaseChangeHom_pasting

#print axioms VasiuICM.pushforwardBaseChangeHom_pasting
