/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
New canonical pullback-evaluation coherence, using the compositor producer
retained from anthropics/fermats-last-theorem at
6e837e75355538c7f80bab5b956861e86c4eacc2.
Source-only preparation, 2026-10-09; no compiler has run on this module.
See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
import RequestProject.Reuse.AnthropicPullbackChain

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

universe u
noncomputable section

namespace AnthropicPullbackChain

/-- Pullback across an actual commuting evaluation square. -/
def evaluationSquareIso {S S' P P' : Scheme.{u}}
    (ρ : S' ⟶ S) (σ : S ⟶ P) (σ' : S' ⟶ P') (v : P' ⟶ P)
    (e : σ' ≫ v = ρ ≫ σ) :
    Scheme.Modules.pullback σ ⋙ Scheme.Modules.pullback ρ ≅
      Scheme.Modules.pullback v ⋙ Scheme.Modules.pullback σ' :=
  chainIso ρ σ (σ' ≫ v) e.symm ≪≫ (Scheme.Modules.pullbackComp σ' v).symm

/-- Coherence for one side of an evaluated comparison. -/
theorem evaluationSquareIso_chain {S S' P P' G : Scheme.{u}}
    (ρ : S' ⟶ S) (σ : S ⟶ P) (σ' : S' ⟶ P') (v : P' ⟶ P)
    (e : σ' ≫ v = ρ ≫ σ)
    (p : P ⟶ G) (p' : P' ⟶ G) (a : S ⟶ G) (a' : S' ⟶ G)
    (hp : σ ≫ p = a) (hp' : σ' ≫ p' = a')
    (hvp : v ≫ p = p') (hρa : ρ ≫ a = a') (L : G.Modules) :
    (Scheme.Modules.pullback ρ).map ((chainIso σ p a hp).hom.app L) ≫
        (chainIso ρ a a' hρa).hom.app L =
      (evaluationSquareIso ρ σ σ' v e).hom.app ((Scheme.Modules.pullback p).obj L) ≫
        (Scheme.Modules.pullback σ').map ((chainIso v p p' hvp).hom.app L) ≫
        (chainIso σ' p' a' hp').hom.app L := by
  rw [chainIso_assoc_named ρ σ p (σ' ≫ v) a a' e.symm hp hρa
    (by rw [Category.assoc, hvp, hp']) L]
  rw [chainIso_assoc σ' v p p' a' hvp hp' L]
  simp only [evaluationSquareIso, Iso.trans_hom, NatTrans.comp_app,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id_app_assoc]

/-- Evaluate a comparison along σ and identify its two actual endpoints. -/
def evaluatedIso {S P G : Scheme.{u}} (σ : S ⟶ P)
    (p q : P ⟶ G) (a b : S ⟶ G) (hp : σ ≫ p = a) (hq : σ ≫ q = b)
    (L : G.Modules)
    (Ψ : (Scheme.Modules.pullback p).obj L ≅ (Scheme.Modules.pullback q).obj L) :
    (Scheme.Modules.pullback a).obj L ≅ (Scheme.Modules.pullback b).obj L :=
  ((chainIso σ p a hp).app L).symm ≪≫
    (Scheme.Modules.pullback σ).mapIso Ψ ≪≫ (chainIso σ q b hq).app L

@[reassoc] theorem chainIso_hom_comp_evaluatedIso {S P G : Scheme.{u}} (σ : S ⟶ P)
    (p q : P ⟶ G) (a b : S ⟶ G) (hp : σ ≫ p = a) (hq : σ ≫ q = b)
    (L : G.Modules)
    (Ψ : (Scheme.Modules.pullback p).obj L ≅ (Scheme.Modules.pullback q).obj L) :
    (chainIso σ p a hp).hom.app L ≫ (evaluatedIso σ p q a b hp hq L Ψ).hom =
      (Scheme.Modules.pullback σ).map Ψ.hom ≫ (chainIso σ q b hq).hom.app L := by
  simp only [evaluatedIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.app_inv, Iso.app_hom, Category.assoc, Iso.hom_inv_id_app_assoc]

/-- A proved compatibility of comparisons transports through a proved
commuting evaluation square. This is a generic categorical assembly lemma;
the group consumer supplies its already proved geometric and differential
equalities, so no compatibility is an input to the group endpoint. -/
theorem evaluatedIso_naturality {S S' P P' G : Scheme.{u}}
    (ρ : S' ⟶ S) (σ : S ⟶ P) (σ' : S' ⟶ P') (v : P' ⟶ P)
    (e : σ' ≫ v = ρ ≫ σ)
    (p q : P ⟶ G) (p' q' : P' ⟶ G)
    (a b : S ⟶ G) (a' b' : S' ⟶ G)
    (hp : σ ≫ p = a) (hq : σ ≫ q = b)
    (hp' : σ' ≫ p' = a') (hq' : σ' ≫ q' = b')
    (hvp : v ≫ p = p') (hvq : v ≫ q = q')
    (hρa : ρ ≫ a = a') (hρb : ρ ≫ b = b') (L : G.Modules)
    (Ψ : (Scheme.Modules.pullback p).obj L ≅ (Scheme.Modules.pullback q).obj L)
    (Ψ' : (Scheme.Modules.pullback p').obj L ≅ (Scheme.Modules.pullback q').obj L)
    (hΨ : (chainIso v p p' hvp).hom.app L ≫ Ψ'.hom =
      (Scheme.Modules.pullback v).map Ψ.hom ≫ (chainIso v q q' hvq).hom.app L) :
    (Scheme.Modules.pullback ρ).map (evaluatedIso σ p q a b hp hq L Ψ).hom ≫
        (chainIso ρ b b' hρb).hom.app L =
      (chainIso ρ a a' hρa).hom.app L ≫
        (evaluatedIso σ' p' q' a' b' hp' hq' L Ψ').hom := by
  let E := evaluationSquareIso ρ σ σ' v e
  let F := Scheme.Modules.pullback ρ
  let H := Scheme.Modules.pullback σ'
  let cbp := (chainIso σ p a hp).hom.app L
  let cbq := (chainIso σ q b hq).hom.app L
  let ccp := (chainIso σ' p' a' hp').hom.app L
  let ccq := (chainIso σ' q' b' hq').hom.app L
  let cvp := (chainIso v p p' hvp).hom.app L
  let cvq := (chainIso v q q' hvq).hom.app L
  let cap := (chainIso ρ a a' hρa).hom.app L
  let caq := (chainIso ρ b b' hρb).hom.app L
  let EB := (evaluatedIso σ p q a b hp hq L Ψ).hom
  let EC := (evaluatedIso σ' p' q' a' b' hp' hq' L Ψ').hom
  have Kp : F.map cbp ≫ cap = E.hom.app _ ≫ H.map cvp ≫ ccp :=
    evaluationSquareIso_chain ρ σ σ' v e p p' a a' hp hp' hvp hρa L
  have Kq : F.map cbq ≫ caq = E.hom.app _ ≫ H.map cvq ≫ ccq :=
    evaluationSquareIso_chain ρ σ σ' v e q q' b b' hq hq' hvq hρb L
  have EBp : cbp ≫ EB = (Scheme.Modules.pullback σ).map Ψ.hom ≫ cbq :=
    chainIso_hom_comp_evaluatedIso σ p q a b hp hq L Ψ
  have ECp : ccp ≫ EC = H.map Ψ'.hom ≫ ccq :=
    chainIso_hom_comp_evaluatedIso σ' p' q' a' b' hp' hq' L Ψ'
  have N : F.map ((Scheme.Modules.pullback σ).map Ψ.hom) ≫ E.hom.app _ =
      E.hom.app _ ≫ H.map ((Scheme.Modules.pullback v).map Ψ.hom) :=
    E.hom.naturality Ψ.hom
  change F.map EB ≫ caq = cap ≫ EC
  apply (cancel_epi (F.map cbp)).1
  calc
    F.map cbp ≫ (F.map EB ≫ caq) =
        F.map ((Scheme.Modules.pullback σ).map Ψ.hom) ≫ (F.map cbq ≫ caq) := by
      rw [← Category.assoc, ← Functor.map_comp, EBp, Functor.map_comp, Category.assoc]
    _ = F.map ((Scheme.Modules.pullback σ).map Ψ.hom) ≫
        E.hom.app _ ≫ H.map cvq ≫ ccq := by rw [Kq]
    _ = E.hom.app _ ≫ H.map ((Scheme.Modules.pullback v).map Ψ.hom) ≫
        H.map cvq ≫ ccq := by rw [← Category.assoc _ _ (H.map cvq ≫ ccq), N, Category.assoc]
    _ = E.hom.app _ ≫ H.map cvp ≫ H.map Ψ'.hom ≫ ccq := by
      rw [← Category.assoc (H.map _) (H.map _) ccq, ← Functor.map_comp,
        ← hΨ, Functor.map_comp, Category.assoc]
    _ = E.hom.app _ ≫ H.map cvp ≫ ccp ≫ EC := by rw [ECp]
    _ = (F.map cbp ≫ cap) ≫ EC := by rw [Kp]; simp only [Category.assoc]
    _ = F.map cbp ≫ (cap ≫ EC) := Category.assoc _ _ _

end AnthropicPullbackChain

end
