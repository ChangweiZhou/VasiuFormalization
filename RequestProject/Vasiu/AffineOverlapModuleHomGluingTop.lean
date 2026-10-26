import RequestProject.Vasiu.AffineOverlapModuleHomGluing

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
private theorem originalApp_eq_of_sameOpen_restriction
    {X : Scheme.{u}} (M N : X.Modules) (U W : X.Opens)
    (φ : M.restrict U.ι ⟶ N.restrict U.ι) (hWU : W ≤ U) (e : W = U)
    (a : Γ(N,U)) (s : Γ(M,U))
    (h : N.presheaf.map (homOfLE hWU).op a =
      openModuleHomApp M N U W φ hWU (M.presheaf.map (homOfLE hWU).op s)) :
    a = openModuleHomApp M N U U φ le_rfl s := by
  subst W
  have he : homOfLE hWU = 𝟙 U := Subsingleton.elim _ _
  simpa only [he, op_id, CategoryTheory.Functor.map_id,
    ConcreteCategory.id_apply] using h

variable {X : Scheme.{u}} (M N : X.Modules) {U V : X.Opens}
  (hUV : IsAffineOpen (U ⊓ V))
  [IsIso ((M.restrict hUV.fromSpec).fromTildeΓ)]
  (φ : M.restrict U.ι ⟶ N.restrict U.ι)
  (ψ : M.restrict V.ι ⟶ N.restrict V.ι)
  (hcompat : ∀ s : Γ(M,U ⊓ V),
    openModuleHomApp M N U (U ⊓ V) φ inf_le_left s =
      openModuleHomApp M N V (U ⊓ V) ψ inf_le_right s)
  (hcover : U ⊔ V = ⊤)

theorem glueModuleHomsOfAffineOverlap_top_left (s : Γ(M,U)) :
    Scheme.Modules.Hom.app (glueModuleHomsOfAffineOverlap M N hUV φ ψ hcompat hcover) U s =
      openModuleHomApp M N U U φ le_rfl s := by
  have h := glueModuleHomsOfAffineOverlap_left M N hUV φ ψ hcompat hcover U s
  exact originalApp_eq_of_sameOpen_restriction M N U (U ⊓ U) φ inf_le_left
    (inf_idem U) _ s h

theorem glueModuleHomsOfAffineOverlap_top_right (s : Γ(M,V)) :
    Scheme.Modules.Hom.app (glueModuleHomsOfAffineOverlap M N hUV φ ψ hcompat hcover) V s =
      openModuleHomApp M N V V ψ le_rfl s := by
  have h := glueModuleHomsOfAffineOverlap_right M N hUV φ ψ hcompat hcover V s
  exact originalApp_eq_of_sameOpen_restriction M N V (V ⊓ V) ψ inf_le_left
    (inf_idem V) _ s h
end VasiuICM
#print axioms VasiuICM.glueModuleHomsOfAffineOverlap_top_left
#print axioms VasiuICM.glueModuleHomsOfAffineOverlap_top_right
