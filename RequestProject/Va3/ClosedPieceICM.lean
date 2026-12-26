import RequestProject.Va3.ClosedPieceLevelCompat
import RequestProject.Va3.ShimuraPrimeToPTower
import RequestProject.Va3.Definition323Lemma623

/-!
# Va3 6.2.3, direction 1: `ExistsICM` for `(G₁,X₁,H₁,v₁)` from a full model of `(G₂,X₂)` over `O_(v₁)`

`existsICM_of_closedPiece`: the closed piece of a full model `C` of `(G₂,X₂)` over `O_(v₁)`, built from
the prime-to-`p` tower `P₁` of `Q₁` whose levels are the levels `H₁ × K` of `Q₁`, is an integral canonical
model of `Sh_{H₁}(G₁,X₁)` in the sense of `IsIntegralCanonicalModelOf`: the generic fibre of each level
is `Sh_{H₁ × K}(G₁,X₁)` over `Frac O_(v₁)` (`levelGenericIso`, `P₁.levelIso`).

This is transfer item 6 up to one input that the repository does not have: a full model of `(G₂,X₂)`
over `O_(v₁)`. `ExistsICM B Q₂` gives one over `O_(v₂)`, and its base change along the étale map
`O_(v₂) → O_(v₁)` ([Mi3, 4.7]) is not formalized (recorded as OPEN-10).
-/

noncomputable section

namespace VasiuICM.Va3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FiniteLevel ICMGeometry
  ICMGeometry.FullPrimeToPSourceConclusion ClosedPieceModel

private theorem eqToHom_genericFibreStruct {O : Type} [CommRing O] {X : Scheme.{0}}
    {g g' : X ⟶ baseScheme O} (h : g = g') :
    eqToHom (congrArg genericFibre h) ≫ genericFibreStruct g' = genericFibreStruct g := by
  subst h; simp

private theorem over_comp {A B' C' D E' L : Scheme.{0}} (e₁ : A ≅ B') (e₂ : B' ≅ C') (e₃ : C' ≅ D)
    (e₄ : D ≅ E') {s₀ : A ⟶ L} {s₁ : B' ⟶ L} {s₂ : C' ⟶ L} {s₃ : D ⟶ L} {s₄ : E' ⟶ L}
    (h1 : e₁.hom ≫ s₁ = s₀) (h2 : e₂.hom ≫ s₂ = s₁) (h3 : e₃.hom ≫ s₃ = s₂) (h4 : e₄.hom ≫ s₄ = s₃) :
    (e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄).hom ≫ s₄ = s₀ := by
  simp only [Iso.trans_hom, Category.assoc, h4, h3, h2, h1]

variable {S : ShimuraDatumBoundary.{0}} (B : ShimuraTowerBoundary S) {p : ℕ} {hp : p.Prime}
  (Q₁ : Quadruple p hp S)

private theorem eqToHom_shimura_struct {H H' : FiniteAdelicLevel Q₁.group} (h : H = H') :
    eqToHom (congrArg (fun H => (B.genericShimuraVariety Q₁.group H Q₁.datum _ Q₁.prime).carrier) h) ≫
        (B.genericShimuraVariety Q₁.group H' Q₁.datum _ Q₁.prime).structureMorphism =
      (B.genericShimuraVariety Q₁.group H Q₁.datum _ Q₁.prime).structureMorphism := by
  subst h; simp

/-- **`ExistsICM` for `Q₁` from a full model of `(G₂,X₂)` over `O_(v₁)` and the tower of `Q₁`.** -/
theorem existsICM_of_closedPiece [IsDiscreteValuationRing Q₁.O] [IsTopologicalGroup Q₁.AwayPoints]
    [TotallyDisconnectedSpace Q₁.AwayPoints]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (C : FullPrimeToPSourceConclusion Γ
      (B.toModelGeometryBoundary.healthyRegularTestClass (S.reflexField Q₁.datum) Q₁.prime))
    (P₁ : PrimeToPShimuraTower B Q₁.group Q₁.datum Q₁.prime Q₁.AwayPoints)
    (hlev : ∀ K, P₁.level K = productLevel Q₁.level K.toSubgroup)
    {ϕ : Q₁.AwayPoints →* Γ} {ψ : P₁.model ⟶ C.model} (I : Inputs C ϕ P₁.levels ψ)
    (base₁ : CompactOpenSubgroup Q₁.AwayPoints)
    (hbase : base₁.toSubgroup.map ϕ ≤ C.baseLevel.toSubgroup)
    (genericDense : ∀ {Y : Scheme.{0}} (fY : Y ⟶ baseScheme Q₁.O),
      (B.toModelGeometryBoundary.healthyRegularTestClass (S.reflexField Q₁.datum) Q₁.prime).IsHealthyRegular fY →
        DenseRange (genericFibreProj fY).base)
    (hsurj : Surjective (structureMorphism C ψ)) :
    ExistsICM B.toModelGeometryBoundary Q₁ := by
  refine ⟨closedPieceFullModel I base₁ hbase genericDense hsurj, ⟨?_⟩⟩
  exact
    { levelGenericIso := fun K =>
        eqToIso (congrArg genericFibre (structMor_levels I K)) ≪≫ levelGenericIso I (emb I K).2 ≪≫
          P₁.levelIso K ≪≫
          eqToIso (congrArg (fun H => (B.genericShimuraVariety Q₁.group H Q₁.datum _ Q₁.prime).carrier)
            (hlev K))
      levelGenericIso_over := fun K =>
        over_comp _ _ _ _ (eqToHom_genericFibreStruct (structMor_levels I K))
          (levelGenericIso_over I (emb I K).2) (P₁.levelIso_over K) (eqToHom_shimura_struct B Q₁ (hlev K)) }

end VasiuICM.Va3
