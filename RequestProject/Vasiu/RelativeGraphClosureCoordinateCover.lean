import RequestProject.Vasiu.RelativeGraphClosureSourceRelation

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X P S : Scheme.{u}} (p : X ⟶ S) (q : P ⟶ S)
  (U : X.Opens) (a : U.toScheme ⟶ P) (ha : a ≫ q = U.ι ≫ p)
  [QuasiSeparated q] [QuasiCompact U.ι]

/-- The reciprocal source relation forces the SAME graph projection to land
in the genuine target coordinate open above each source chart. -/
theorem relativeGraphClosure_source_le_coordinate_preimage
    {Q : Scheme.{u}} (s : Q ⟶ S) [IsSeparated s]
    (r : P ⟶ Q) (hr : r ≫ s = q)
    (V : X.Opens) (hUV : U ≤ V) (j : V.toScheme ⟶ Q)
    (hj : j ≫ s = V.ι ≫ p) (horiginal : a ≫ r = X.homOfLE hUV ≫ j)
    (Ω : Q.Opens) (jΩ : V.toScheme ⟶ Ω.toScheme) (hjΩ : jΩ ≫ Ω.ι = j) :
    relativeGraphClosureProjection p q U a ha ⁻¹ᵁ V ≤
      relativeGraphClosureToProperFactor p q U a ha ⁻¹ᵁ (r ⁻¹ᵁ Ω) := by
  let π := relativeGraphClosureProjection p q U a ha
  let k := relativeGraphClosureToProperFactor p q U a ha
  let W := π ⁻¹ᵁ V
  have he : W.ι ≫ k ≫ r = (π ∣_ V) ≫ j :=
    relativeGraphClosure_source_relation p q U a ha s r hr V hUV j hj horiginal
  have htop : W.ι ⁻¹ᵁ (k ⁻¹ᵁ (r ⁻¹ᵁ Ω)) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage,← Scheme.Hom.comp_preimage,Category.assoc,he,← hjΩ]
    simp only [Scheme.Hom.comp_preimage,Scheme.Opens.ι_preimage_self]
    simp
  intro x hx
  have hmem : (⟨x,hx⟩ : W) ∈ W.ι ⁻¹ᵁ (k ⁻¹ᵁ (r ⁻¹ᵁ Ω)) := by
    rw [htop]
    trivial
  exact hmem

/-- Actual source-chart coverage, not density of the original chart, proves
coverage by coordinate-open preimages. -/
theorem relativeGraphClosure_coordinate_preimages_cover
    {ι : Type v} (V : ι → X.Opens) (hV : iSup V = ⊤)
    (Ω : ι → P.Opens)
    (h : ∀ i, relativeGraphClosureProjection p q U a ha ⁻¹ᵁ V i ≤
      relativeGraphClosureToProperFactor p q U a ha ⁻¹ᵁ Ω i) :
    (⨆ i, relativeGraphClosureToProperFactor p q U a ha ⁻¹ᵁ Ω i) = ⊤ := by
  apply top_unique
  calc
    ⊤ = relativeGraphClosureProjection p q U a ha ⁻¹ᵁ (⨆ i, V i) := by rw [hV]; simp
    _ = ⨆ i, relativeGraphClosureProjection p q U a ha ⁻¹ᵁ V i := by
      ext x
      simp
    _ ≤ _ := iSup_mono h

end VasiuICM
#print axioms VasiuICM.relativeGraphClosure_source_le_coordinate_preimage
#print axioms VasiuICM.relativeGraphClosure_coordinate_preimages_cover
