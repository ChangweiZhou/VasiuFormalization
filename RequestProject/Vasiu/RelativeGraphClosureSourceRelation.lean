import RequestProject.Vasiu.RelativeGraphClosureChart
import RequestProject.Vasiu.SchematicImageDominance
import RequestProject.Vasiu.SchematicDenseSeparatedEquality

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X P Q S : Scheme.{u}} (p : X ⟶ S) (q : P ⟶ S)
  (U : X.Opens) (a : U.toScheme ⟶ P) (ha : a ≫ q = U.ι ≫ p)
  [QuasiSeparated q] [QuasiCompact U.ι]
  (s : Q ⟶ S) [IsSeparated s] (r : P ⟶ Q) (hr : r ≫ s = q)
  (V : X.Opens) (hUV : U ≤ V) (j : V.toScheme ⟶ Q)
  (hj : j ≫ s = V.ι ≫ p) (horiginal : a ≫ r = X.homOfLE hUV ≫ j)

include hr hj horiginal in
theorem relativeGraphClosure_source_relation :
    (relativeGraphClosureProjection p q U a ha ⁻¹ᵁ V).ι ≫
      relativeGraphClosureToProperFactor p q U a ha ≫ r =
    (relativeGraphClosureProjection p q U a ha ∣_ V) ≫ j := by
  let g := relativeChartGraph p q U a ha
  let u := relativeChartToGraphClosure p q U a ha
  let k := relativeGraphClosureToProperFactor p q U a ha
  let π := relativeGraphClosureProjection p q U a ha
  let W := π ⁻¹ᵁ V
  have huk : u ≫ k = a := relativeChartToGraphClosure_factor p q U a ha
  have hup : u ≫ π = U.ι := relativeChartToGraphClosure_projection p q U a ha
  have hover : π ≫ p = k ≫ q := relativeGraphClosure_over p q U a ha
  have hb : X.homOfLE hUV ≫ V.ι = U.ι := by simp
  have hpre : u ⁻¹ᵁ W = ⊤ := by
    change u ⁻¹ᵁ (π ⁻¹ᵁ V) = ⊤
    rw [← Scheme.Hom.comp_preimage,hup,← hb,Scheme.Hom.comp_preimage]
    simp
  have hrange : Set.range u ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    change x ∈ u ⁻¹ᵁ W
    rw [hpre]
    trivial
  let uW : U.toScheme ⟶ W.toScheme := IsOpenImmersion.lift W.ι u hrange
  have huW : uW ≫ W.ι = u := IsOpenImmersion.lift_fac _ _ _
  letI : IsSchemeTheoreticallyDominant u := schematicImage_isSchemeTheoreticallyDominant g
  letI : QuasiCompact u := by
    change QuasiCompact g.toImage
    infer_instance
  letI : IsSchemeTheoreticallyDominant uW :=
    IsSchemeTheoreticallyDominant.of_isPullback
      (IsOpenImmersion.isPullback_lift_id u W.ι hrange).flip
  have hpu : uW ≫ (π ∣_ V) = X.homOfLE hUV := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc,morphismRestrict_ι,← Category.assoc,huW,hup,hb]
  apply hom_ext_of_schemeTheoreticallyDominant_of_isSeparated s (ι := uW)
  · change (W.ι ≫ k ≫ r) ≫ s = ((π ∣_ V) ≫ j) ≫ s
    rw [Category.assoc,Category.assoc,hr,← hover,Category.assoc,hj,
      ← Category.assoc (π ∣_ V),morphismRestrict_ι,Category.assoc]
  · change uW ≫ (W.ι ≫ k ≫ r) = uW ≫ ((π ∣_ V) ≫ j)
    rw [← Category.assoc,huW,← Category.assoc,huk,horiginal,
      ← Category.assoc,hpu]

end VasiuICM
#print axioms VasiuICM.relativeGraphClosure_source_relation
