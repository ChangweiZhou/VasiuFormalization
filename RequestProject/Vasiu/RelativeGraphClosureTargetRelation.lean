import RequestProject.Vasiu.RelativeGraphClosureChart
import RequestProject.Vasiu.SchematicImageDominance
import RequestProject.Vasiu.SchematicDenseSeparatedEquality

/-! A target-chart relation for the SAME schematic graph closure. The only
coordinate identity supplied is on the original chart; schematic density
propagates it to the entire preimage of the TARGET coordinate open. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X P S : Scheme.{u}} (p : X ⟶ S) (q : P ⟶ S)
  (U : X.Opens) (a : U.toScheme ⟶ P) (ha : a ≫ q = U.ι ≫ p)
  [IsSeparated p] [QuasiSeparated q] [QuasiCompact U.ι]
  (V : P.Opens) (c : V.toScheme ⟶ X) (hc : c ≫ p = V.ι ≫ q)
  (aV : U.toScheme ⟶ V.toScheme) (haV : aV ≫ V.ι = a)
  (horiginal : aV ≫ c = U.ι)

include hc haV horiginal in
theorem relativeGraphClosure_target_relation :
    (relativeGraphClosureToProperFactor p q U a ha ⁻¹ᵁ V).ι ≫
      relativeGraphClosureProjection p q U a ha =
    (relativeGraphClosureToProperFactor p q U a ha ∣_ V) ≫ c := by
  let g := relativeChartGraph p q U a ha
  let u := relativeChartToGraphClosure p q U a ha
  let k := relativeGraphClosureToProperFactor p q U a ha
  let π := relativeGraphClosureProjection p q U a ha
  let W := k ⁻¹ᵁ V
  have huk : u ≫ k = a := relativeChartToGraphClosure_factor p q U a ha
  have hup : u ≫ π = U.ι := relativeChartToGraphClosure_projection p q U a ha
  have hover : π ≫ p = k ≫ q := relativeGraphClosure_over p q U a ha
  have hpre : u ⁻¹ᵁ W = ⊤ := by
    change u ⁻¹ᵁ (k ⁻¹ᵁ V) = ⊤
    rw [← Scheme.Hom.comp_preimage,huk,← haV,Scheme.Hom.comp_preimage]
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
  have hku : uW ≫ (k ∣_ V) = aV := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc,morphismRestrict_ι,← Category.assoc,huW,huk,haV]
  apply hom_ext_of_schemeTheoreticallyDominant_of_isSeparated p (ι := uW)
  · change (W.ι ≫ π) ≫ p = ((k ∣_ V) ≫ c) ≫ p
    rw [Category.assoc,hover,Category.assoc,hc,
      ← Category.assoc (k ∣_ V),morphismRestrict_ι,Category.assoc]
  · change uW ≫ (W.ι ≫ π) = uW ≫ ((k ∣_ V) ≫ c)
    rw [← Category.assoc,huW,hup,← Category.assoc,hku,horiginal]

end VasiuICM
#print axioms VasiuICM.relativeGraphClosure_target_relation
