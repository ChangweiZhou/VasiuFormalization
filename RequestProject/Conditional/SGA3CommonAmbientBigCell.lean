import RequestProject.Conditional.AE3NormalizedRootRecovery

/-!
# Exact common-ambient SGA 3 big-cell reduction

This file isolates the scheme-theoretic big-cell theorem at its exact boundary.
The two groups have actual, separately indexed embeddings in one ambient
object, two actual big-cell maps, and two separately supplied image-open terms.
Equality of maps is derived from equality of the actual torus and ordered root
factors; equality of image opens and density are then explicit standard SGA 3
interfaces.  No reflexive `CommonOpen` token is used.
-/

namespace VasiuICM

universe uA uG uT uN uP uD uO uR

/-- **Two represented groups and their actual big cells in one ambient object
for corrected AE.3's fourth step.**  `image₁` and `image₂` are distinct fields,
and density is tied to each actual represented group image. -/
structure CommonAmbientBigCellData where
  Ambient : Type uA
  Group₁ : Type uG
  Group₂ : Type uG
  embedding₁ : Group₁ → Ambient
  embedding₂ : Group₂ → Ambient
  CommonTorus : Type uT
  NegativeRootProduct : Type uN
  PositiveRootProduct : Type uP
  bigCellDomain : Type uD
  torusFactor₁ : CommonTorus → Ambient
  torusFactor₂ : CommonTorus → Ambient
  negativeFactor₁ : NegativeRootProduct → Ambient
  negativeFactor₂ : NegativeRootProduct → Ambient
  positiveFactor₁ : PositiveRootProduct → Ambient
  positiveFactor₂ : PositiveRootProduct → Ambient
  bigCellMap₁ : bigCellDomain → Ambient
  bigCellMap₂ : bigCellDomain → Ambient
  OpenImage : Type uO
  image₁ : OpenImage
  image₂ : OpenImage
  image_of_map₁ : (bigCellDomain → Ambient) → OpenImage
  image_of_map₂ : (bigCellDomain → Ambient) → OpenImage
  image₁_spec : image₁ = image_of_map₁ bigCellMap₁
  image₂_spec : image₂ = image_of_map₂ bigCellMap₂
  common_image_operator : image_of_map₁ = image_of_map₂
  bigCellMap_eq_of_factor_eq :
    torusFactor₁ = torusFactor₂ →
    negativeFactor₁ = negativeFactor₂ →
    positiveFactor₁ = positiveFactor₂ →
    bigCellMap₁ = bigCellMap₂
  SchematicallyDense : OpenImage → Set Ambient → Prop
  closedSubgroups_eq_of_same_denseOpenImage :
    image₁ = image₂ →
    SchematicallyDense image₁ (Set.range embedding₁) →
    SchematicallyDense image₂ (Set.range embedding₂) →
    Set.range embedding₁ = Set.range embedding₂

namespace CommonAmbientBigCellData

/-- **Equality of the two actual common-ambient big-cell morphisms in corrected
AE.3.**  The hypotheses are equality of the actual common maximal-torus factor
and of the ordered negative and positive normalized root products.  In the
source application, the root equalities are supplied by
`normalizedRootSubgroupFunctors_equal` for every root. -/
theorem bigCellMap_eq (D : CommonAmbientBigCellData)
    (commonTorus : D.torusFactor₁ = D.torusFactor₂)
    (commonNegativeRoots : D.negativeFactor₁ = D.negativeFactor₂)
    (commonPositiveRoots : D.positiveFactor₁ = D.positiveFactor₂) :
    D.bigCellMap₁ = D.bigCellMap₂ :=
  D.bigCellMap_eq_of_factor_eq commonTorus commonNegativeRoots
    commonPositiveRoots

/-- **Equality of the two separately defined big-cell image opens in corrected
AE.3.**  This is the exact standard image theorem applied to equality of the
actual morphisms; `image₁` and `image₂` are not definitionally the same field.
-/
theorem bigCellImage_eq (D : CommonAmbientBigCellData)
    (maps : D.bigCellMap₁ = D.bigCellMap₂) : D.image₁ = D.image₂ := by
  rw [D.image₁_spec, D.image₂_spec, D.common_image_operator, maps]

/-- **Common-ambient represented reductive-group equality from the actual SGA 3
big cell in corrected AE.3.**  Equality of actual image opens and schematic
density in each actual embedded group imply equality of represented closed
subgroup images. -/
theorem representedGroups_eq_of_bigCell
    (D : CommonAmbientBigCellData)
    (himage : D.image₁ = D.image₂)
    (dense₁ : D.SchematicallyDense D.image₁ (Set.range D.embedding₁))
    (dense₂ : D.SchematicallyDense D.image₂ (Set.range D.embedding₂)) :
    Set.range D.embedding₁ = Set.range D.embedding₂ :=
  D.closedSubgroups_eq_of_same_denseOpenImage himage dense₁ dense₂

end CommonAmbientBigCellData
end VasiuICM

#print axioms VasiuICM.CommonAmbientBigCellData.bigCellMap_eq
#print axioms VasiuICM.CommonAmbientBigCellData.bigCellImage_eq
