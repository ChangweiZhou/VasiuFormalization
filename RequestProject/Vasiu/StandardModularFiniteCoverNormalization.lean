import RequestProject.Vasiu.StandardModularFiniteCoverMap

/-! Actual relative normalization from an explicit finite generic-fibre iso.
No extension property or smoothness of a full inverse limit is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
namespace VasiuICM.ModularFiniteModelGeometry
open ModularCurveLiteralSemantics
variable {p : ℕ} {hp : p.Prime}
variable (B : ModelGeometryBoundary boundary)
/-! ## 3. The generic-to-model morphism in which the normalization is taken -/

variable (five_le_p : 5 ≤ p)
variable (baseModel : IntegralModelScheme (basePrime p hp).localRing)
variable (baseIso :
    ICMGeometry.genericFibre baseModel.structureMorphism ≅
      (B.genericShimuraVariety ModularCurveShimura.adjointGroup
        (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier)

/-- **The actual morphism `Sh_{H₁}(G₁,X₁) → 𝓜` in which Va3 6.1.2 takes the
normalization.**

It is the composite of the constructed generic Shimura morphism
`Sh_{H₁}(G₁,X₁) → Sh_{H^ad}(G^ad,X^ad)_{O_(v)}`, the projection of the
functoriality pullback, the inverse of the generic-fibre identification of the
finite base model, and the generic-fibre projection
`𝓜_K → 𝓜`.  Quasi-compactness and quasi-separatedness come from integrality
of the Shimura morphism and affineness of the two arithmetic base changes. -/
def coverToBaseModelHom :
    (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier ⟶
      baseModel.carrier :=
    (coverGenericFunctoriality B five_le_p).hom ≫
      pullback.fst
        (B.genericShimuraVariety ModularCurveShimura.adjointGroup
          (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
            (ModularPrincipalLevelIndex.three p hp five_le_p))
          (.adjoint) (boundary.reflexField (.adjoint))
          (basePrime p hp)).structureMorphism
        (coverToAdjointFiniteMap five_le_p).genericBaseMap ≫
      baseIso.inv ≫
      ICMGeometry.genericFibreProj baseModel.structureMorphism

/-- The arithmetic base map of the constructed finite quadruple map is affine:
it is the spectrum of an actual ring homomorphism. -/
instance coverToAdjointFiniteMap_genericBaseMap_isAffineHom :
    IsAffineHom
      (coverToAdjointFiniteMap (p := p) (hp := hp) five_le_p).genericBaseMap := by
  change IsAffineHom (Spec.map _)
  infer_instance

/-- The generic-to-model morphism is quasi-compact: the Shimura morphism is
integral, both arithmetic base changes are affine, and the remaining factor is
an isomorphism. -/
theorem coverToBaseModelHom_quasiCompact :
    QuasiCompact (coverToBaseModelHom B five_le_p
      baseModel baseIso) := by
  letI : QuasiCompact (ICMGeometry.genericInclusion (basePrime p hp).localRing) :=
    genericInclusion_quasiCompact _
  letI : QuasiCompact (ICMGeometry.genericFibreProj baseModel.structureMorphism) := by
    change QuasiCompact (pullback.fst baseModel.structureMorphism
      (ICMGeometry.genericInclusion _))
    infer_instance
  unfold coverToBaseModelHom
  infer_instance

/-- The generic-to-model morphism is quasi-separated, by the same three
factors. -/
theorem coverToBaseModelHom_quasiSeparated :
    QuasiSeparated (coverToBaseModelHom B five_le_p
      baseModel baseIso) := by
  letI : QuasiSeparated (ICMGeometry.genericInclusion (basePrime p hp).localRing) :=
    genericInclusion_quasiSeparated _
  letI : QuasiSeparated (ICMGeometry.genericFibreProj baseModel.structureMorphism) := by
    change QuasiSeparated (pullback.fst baseModel.structureMorphism
      (ICMGeometry.genericInclusion _))
    infer_instance
  unfold coverToBaseModelHom
  infer_instance

/-- The bundled generic-to-model morphism, with the quasi-compactness and
quasi-separatedness required by relative normalization. -/
def coverGenericToBaseModel :
    GenericToModelMap
      (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier
      baseModel.carrier where
  hom := coverToBaseModelHom B five_le_p baseModel
    baseIso
  quasiCompact := coverToBaseModelHom_quasiCompact B five_le_p baseModel baseIso
  quasiSeparated := coverToBaseModelHom_quasiSeparated B five_le_p baseModel baseIso

/-! ## 4. The cover model as the actual relative normalization -/

/-- **The actual normalization morphism `ν : 𝓜₁ → 𝓜`** of Va3 6.1.2, namely
Mathlib's relative normalization (Stacks 035H) of the base model in the
constructed generic object. -/
def coverNormalizationMorphism :
    (coverGenericToBaseModel B five_le_p baseModel
        baseIso).hom.normalization ⟶ baseModel.carrier :=
  (coverGenericToBaseModel B five_le_p baseModel
    baseIso).hom.fromNormalization

/-- **The actual cover integral model `𝓜₁`**: the normalization scheme, with
its structure morphism over `Spec O_(v)` given by composing `ν` with the base
model's structure morphism. -/
def coverNormalizationModel : IntegralModelScheme (basePrime p hp).localRing where
  carrier := (coverGenericToBaseModel B five_le_p
    baseModel baseIso).hom.normalization
  structureMorphism :=
    coverNormalizationMorphism B five_le_p baseModel
      baseIso ≫ baseModel.structureMorphism

@[simp] theorem coverNormalizationModel_structureMorphism :
    (coverNormalizationModel B five_le_p baseModel
        baseIso).structureMorphism =
      coverNormalizationMorphism B five_le_p baseModel
        baseIso ≫ baseModel.structureMorphism := rfl

/-- The constructed morphism `𝓜₁ → 𝓜` really is the normalization of `𝓜` in
the constructed generic object. -/
theorem coverNormalizationMorphism_isNormalization :
    SchemeNormalization.IsNormalizationOfIn
      (coverGenericToBaseModel B five_le_p baseModel
        baseIso).hom
      (coverNormalizationMorphism B five_le_p baseModel
        baseIso) :=
  SchemeNormalization.isNormalizationOfIn_self _


#print axioms coverNormalizationMorphism_isNormalization
#print axioms coverToBaseModelHom_quasiCompact
end VasiuICM.ModularFiniteModelGeometry
