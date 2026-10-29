import RequestProject.Conditional.CorrectedPreabelianTransferBase

/-! Retag only the fixed arithmetic test class. The actual generic schemes,
structure morphisms and finite Shimura maps are unchanged. This constructs no
extension property and does not identify healthy regularity with smoothness. -/
noncomputable section
namespace VasiuICM
universe v
namespace ModelGeometryBoundary

def withTestClasses {S : ShimuraDatumBoundary.{v}}
    (B : ModelGeometryBoundary S)
    (T : (E : ReflexNumberField) → (w : ReflexPrimeDatum E) →
      ICMGeometry.HealthyRegularTestClass w.localRing) : ModelGeometryBoundary S where
  healthyRegularTestClass := T
  genericShimuraVariety := fun G H X E w =>
    { testClass := T E w
      carrier := (B.genericShimuraVariety G H X E w).carrier
      structureMorphism := (B.genericShimuraVariety G H X E w).structureMorphism }
  genericShimuraVariety_testClass := by intros; rfl
  finiteMapFunctoriality := fun f =>
    { hom := (B.finiteMapFunctoriality f).hom
      commutes := (B.finiteMapFunctoriality f).commutes
      integral := (B.finiteMapFunctoriality f).integral }

@[simp] theorem withTestClasses_carrier {S : ShimuraDatumBoundary.{v}}
    (B : ModelGeometryBoundary S) T G H X E w :
    ((B.withTestClasses T).genericShimuraVariety G H X E w).carrier =
      (B.genericShimuraVariety G H X E w).carrier := rfl

@[simp] theorem withTestClasses_structureMorphism {S : ShimuraDatumBoundary.{v}}
    (B : ModelGeometryBoundary S) T G H X E w :
    ((B.withTestClasses T).genericShimuraVariety G H X E w).structureMorphism =
      (B.genericShimuraVariety G H X E w).structureMorphism := rfl

#print axioms withTestClasses
end ModelGeometryBoundary
end VasiuICM
