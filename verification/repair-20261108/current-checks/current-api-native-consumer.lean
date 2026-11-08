import RequestProject.Crystalline.DrinfeldLevelPackagePoints
set_option autoImplicit false
set_option pp.universes true
set_option pp.fullNames true
noncomputable section
open AlgebraicGeometry
universe u
namespace VasiuICM.CommGroupSchemeOver
variable {A : Type u} [CommRing A]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of A)))
variable [IsSeparated G.hom] (n : ℕ) (j₀ : A)
variable (P : LevelModuli.LevelModuliPackageAbs A (G.drinfeldLevelModuliDatum (R := A) n j₀))
example : G.drinfeldUniversalPoint (A := A) n j₀ P = P.univ := rfl
example {T : Type u} [CommRing T] [Algebra A T] (x : G.DrinfeldPoints (R := A) n T) :
    G.classifyDrinfeldPoint (A := A) n j₀ P x = P.classify x := rfl
example {T : Type u} [CommRing T] [Algebra A T] (x : G.DrinfeldPoints (R := A) n T) :
    G.drinfeldPointMap (R := A) n (G.classifyDrinfeldPoint (A := A) n j₀ P x)
      (G.drinfeldUniversalPoint (A := A) n j₀ P) = x := G.map_classifyDrinfeldPoint (A := A) n j₀ P x
example {T : Type u} [CommRing T] [Algebra A T] (x : G.DrinfeldPoints (R := A) n T)
    (φ : P.B₀ →ₐ[A] T)
    (h : G.drinfeldPointMap (R := A) n φ (G.drinfeldUniversalPoint (A := A) n j₀ P) = x) :
    φ = G.classifyDrinfeldPoint (A := A) n j₀ P x := G.classifyDrinfeldPoint_unique (A := A) n j₀ P x φ h
end VasiuICM.CommGroupSchemeOver
#check @VasiuICM.CommGroupSchemeOver.drinfeldUniversalPoint
#print axioms VasiuICM.CommGroupSchemeOver.drinfeldUniversalPoint
#check @VasiuICM.CommGroupSchemeOver.classifyDrinfeldPoint
#print axioms VasiuICM.CommGroupSchemeOver.classifyDrinfeldPoint
#check @VasiuICM.CommGroupSchemeOver.map_classifyDrinfeldPoint
#print axioms VasiuICM.CommGroupSchemeOver.map_classifyDrinfeldPoint
#check @VasiuICM.CommGroupSchemeOver.classifyDrinfeldPoint_unique
#print axioms VasiuICM.CommGroupSchemeOver.classifyDrinfeldPoint_unique
