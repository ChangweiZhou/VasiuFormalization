import RequestProject.Crystalline.IntrinsicDrinfeldLevelModuliDatum

/-!
# Points and classifiers of a supplied Drinfeld representing package

These are specializations of the FLT-derived `LevelModuliPackageAbs` API.
The representing package is an explicit input: this module does not establish
its existence, finiteness, or any geometric property of a level transition.
-/

set_option autoImplicit false

noncomputable section
universe u
open AlgebraicGeometry

namespace VasiuICM.CommGroupSchemeOver

variable {A : Type u} [CommRing A]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of A)))
variable [IsSeparated G.hom] (n : ℕ) (j₀ : A)
variable (P : LevelModuli.LevelModuliPackageAbs A
  (G.drinfeldLevelModuliDatum (R := A) n j₀))

/-- The universal point of the supplied representing package. -/
def drinfeldUniversalPoint : G.DrinfeldPoints (R := A) n P.B₀ :=
  P.univ

/-- The classifying algebra map supplied by representability. -/
def classifyDrinfeldPoint {T : Type u} [CommRing T] [Algebra A T]
    (x : G.DrinfeldPoints (R := A) n T) : P.B₀ →ₐ[A] T :=
  P.classify x

/-- The classifying map carries the universal point to the given point. -/
theorem map_classifyDrinfeldPoint {T : Type u} [CommRing T] [Algebra A T]
    (x : G.DrinfeldPoints (R := A) n T) :
    G.drinfeldPointMap (R := A) n (G.classifyDrinfeldPoint n j₀ P x)
      (G.drinfeldUniversalPoint n j₀ P) = x :=
  P.map_classify x

/-- Uniqueness is precisely the uniqueness in the supplied package. -/
theorem classifyDrinfeldPoint_unique {T : Type u} [CommRing T] [Algebra A T]
    (x : G.DrinfeldPoints (R := A) n T) (φ : P.B₀ →ₐ[A] T)
    (h : G.drinfeldPointMap (R := A) n φ (G.drinfeldUniversalPoint n j₀ P) = x) :
    φ = G.classifyDrinfeldPoint n j₀ P x :=
  P.classify_unique x φ h

end VasiuICM.CommGroupSchemeOver
