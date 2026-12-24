import RequestProject.Vasiu.ModuleOpenImmersionSections
import Mathlib.Algebra.Exact.Basic

/-! # Actual section exactness descends across an open-immersion chart -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

theorem app_exact_of_pullback {M N P : Y.Modules}
    (φ : M ⟶ N) (ψ : N ⟶ P) (W : X.Opens)
    (h : Function.Exact (((pullback j).map φ).app W)
      (((pullback j).map ψ).app W)) :
    Function.Exact (φ.app (j ''ᵁ W)) (ψ.app (j ''ᵁ W)) := by
  apply (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective
    (φ.app (j ''ᵁ W)).hom (ψ.app (j ''ᵁ W)).hom
    (((pullback j).map φ).app W).hom (((pullback j).map ψ).app W).hom
    (openImmersionSectionsIso j M W).hom.hom
    (openImmersionSectionsIso j N W).hom.hom
    (openImmersionSectionsIso j P W).hom.hom
    ?_ ?_
    (ConcreteCategory.bijective_of_isIso (openImmersionSectionsIso j M W).hom).2
    (ConcreteCategory.bijective_of_isIso (openImmersionSectionsIso j N W).hom)
    (ConcreteCategory.bijective_of_isIso (openImmersionSectionsIso j P W).hom).1).2 h
  · ext x
    exact (ConcreteCategory.congr_hom (openImmersionSectionsIso_naturality j φ W) x).symm
  · ext x
    exact (ConcreteCategory.congr_hom (openImmersionSectionsIso_naturality j ψ W) x).symm

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.app_exact_of_pullback
