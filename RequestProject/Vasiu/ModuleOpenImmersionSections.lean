import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Actual sections under an open-immersion pullback

The restriction/pullback natural isomorphism identifies the actual sections
on the image open with sections upstairs and transports surjectivity.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

def openImmersionSectionsIso (M : Y.Modules) (W : X.Opens) :
    AddCommGrpCat.of Γ(M, j ''ᵁ W) ≅
      AddCommGrpCat.of Γ((pullback j).obj M, W) :=
  ((toPresheaf X).mapIso ((restrictFunctorIsoPullback j).app M)).app (op W)

@[reassoc]
theorem openImmersionSectionsIso_naturality {M N : Y.Modules}
    (φ : M ⟶ N) (W : X.Opens) :
    φ.app (j ''ᵁ W) ≫ (openImmersionSectionsIso j N W).hom =
      (openImmersionSectionsIso j M W).hom ≫ ((pullback j).map φ).app W := by
  exact congrArg (fun f => Scheme.Modules.Hom.app f W)
    ((restrictFunctorIsoPullback j).hom.naturality φ)

theorem app_surjective_of_pullback {M N : Y.Modules} (φ : M ⟶ N)
    (W : X.Opens) (h : Function.Surjective (((pullback j).map φ).app W)) :
    Function.Surjective (φ.app (j ''ᵁ W)) := by
  intro z
  obtain ⟨v, hv⟩ := h ((openImmersionSectionsIso j N W).hom z)
  refine ⟨(openImmersionSectionsIso j M W).inv v, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (openImmersionSectionsIso j N W).hom).1
  have hn := ConcreteCategory.congr_hom
    (openImmersionSectionsIso_naturality j φ W)
    ((openImmersionSectionsIso j M W).inv v)
  change (openImmersionSectionsIso j N W).hom
      (φ.app (j ''ᵁ W) ((openImmersionSectionsIso j M W).inv v)) =
        ((pullback j).map φ).app W
          ((openImmersionSectionsIso j M W).hom
            ((openImmersionSectionsIso j M W).inv v)) at hn
  rw [show (openImmersionSectionsIso j M W).hom
      ((openImmersionSectionsIso j M W).inv v) = v from
    ConcreteCategory.congr_hom (openImmersionSectionsIso j M W).inv_hom_id v] at hn
  exact hn.trans hv

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.openImmersionSectionsIso_naturality
#print axioms AlgebraicGeometry.Scheme.Modules.app_surjective_of_pullback
