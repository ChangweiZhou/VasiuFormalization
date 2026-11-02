import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

def restrictionMapOfOpenEq {X Y : Scheme} (f : X ⟶ Y)
    (F : X.Opens) (V : Y.Opens) (h : F = f ⁻¹ᵁ V) : F.toScheme ⟶ V.toScheme :=
  (X.isoOfEq h).hom ≫ (f ∣_ V)

theorem restrictionMapOfOpenEq_fac {X Y : Scheme} (f : X ⟶ Y)
    (F : X.Opens) (V : Y.Opens) (h : F = f ⁻¹ᵁ V) :
    restrictionMapOfOpenEq f F V h ≫ V.ι = F.ι ≫ f := by
  unfold restrictionMapOfOpenEq
  rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]

theorem restrictionMapOfOpenEq_isPullback {X Y : Scheme} (f : X ⟶ Y)
    (F : X.Opens) (V : Y.Opens) (h : F = f ⁻¹ᵁ V) :
    IsPullback (restrictionMapOfOpenEq f F V h) F.ι V.ι f := by
  subst F
  simpa only [restrictionMapOfOpenEq, Scheme.isoOfEq_rfl, Iso.refl_hom,
    Category.id_comp] using isPullback_morphismRestrict f V

/-- Restrict an existing scalar square without changing any corner or chosen leg. -/
theorem restrictedScalarSquare
    {K C X Y F V : Scheme} (a : K ⟶ X) (v : K ⟶ C) (q : X ⟶ Y) (g : C ⟶ Y)
    (H : IsPullback a v q g) (k : K ⟶ F) (c : C ⟶ V)
    (iF : F ⟶ X) (iV : V ⟶ Y) [Mono iV] (β : F ⟶ V)
    (hβ : IsPullback β iF iV q) (hk : k ≫ iF = a) (hc : c ≫ iV = g) :
    IsPullback k v β c := by
  have hw : v ≫ c = k ≫ β := by
    apply (cancel_mono iV).mp
    rw [Category.assoc, hc, Category.assoc, hβ.w, ← Category.assoc, hk]
    exact H.w.symm
  have Houter : IsPullback v (k ≫ iF) (c ≫ iV) q := by
    rw [hk, hc]
    exact H.flip
  exact (Houter.of_bot hw hβ).flip

end VasiuICM
#print axioms VasiuICM.restrictionMapOfOpenEq_fac
#print axioms VasiuICM.restrictionMapOfOpenEq_isPullback
#print axioms VasiuICM.restrictedScalarSquare
