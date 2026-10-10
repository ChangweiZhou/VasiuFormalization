import RequestProject.Concrete.LevelModuliNaturalEquiv

/-! # Construct representing packages through an actual natural point equivalence

The representing algebra is retained literally. This lets an already
constructed finite package represent an isomorphic genuine point functor,
without assuming a second representing package.
-/
set_option autoImplicit false
noncomputable section
namespace VasiuICM.LevelModuli.NaturalEquivConstruction
universe u
variable {A : Type u} [CommRing A]
variable (Dv D : LevelModuliDatum.{u} A)
variable (E : ∀ (B : Type u) [CommRing B] [Algebra A B], Dv.Pt B ≃ D.Pt B)
variable (hE : ∀ {B C : Type u} [CommRing B] [Algebra A B]
    [CommRing C] [Algebra A C] (φ : B →ₐ[A] C) (x : Dv.Pt B),
    E C (Dv.map φ x) = D.map φ (E B x))
variable (P : LevelModuliPackageAbs A D)

/-- The inverse-transported universal point represents the source functor. -/
def transportPackage : LevelModuliPackageAbs A Dv where
  B₀ := P.B₀
  instCommRing := P.instCommRing
  instAlgebra := P.instAlgebra
  univ := (E P.B₀).symm P.univ
  represents T _ _ x := by
    refine ⟨P.classify (E T x), ?_, ?_⟩
    · apply (E T).injective
      rw [hE, Equiv.apply_symm_apply, P.map_classify]
    · intro φ hφ
      apply P.classify_unique
      have h := congrArg (E T) hφ
      rwa [hE, Equiv.apply_symm_apply] at h

@[simp] theorem transportPackage_univ :
    E (transportPackage Dv D E hE P).B₀ (transportPackage Dv D E hE P).univ = P.univ :=
  Equiv.apply_symm_apply _ _

/-- The constructed classifier is the existing classifier of the transported point. -/
theorem transportPackage_classify {T : Type u} [CommRing T] [Algebra A T]
    (x : Dv.Pt T) :
    (transportPackage Dv D E hE P).classify x = P.classify (E T x) := by
  symm
  apply (transportPackage Dv D E hE P).classify_unique
  apply (E T).injective
  change E T (Dv.map _ ((E P.B₀).symm P.univ)) = E T x
  rw [hE, Equiv.apply_symm_apply, P.map_classify]

end VasiuICM.LevelModuli.NaturalEquivConstruction
