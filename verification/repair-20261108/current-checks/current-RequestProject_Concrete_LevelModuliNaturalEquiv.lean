import RequestProject.External.FLT.LevelModuliPackage
import Mathlib.Algebra.Algebra.Equiv

/-! # The representing algebra equivalence constructed from a natural point equivalence

Both algebra maps classify the transported original universal points. Their
inverse laws use only the existing representing properties and naturality.
Keeping the two moduli datums abstract avoids concrete carrier reduction in
applications of the package projections.
-/

noncomputable section
namespace VasiuICM.LevelModuli.NaturalEquivConstruction

universe u
variable {A : Type u} [CommRing A]
variable (Dv D : LevelModuliDatum.{u} A)
variable (E : ∀ (B : Type u) [CommRing B] [Algebra A B], Dv.Pt B ≃ D.Pt B)
variable (hE : ∀ {B C : Type u} [CommRing B] [Algebra A B]
    [CommRing C] [Algebra A C] (φ : B →ₐ[A] C) (x : Dv.Pt B),
    E C (Dv.map φ x) = D.map φ (E B x))
variable (Pv : LevelModuliPackageAbs A Dv) (P : LevelModuliPackageAbs A D)

/-- Classify the transported universal point in the original target package. -/
def hom : P.B₀ →ₐ[A] Pv.B₀ := P.classify (E Pv.B₀ Pv.univ)

/-- Classify the inverse-transported universal point in the original source package. -/
def invHom : Pv.B₀ →ₐ[A] P.B₀ := Pv.classify ((E P.B₀).symm P.univ)

theorem hom_univ : D.map (hom Dv D E Pv P) P.univ = E Pv.B₀ Pv.univ :=
  P.map_classify _

theorem invHom_univ :
    Dv.map (invHom Dv D E Pv P) Pv.univ = (E P.B₀).symm P.univ :=
  Pv.map_classify _

include hE

theorem symm_map {B C : Type u} [CommRing B] [Algebra A B]
    [CommRing C] [Algebra A C] (φ : B →ₐ[A] C) (x : D.Pt B) :
    (E C).symm (D.map φ x) = Dv.map φ ((E B).symm x) := by
  apply (E C).injective
  rw [Equiv.apply_symm_apply, hE, Equiv.apply_symm_apply]

theorem invHom_comp_hom :
    (invHom Dv D E Pv P).comp (hom Dv D E Pv P) = AlgHom.id A P.B₀ := by
  apply P.algHom_ext
  rw [D.map_comp, hom_univ, ← hE, invHom_univ, Equiv.apply_symm_apply, D.map_id]

theorem hom_comp_invHom :
    (hom Dv D E Pv P).comp (invHom Dv D E Pv P) = AlgHom.id A Pv.B₀ := by
  apply Pv.algHom_ext
  rw [Dv.map_comp, invHom_univ, ← symm_map Dv D E hE,
    hom_univ, Equiv.symm_apply_apply, Dv.map_id]

/-- The actual representing algebras are isomorphic by the two classifying maps. -/
def algEquiv : P.B₀ ≃ₐ[A] Pv.B₀ :=
  AlgEquiv.ofAlgHom (hom Dv D E Pv P) (invHom Dv D E Pv P)
    (hom_comp_invHom Dv D E hE Pv P) (invHom_comp_hom Dv D E hE Pv P)

theorem algEquiv_toAlgHom : (algEquiv Dv D E hE Pv P).toAlgHom = hom Dv D E Pv P := rfl

theorem algEquiv_symm_toAlgHom :
    (algEquiv Dv D E hE Pv P).symm.toAlgHom = invHom Dv D E Pv P := rfl

/-- Classification of every point commutes with the constructed algebra comparison. -/
theorem hom_classify {B : Type u} [CommRing B] [Algebra A B] (x : Dv.Pt B) :
    P.classify (E B x) = (Pv.classify x).comp (hom Dv D E Pv P) := by
  symm
  apply P.classify_unique
  rw [D.map_comp, hom_univ, ← hE, Pv.map_classify]

theorem invHom_classify {B : Type u} [CommRing B] [Algebra A B] (x : D.Pt B) :
    Pv.classify ((E B).symm x) = (P.classify x).comp (invHom Dv D E Pv P) := by
  symm
  apply Pv.classify_unique
  rw [Dv.map_comp, invHom_univ, ← symm_map Dv D E hE, P.map_classify]

end VasiuICM.LevelModuli.NaturalEquivConstruction
