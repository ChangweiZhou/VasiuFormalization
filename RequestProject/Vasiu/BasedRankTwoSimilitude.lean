import RequestProject.Vasiu.StandardModularZariskiClosure
import RequestProject.Concrete.PerfectAlternating

/-!
# The based rank-two identity `GSp = GL₂`

Let `M` be a free rank-two module with a chosen basis and a perfect
alternating form `ψ`.  In those basis coordinates, `ψ` is

`ψ(e₀,e₁) • (x₀y₁ - x₁y₀)`,

and perfectness makes `ψ(e₀,e₁)` a unit.  Consequently every linear
automorphism is a similitude, over the base ring and after every scalar
extension.  This module packages that calculation as an equivalence between
the points of represented `GL₂` and the genuine similitude group of the
scalar-extended based form.

The coordinate bialgebra equivalence at the end is the identity because the
basis has already put the group in standard coordinates.  Its interpretation
as the actual based similitude group is supplied by
`standardGL2_representsBasedGSp`, not by a tag or a caller-provided field.
-/

namespace VasiuICM
namespace BasedRankTwoSimilitude

open GeneralLinearCoordinate
open StandardModularZariskiClosure

/-- The actual form on `M`, transported to the chosen basis coordinates. -/
noncomputable def coordinateForm
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M)
    (form : LinearMap.BilinForm R M) :
    LinearMap.BilinForm R (Fin 2 → R) :=
  form.compl₁₂ e.equivFun.symm.toLinearMap e.equivFun.symm.toLinearMap

/-- An alternating form in rank two is its value on the ordered basis,
times the standard symplectic form. -/
theorem coordinateForm_eq_smul_standard
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M)
    (form : LinearMap.BilinForm R M)
    (hform : IsPerfectAlternating form) :
    coordinateForm R M e form =
      form (e 0) (e 1) • standardSymplecticOn R := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have he0 : e.equivFun.symm ![1, 0] = e 0 := by
    rw [e.equivFun_symm_apply, Fin.sum_univ_two]
    simp
  have he1 : e.equivFun.symm ![0, 1] = e 1 := by
    rw [e.equivFun_symm_apply, Fin.sum_univ_two]
    simp
  rw [pi_fin2_eq_on R x, pi_fin2_eq_on R y]
  simp only [coordinateForm, LinearMap.compl₁₂_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
    standardSymplecticOn_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  rw [he0, he1, hform.isAlt, hform.isAlt, hform.neg_swap]
  ring

/-- The basis coefficient of a perfect rank-two alternating form is a unit. -/
theorem basisPairing_isUnit
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M)
    (form : LinearMap.BilinForm R M)
    (hform : IsPerfectAlternating form) :
    IsUnit (form (e 0) (e 1)) := by
  obtain ⟨x, hx⟩ := hform.perfect.2 (e.coord 1)
  have hx1 := LinearMap.congr_fun hx (e 1)
  have hone : form x (e 1) = 1 := by
    simpa [alternatingPairingMap_apply] using! hx1
  have hmul : e.repr x 0 * form (e 0) (e 1) = 1 := by
    have hsum : e.repr x 0 • e 0 + e.repr x 1 • e 1 = x := by
      simpa only [Fin.sum_univ_two] using! e.sum_repr x
    calc
      e.repr x 0 * form (e 0) (e 1) =
          form (e.repr x 0 • e 0 + e.repr x 1 • e 1) (e 1) := by
            simp [hform.isAlt]
      _ = form x (e 1) := by rw [hsum]
      _ = 1 := hone
  exact isUnit_of_dvd_one ⟨e.repr x 0, by simpa [mul_comm] using! hmul.symm⟩

/-- Scalar extension of the actual based form, written in basis coordinates. -/
noncomputable def coordinateFormBaseChange
    (R : Type) [CommRing R]
    (A : Type) [CommRing A] [Algebra R A]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M)
    (form : LinearMap.BilinForm R M) :
    LinearMap.BilinForm A (Fin 2 → A) :=
  algebraMap R A (form (e 0) (e 1)) • standardSymplecticOn A

/-- Every represented `GL₂` point acts as a similitude of the scalar-extended
actual based form. -/
noncomputable def pointsHom
    (R : Type) [CommRing R]
    (A : Type) [CommRing A] [Algebra R A]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M)
    (form : LinearMap.BilinForm R M) :
    (GeneralLinearCoordinate.affineGroup (Fin 2) R).Points A →*
      similitudeGroup (coordinateFormBaseChange R A M e form) where
  toFun g := ⟨pointsLinearEquiv R A g, by
    obtain ⟨c, hc⟩ := (StandardModularZariskiClosure.pointsToSimilitudes R A g).property
    refine ⟨c, ?_⟩
    intro x y
    simp only [coordinateFormBaseChange, LinearMap.smul_apply, smul_eq_mul]
    have hc' : standardSymplecticOn A (pointsLinearEquiv R A g x)
          (pointsLinearEquiv R A g y) =
        (c : A) * standardSymplecticOn A x y := by
      simpa [StandardModularZariskiClosure.pointsToSimilitudes] using! hc x y
    rw [hc']
    ring⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (pointsLinearEquiv R A)
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul (pointsLinearEquiv R A) g h

theorem pointsHom_bijective
    (R : Type) [CommRing R]
    (A : Type) [CommRing A] [Algebra R A]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M)
    (form : LinearMap.BilinForm R M) :
    Function.Bijective (pointsHom R A M e form) := by
  constructor
  · intro g h hgh
    apply (pointsLinearEquiv R A).injective
    exact congrArg Subtype.val hgh
  · intro g
    refine ⟨(pointsLinearEquiv R A).symm g.1, ?_⟩
    apply Subtype.ext
    exact (pointsLinearEquiv R A).apply_symm_apply g.1

/-- The represented standard `GL₂` points are the actual based rank-two
similitudes after every scalar extension. -/
noncomputable def pointsEquiv
    (R : Type) [CommRing R]
    (A : Type) [CommRing A] [Algebra R A]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M)
    (form : LinearMap.BilinForm R M) :
    (GeneralLinearCoordinate.affineGroup (Fin 2) R).Points A ≃*
      similitudeGroup (coordinateFormBaseChange R A M e form) :=
  MulEquiv.ofBijective (pointsHom R A M e form)
    (pointsHom_bijective R A M e form)

/-- **Represented based `GSp₂ = GL₂`.**  The actual carried form remains
perfect in basis coordinates, its alternating coefficient is a unit, and the
standard `GL₂` Hopf algebra represents its similitude functor over every base
algebra. -/
theorem standardGL2_representsBasedGSp
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M)
    (form : LinearMap.BilinForm R M)
    (hform : IsPerfectAlternating form) :
    IsPerfectAlternating (coordinateForm R M e form) ∧
      IsUnit (form (e 0) (e 1)) ∧
      ∀ (A : Type) [CommRing A] [Algebra R A],
        Function.Bijective (pointsHom R A M e form) := by
  refine ⟨hform.congr e.equivFun.symm,
    basisPairing_isUnit R M e form hform, ?_⟩
  intro A _ _
  exact pointsHom_bijective R A M e form

/-- The bialgebra coordinate equivalence used after choosing the actual basis.
It is definitionally the identity because `standardGL2_representsBasedGSp`
proves that these coordinates already represent the based similitude functor. -/
noncomputable def coordinateEquiv
    (R : Type) [CommRing R]
    (S : Type) [CommRing S] [Algebra R S]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M)
    (form : LinearMap.BilinForm R M)
    (hform : IsPerfectAlternating form) :
    (GeneralLinearCoordinate.affineGroup (Fin 2) S).Coord ≃ₐc[S]
      (GeneralLinearCoordinate.affineGroup (Fin 2) S).Coord := by
  have _ := standardGL2_representsBasedGSp R M e form hform
  exact BialgEquiv.refl S _

end BasedRankTwoSimilitude
end VasiuICM
