import RequestProject.Vasiu.AffineCoefficientSpecMap
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM

/-- A literal coefficient field and the actual sections of its Spec give the
same tensor fibre finrank, for the ACTUAL produced affine coefficient map. -/
theorem affineCoefficientSpec_tensor_finrank
    (S : Scheme.{u}) [IsAffine S]
    (M : Type u) [AddCommGroup M] [Module Γ(S,⊤) M]
    (K : Type u) [Field K] [Algebra Γ(S,⊤) K] :
    let g := affineCoefficientSpecMap S (CommRingCat.ofHom (algebraMap Γ(S,⊤) K))
    letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
      (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    Module.finrank Γ(Spec (.of K),⊤) (Γ(Spec (.of K),⊤) ⊗[Γ(S,⊤)] M) =
      Module.finrank K (K ⊗[Γ(S,⊤)] M) := by
  let R := Γ(S,⊤)
  let D := Γ(Spec (.of K),⊤)
  let φ : Γ(S,⊤) ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap R K)
  let g := affineCoefficientSpecMap S φ
  letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  -- Rebuild the literal ring map to avoid the Field/CommRingCat instance diamond.
  let e : K →+* D :=
    { toFun := (Scheme.ΓSpecIso (CommRingCat.of K)).inv
      map_zero' := map_zero (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
      map_one' := map_one (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
      map_add' := fun a b => map_add (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a b
      map_mul' := fun a b => map_mul (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a b }
  letI : Algebra K D := e.toAlgebra
  letI : IsScalarTower R K D := IsScalarTower.of_algebraMap_eq (by
    intro r
    change (g.appLE ⊤ ⊤ (by simp)).hom r =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv (algebraMap R K r)
    exact ConcreteCategory.congr_hom (affineCoefficientSpecMap_appLE S φ) r)
  letI : Nontrivial D := by
    refine ⟨⟨0,1,?_⟩⟩
    intro h
    have hh := congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).hom h
    exact zero_ne_one (by simpa using! hh : (0 : K) = 1)
  let E : D ⊗[K] (K ⊗[R] M) ≃ₗ[D] D ⊗[R] M :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange R K D D M
  exact E.finrank_eq.symm.trans (Module.finrank_baseChange (R := D) (S := K) (M' := K ⊗[R] M))

/-- Native rank-at-stalk readback uses the actual residue-field coefficient
map and the preceding scalar transport, not Gamma(Spec k)=k by fiat. -/
theorem rankAtStalk_eq_actual_spec_tensor_finrank
    (S : Scheme.{u}) [IsAffine S]
    (M : Type u) [AddCommGroup M] [Module Γ(S,⊤) M]
    [Module.Flat Γ(S,⊤) M] [Module.Finite Γ(S,⊤) M]
    (p : PrimeSpectrum Γ(S,⊤)) :
    let g := affineCoefficientSpecMap S (CommRingCat.ofHom (algebraMap Γ(S,⊤) p.asIdeal.ResidueField))
    letI : Algebra Γ(S,⊤) Γ(Spec (.of p.asIdeal.ResidueField),⊤) :=
      (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    Module.rankAtStalk M p =
      Module.finrank Γ(Spec (.of p.asIdeal.ResidueField),⊤) (Γ(Spec (.of p.asIdeal.ResidueField),⊤) ⊗[Γ(S,⊤)] M) := by
  exact (Module.rankAtStalk_eq (M := M) p).trans
    (affineCoefficientSpec_tensor_finrank S M p.asIdeal.ResidueField).symm

end VasiuICM

#print axioms VasiuICM.affineCoefficientSpec_tensor_finrank
#print axioms VasiuICM.rankAtStalk_eq_actual_spec_tensor_finrank
