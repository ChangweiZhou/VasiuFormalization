import RequestProject.Concrete.LevelModuliTower
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.ResidueField

/-! # Surjective geometric forgetting gives the original surjective transition

The actual representing algebras and their classifying morphism are retained.
An algebraic closure of each residue field turns a geometric lift of the
moduli point into a preimage of that point under the original scheme map.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory

namespace VasiuICM.LevelModuli

variable {A : Type u} [CommRing A] {D D' : LevelModuliDatum.{u} A}

/-- The original map between representing schemes is surjective whenever the
actual forgetful transformation lifts all algebraically closed field points. -/
theorem surjective_levelHom_of_geometric
    (P : LevelModuliPackageAbs A D) (P' : LevelModuliPackageAbs A D')
    (F : ModuliForget D' D)
    (hF : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra A K],
      Function.Surjective (F.forget (T := K))) :
    Function.Surjective
      (Spec.map (CommRingCat.ofHom (levelHom P P' F).toRingHom)) := by
  intro x
  let S := Spec (CommRingCat.of P.B₀)
  let K := AlgebraicClosure (S.residueField x)
  let s : Spec (CommRingCat.of K) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap (S.residueField x) K)) ≫
      S.fromSpecResidueField x
  let f := (Spec.preimage s).hom
  letI : Algebra A K := (f.comp (algebraMap A P.B₀)).toAlgebra
  let ψ : P.B₀ →ₐ[A] K := { toRingHom := f, commutes' := by intro a; rfl }
  obtain ⟨y, hy⟩ := hF K (D.map ψ P.univ)
  let q := P'.classify y
  have hq : q.comp (levelHom P P' F) = ψ := by
    apply P.algHom_ext
    rw [D.map_comp, map_levelHom, ← F.forget_map]
    change F.forget (D'.map (P'.classify y) P'.univ) = _
    rw [P'.map_classify]
    exact hy
  have hmaps : Spec.map (CommRingCat.ofHom q.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (levelHom P P' F).toRingHom) = s := by
    rw [← Spec.map_comp]
    have hh : CommRingCat.ofHom (levelHom P P' F).toRingHom ≫
        CommRingCat.ofHom q.toRingHom = CommRingCat.ofHom f := by
      apply CommRingCat.hom_ext
      exact congrArg AlgHom.toRingHom hq
    rw [hh]
    exact Spec.map_preimage s
  let k : Spec (CommRingCat.of K) := default
  refine ⟨Spec.map (CommRingCat.ofHom q.toRingHom) k, ?_⟩
  change (Spec.map (CommRingCat.ofHom q.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (levelHom P P' F).toRingHom)) k = x
  rw [hmaps]
  exact S.fromSpecResidueField_apply x _

end VasiuICM.LevelModuli
