import RequestProject.Vasiu.ProjectiveLineGenericParameter

/-! Literal chart naturality for the supplied parameter under an actual
base-algebra homomorphism. No renamed parameter or coordinate invariance. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

theorem genericParameterMap_naturality
    (K R F : Type u) [CommRing K] [CommRing R] [CommRing F]
    [Algebra K R] [Algebra K F] (j : R →ₐ[K] F) (t : R) :
    Spec.map (CommRingCat.ofHom j.toRingHom) ≫ genericParameterMap K R t =
      genericParameterMap K F (j t) := by
  unfold genericParameterMap
  rw [← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  ext a
  change j (Polynomial.eval₂ (algebraMap K R) t
    (chartEquiv (R := K) 0 1 (by decide) a)) =
      Polynomial.eval₂ (algebraMap K F) (j t) (chartEquiv (R := K) 0 1 (by decide) a)
  have hc : j.toRingHom.comp (algebraMap K R) = algebraMap K F :=
    RingHom.ext (fun r => j.commutes r)
  have hh := Polynomial.hom_eval₂ (f := algebraMap K R) (g := j.toRingHom)
      (p := chartEquiv (R := K) 0 1 (by decide) a) t
  rw [hc] at hh
  exact hh

end VasiuICM.ProjectiveLine

#print axioms VasiuICM.ProjectiveLine.genericParameterMap_naturality
