import RequestProject.Vasiu.StandardModularUniversalDrinfeldGeometricPoints

/-! # Constant rank of the original invertible torsion kernel

The genuine geometric divisor basis determines the rank at every original
base point. This uses the existing finite-flat scheme rank, not a replacement
of the kernel by a separately chosen split algebra.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

theorem universalAbelianScheme_torsion_finrank
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R))
    (x : Spec (CommRingCat.of (CoordinateRing R))) :
    ((universalAbelianScheme R).torsion n).hom.finrank x = n * n := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  haveI : SmoothOfRelativeDimension 1 G.hom := projectiveCurveToBase_smoothOfRelativeDimension R
  haveI : IsFinite (G.torsion n).hom := universalAbelianScheme_torsion_isFinite R n hn
  haveI : Etale (G.torsion n).hom := universalAbelianScheme_torsion_etale R n hn
  let S := Spec (CommRingCat.of (CoordinateRing R))
  let K := AlgebraicClosure (S.residueField x)
  let s : Spec (CommRingCat.of K) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap (S.residueField x) K)) ≫
      S.fromSpecResidueField x
  let f := (Spec.preimage s).hom
  have hf : Spec.map (CommRingCat.ofHom f) = s := Spec.map_preimage s
  obtain ⟨P, Q, hPQ⟩ := universalAbelianScheme_exists_geometricDrinfeldBasis R n hn f
  let k : Spec (CommRingCat.of K) := default
  have hx : Spec.map (CommRingCat.ofHom f) k = x := by
    rw [hf]
    exact S.fromSpecResidueField_apply x _
  have h := CommGroupSchemeOver.IsDrinfeldBasisOver.torsion_finrank_at G hPQ k
  simpa only [hx] using! h

theorem universalAbelianScheme_torsion_finrank_eq_const
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R)) :
    ((universalAbelianScheme R).torsion n).hom.finrank = fun _ => n * n := by
  funext x
  exact universalAbelianScheme_torsion_finrank R n hn x

end VasiuICM.StandardModularUniversalProjectiveCurve
