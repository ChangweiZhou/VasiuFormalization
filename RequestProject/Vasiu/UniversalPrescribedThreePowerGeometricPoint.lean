import RequestProject.Vasiu.UniversalGeometricPrescribedThreePowerBasis
import RequestProject.Vasiu.SpecOverNativeAlgebraMap

/-! Every actual geometric coefficient specialization has a point of the
prescribed higher-level refinement. The point is produced by the native
geometric basis lift, the ORIGINAL representing algebra, and the actual
closed-cut universal property. No nonempty-fibre premise is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K]

theorem exists_prescribedThreePower_geometricPoint (r : ℕ) :
    ∃ l : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (prescribedThreePowerAlgebra R r).carrier),
      l ≫ (prescribedThreePowerAlgebra R r).baseMap =
        Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)) := by
  let C := threePowerBasisAlgebra R r
  let D := prescribedThreePowerAlgebra R r
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let g := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))
  let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.carrier))
  obtain ⟨P,Q,hb,hP,hQ⟩ := universalGeometric_exists_prescribed_threePower_basis R K r
  let ψ := C.classify P Q hb
  let u := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  have hu : u ≫ t = g := by
    change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.carrier)) = _
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact ψ.commutes a
  have hspec : u ≫ C.first.val = P.val ∧ u ≫ C.second.val = Q.val :=
    C.classify_spec P Q hb
  have hp : u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t (3^r) C.first).val =
      (u ≫ t) ≫ (universalIntrinsicFirst R).val := by
    rw [G.native_nsmul_val,← Category.assoc,hspec.1,← G.native_nsmul_val g (3^r) P,hP,hu]
  have hq : u ≫ (G.toAnthropicRelativeGroupLaw.nsmul t (3^r) C.second).val =
      (u ≫ t) ≫ (universalIntrinsicSecond R).val := by
    rw [G.native_nsmul_val,← Category.assoc,hspec.2,← G.native_nsmul_val g (3^r) Q,hQ,hu]
  obtain ⟨l,hl,_⟩ := (D.lifting_iff (Spec (CommRingCat.of K)) u).mp ⟨hp,hq⟩
  refine ⟨l,?_⟩
  change l ≫ (D.cutMap ≫ t) = g
  rw [← Category.assoc,hl,hu]

theorem prescribedThreePower_geometricAlgHom_nonempty (r : ℕ) :
    Nonempty ((prescribedThreePowerAlgebra R r).carrier →ₐ[CoordinateRing R] K) := by
  obtain ⟨l,hl⟩ := exists_prescribedThreePower_geometricPoint R K r
  refine ⟨specOverNativeAlgHom l ?_⟩
  rw [← (prescribedThreePowerAlgebra R r).baseMap_eq_spec]
  exact hl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.exists_prescribedThreePower_geometricPoint
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePower_geometricAlgHom_nonempty
