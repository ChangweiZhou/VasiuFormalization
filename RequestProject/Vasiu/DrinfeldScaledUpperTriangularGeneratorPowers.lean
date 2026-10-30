import RequestProject.Vasiu.DrinfeldUpperTriangularGeneratorPowers
import RequestProject.Vasiu.ModularMatrixSectionReduction

/-! Actual scaled first generators before and after a higher-level matrix
reindex mutually generate whenever the lower residue is upper triangular.
The only torsion inputs concern the literal scaled original sections. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
  {n m : ℕ} [NeZero n] [NeZero m] (hnm : n ∣ m)
  (P Q : SchemeHomOver t G.hom) (k : ℕ)
  (hP : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t k P))^n = 1)
  (hQ : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t k Q))^n = 1)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod m))

local notation "Ar" => Matrix.GeneralLinearGroup.map (ZMod.castHom hnm (ZMod n)) A

include hP hQ in
theorem matrixFirstSection_lower_modular :
    G.toAnthropicRelativeGroupLaw.nsmul t k (G.matrixFirstSection t P Q A.val) =
      G.matrixFirstSection t (G.toAnthropicRelativeGroupLaw.nsmul t k P)
        (G.toAnthropicRelativeGroupLaw.nsmul t k Q) (Units.val (Ar)) :=
  G.modularColumn_lower_readback t hnm P Q k hP hQ (A.val 0 0) (A.val 1 0)

include hP hQ in
theorem scaled_upperTriangular_matrix_generator_powers
    (hn : 2 ≤ n) (hA : (Units.val (Ar)) 1 0 = 0) :
    schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t k P) =
      (schemeHomOverToOverHom
        (G.toAnthropicRelativeGroupLaw.nsmul t k (G.matrixFirstSection t P Q A.val))) ^
          ((Ar).inv 0 0).val ∧
    schemeHomOverToOverHom
        (G.toAnthropicRelativeGroupLaw.nsmul t k (G.matrixFirstSection t P Q A.val)) =
      (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t k P)) ^
        ((Units.val (Ar)) 0 0).val := by
  rw [G.matrixFirstSection_lower_modular t hnm P Q k hP hQ A]
  exact G.upperTriangular_matrix_generator_powers t _ _ hn hP hQ (Ar) hA

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.matrixFirstSection_lower_modular
#print axioms VasiuICM.CommGroupSchemeOver.scaled_upperTriangular_matrix_generator_powers
