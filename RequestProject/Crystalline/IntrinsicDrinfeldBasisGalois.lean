import RequestProject.Crystalline.IntrinsicDrinfeldBasisCoordinates
import RequestProject.Crystalline.IntrinsicDrinfeldLevelModuliDatum

/-! # Genuine rational bases fix every geometric torsion point

The actual divisor-basis condition exhausts the original geometric torsion.
Consequently a field automorphism fixing the two basis sections fixes all of
that torsion. A basis defined over the smaller field has this property under
every automorphism of the field extension, hence in particular under inertia.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]

/-- Fixing an actual basis fixes every original torsion point over a field. -/
theorem IsDrinfeldBasisOver.torsion_fixed_of_basis_fixed
    {K : Type u} [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    {n : ℕ} {P Q : SchemeHomOver t G.hom}
    (h : G.IsDrinfeldBasisOver n t P Q)
    (ψ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K)) (hψ : ψ ≫ t = t)
    (hP : schemeHomOverComp ψ hψ P = P) (hQ : schemeHomOverComp ψ hψ Q = Q)
    (x : SchemeHomOver t G.hom)
    (hx : G.toAnthropicRelativeGroupLaw.IsTorsionPoint t n x) :
    ψ ≫ x.1 = x.1 := by
  have hpow : (schemeHomOverToOverHom x) ^ n = 1 := by
    rw [← G.toAnthropicRelativeGroupLaw_nsmul t n x]
    exact congrArg schemeHomOverToOverHom hx
  obtain ⟨i, hi⟩ := h.exists_basisTuple_of_mulByN_eq G t x
    ((G.section_pow_eq_one_iff t x n).mp hpow)
  rw [← hi]
  unfold RelativeGroupLaw.basisTupleOver RelativeGroupLaw.linCombOver
  rw [← schemeHomOverComp_coe ψ hψ, G.toAnthropicRelativeGroupLaw.mul_natural,
    G.toAnthropicRelativeGroupLaw.nsmul_natural,
    G.toAnthropicRelativeGroupLaw.nsmul_natural, hP, hQ]

/-- Every endomorphism fixing the smaller field fixes the geometric torsion
specified by a genuine basis over that field. -/
theorem torsion_fixed_of_rational_drinfeldBasis
    {K Ω : Type u} [Field K] [Field Ω] [Algebra R K] [Algebra R Ω]
    {n : ℕ} (P : G.DrinfeldPoints n K) (φ : K →ₐ[R] Ω)
    (σ : Ω →ₐ[R] Ω) (hσ : σ.comp φ = φ)
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) G.hom)
    (hx : G.toAnthropicRelativeGroupLaw.IsTorsionPoint
      (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) n x) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.1 = x.1 := by
  let PΩ := G.drinfeldPointMap n φ P
  have hfixed : G.drinfeldPointMap n σ PΩ = PΩ := by
    rw [show G.drinfeldPointMap n σ PΩ =
      G.drinfeldPointMap n (σ.comp φ) P from (G.drinfeldPointMap_comp n φ σ P).symm,
      hσ]
  exact PΩ.2.torsion_fixed_of_basis_fixed G _ _ (algebraSpecMap_over σ)
    (congrArg (fun y : G.DrinfeldPoints n Ω => y.1.1) hfixed)
    (congrArg (fun y : G.DrinfeldPoints n Ω => y.1.2) hfixed) x hx

/-- The same conclusion in the field-automorphism form consumed by the
Néron–Ogg–Shafarevich producer. No algebraic closure or inertia hypothesis is
needed for this stronger fixation statement. -/
theorem torsion_fixed_of_rational_drinfeldBasis_algEquiv
    {K Ω : Type u} [Field K] [Field Ω] [Algebra R K] [Algebra K Ω]
    [Algebra R Ω] [IsScalarTower R K Ω]
    {n : ℕ} (P : G.DrinfeldPoints n K) (σ : Ω ≃ₐ[K] Ω)
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) G.hom)
    (hx : G.toAnthropicRelativeGroupLaw.IsTorsionPoint
      (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) n x) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ x.1 = x.1 := by
  exact G.torsion_fixed_of_rational_drinfeldBasis P (IsScalarTower.toAlgHom R K Ω)
    (σ.restrictScalars R).toAlgHom (by ext a; exact σ.commutes a) x hx

end VasiuICM.CommGroupSchemeOver
