import RequestProject.Crystalline.IntrinsicDrinfeldBasisGalois

/-! # Galois fixation on the actual generic-fibre carrier

The original rational basis fixes geometric torsion on the literal pullback
commutative group scheme, retaining its multiplication and identity morphisms.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

theorem isTorsionPoint_iff_mulByN {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t G.hom) :
    G.toAnthropicRelativeGroupLaw.IsTorsionPoint t n x ↔
      x.1 ≫ G.mulByN n = t ≫ G.one := by
  rw [← G.section_pow_eq_one_iff t x n]
  constructor
  · intro h
    rw [← G.toAnthropicRelativeGroupLaw_nsmul t n x]
    exact congrArg schemeHomOverToOverHom h
  · intro h
    apply (schemeHomOverEquivOverHom t G.hom).injective
    change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
    rw [G.toAnthropicRelativeGroupLaw_nsmul t n x, h]
    rfl

variable [IsSeparated G.hom]

/-- Fixation on the literal base-changed group scheme, not a replacement point
set. This is the geometric carrier used by the good-reduction theorem. -/
theorem baseChange_torsion_fixed_of_rational_drinfeldBasis
    {K Ω : Type u} [Field K] [Field Ω] [Algebra R K] [Algebra R Ω]
    {n : ℕ} (P : G.DrinfeldPoints n K) (φ : K →ₐ[R] Ω)
    (σ : Ω →ₐ[R] Ω) (hσ : σ.comp φ = φ)
    (x : SchemeHomOver (Spec.map (CommRingCat.ofHom φ.toRingHom))
      (G.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).hom)
    (hx : (G.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).toAnthropicRelativeGroupLaw.IsTorsionPoint
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) n x) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.1 = x.1 := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let t := Spec.map (CommRingCat.ofHom φ.toRingHom)
  let tR := Spec.map (CommRingCat.ofHom (algebraMap R Ω))
  let ψ := Spec.map (CommRingCat.ofHom σ.toRingHom)
  have ht : t ≫ s = tR := algebraSpecMap_over φ
  let y : SchemeHomOver tR G.hom :=
    ⟨x.1 ≫ pullback.fst G.hom s, by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change (x.1 ≫ (G.baseChange s).hom) ≫ s = tR
      rw [x.2, ht]⟩
  have hxm : x.1 ≫ (G.baseChange s).mulByN n = t ≫ (G.baseChange s).one :=
    ((G.baseChange s).isTorsionPoint_iff_mulByN t n x).mp hx
  have hym : y.1 ≫ G.mulByN n = tR ≫ G.one := by
    change (x.1 ≫ pullback.fst G.hom s) ≫ G.mulByN n = _
    rw [Category.assoc, ← G.mulByN_baseChange s n, ← Category.assoc, hxm,
      Category.assoc, G.baseChange_one_comp_fst s, ← Category.assoc, ht]
  have hy := G.torsion_fixed_of_rational_drinfeldBasis P φ σ hσ y
    ((G.isTorsionPoint_iff_mulByN tR n y).mpr hym)
  have hψt : ψ ≫ t = t := by
    rw [show ψ ≫ t = Spec.map (CommRingCat.ofHom (σ.comp φ).toRingHom) from
      (Spec.map_comp (CommRingCat.ofHom φ.toRingHom)
        (CommRingCat.ofHom σ.toRingHom)).symm, hσ]
  apply pullback.hom_ext
  · exact (Category.assoc ψ x.1 (pullback.fst G.hom s)).trans hy
  · rw [Category.assoc]
    change ψ ≫ (x.1 ≫ (G.baseChange s).hom) = x.1 ≫ (G.baseChange s).hom
    rw [x.2, hψt]

end VasiuICM.CommGroupSchemeOver
