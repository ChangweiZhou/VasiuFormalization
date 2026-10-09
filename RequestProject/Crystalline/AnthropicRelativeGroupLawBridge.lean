import RequestProject.Crystalline.MultiplicationByN
import RequestProject.Reuse.AnthropicRelativeGroupLawKernel

/-!
# Connecting the actual group scheme to the Anthropic relative-group interface

This is a carrier-preserving adapter. It uses the already proved group-object
structure on `Over S`; it does not reconstruct a Weierstrass group law or add
ring hypotheses. The equality of multiplication morphisms is proved for every
natural number, so donor geometry applies to the intrinsic `mulByN`.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

/-- The existing group object supplies the donor's natural relative group law. -/
def toAnthropicRelativeGroupLaw : RelativeGroupLaw R G.hom where
  mul t x y := (schemeHomOverEquivOverHom t G.hom).symm
    (schemeHomOverEquivOverHom t G.hom x * schemeHomOverEquivOverHom t G.hom y)
  one t := (schemeHomOverEquivOverHom t G.hom).symm 1
  inv t x := (schemeHomOverEquivOverHom t G.hom).symm
    (schemeHomOverEquivOverHom t G.hom x)⁻¹
  mul_assoc t x y z := by
    apply (schemeHomOverEquivOverHom t G.hom).injective
    simp only [Equiv.apply_symm_apply]
    exact mul_assoc _ _ _
  one_mul t x := by
    apply (schemeHomOverEquivOverHom t G.hom).injective
    simp only [Equiv.apply_symm_apply, one_mul]
  mul_one t x := by
    apply (schemeHomOverEquivOverHom t G.hom).injective
    simp only [Equiv.apply_symm_apply, mul_one]
  inv_mul_cancel t x := by
    apply (schemeHomOverEquivOverHom t G.hom).injective
    simp only [Equiv.apply_symm_apply, inv_mul_cancel]
  mul_natural t t' ψ hψ x y := by
    apply Subtype.ext
    exact congrArg (fun k : Over.mk t' ⟶ G.overObj => k.left)
      (MonObj.comp_mul (Over.homMk ψ hψ)
        (schemeHomOverToOverHom x) (schemeHomOverToOverHom y))

/-- Commutativity comes from the existing commutative group object. -/
theorem toAnthropicRelativeGroupLaw_commutative :
    G.toAnthropicRelativeGroupLaw.IsCommutative := by
  intro T t x y
  apply (schemeHomOverEquivOverHom t G.hom).injective
  change (schemeHomOverEquivOverHom t G.hom)
      ((schemeHomOverEquivOverHom t G.hom).symm
        (schemeHomOverToOverHom x * schemeHomOverToOverHom y)) =
    (schemeHomOverEquivOverHom t G.hom)
      ((schemeHomOverEquivOverHom t G.hom).symm
        (schemeHomOverToOverHom y * schemeHomOverToOverHom x))
  simp only [Equiv.apply_symm_apply]
  exact _root_.mul_comm _ _

/-- The donor's recursive multiplication is exactly the power operation
on the represented point group. -/
theorem toAnthropicRelativeGroupLaw_nsmul {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t G.hom) :
    schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t n x) =
      (schemeHomOverToOverHom x) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change schemeHomOverToOverHom
        (overHomToSchemeHomOver
          (schemeHomOverToOverHom
              (G.toAnthropicRelativeGroupLaw.nsmul t n x) *
            schemeHomOverToOverHom x)) = _
    rw [schemeHomOverToOverHom_overHomToSchemeHomOver, ih, pow_succ]

/-- The two actual scheme endomorphisms agree, for every natural multiplier. -/
@[simp] theorem toAnthropicRelativeGroupLaw_schemeNsmul (n : ℕ) :
    G.toAnthropicRelativeGroupLaw.schemeNsmul n = G.mulByN n := by
  have h := G.toAnthropicRelativeGroupLaw_nsmul G.hom n
    (GoodReductionJacobian.RelativeGroupLaw.idPoint (f := G.hom))
  exact congrArg (fun k : G.overObj ⟶ G.overObj => k.left) h

/-- The donor's identity section is the original identity section. -/
@[simp] theorem toAnthropicRelativeGroupLaw_one :
    (G.toAnthropicRelativeGroupLaw.one (𝟙 (Spec (CommRingCat.of R)))).1 = G.one := by
  change (𝟙 (Spec (CommRingCat.of R))) ≫ G.one = G.one
  exact Category.id_comp _

end VasiuICM.CommGroupSchemeOver

