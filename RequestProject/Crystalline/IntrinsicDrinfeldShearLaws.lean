import RequestProject.Crystalline.IntrinsicDrinfeldBasisShear

/-! # Naturality and inverse laws for the actual elementary shear

The inverse of the coefficient-`k` shear at level `n` is the coefficient-`n-k`
shear when `k ≤ n`. The inverse identities use torsion deduced from the
original intrinsic basis condition, uniformly over arbitrary test algebras.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

/-- Pullback commutes with the literal two-section linear combination. -/
theorem toAnthropicRelativeGroupLaw_linComb_comp {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (t' : T' ⟶ Spec (CommRingCat.of R))
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (P Q : SchemeHomOver t G.hom) (a b : ℕ) :
    schemeHomOverComp ψ hψ (G.toAnthropicRelativeGroupLaw.linCombOver t P Q a b) =
      G.toAnthropicRelativeGroupLaw.linCombOver t'
        (schemeHomOverComp ψ hψ P) (schemeHomOverComp ψ hψ Q) a b := by
  unfold RelativeGroupLaw.linCombOver
  rw [G.toAnthropicRelativeGroupLaw.mul_natural,
    G.toAnthropicRelativeGroupLaw.nsmul_natural,
    G.toAnthropicRelativeGroupLaw.nsmul_natural]

variable [IsSeparated G.hom]

/-- Shearing the original sections commutes with every test-algebra map. -/
theorem drinfeldPointShear_map {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    (φ : T →ₐ[R] T') (x : G.DrinfeldPoints n T) :
    G.drinfeldPointShear hn k (G.drinfeldPointMap n φ x) =
      G.drinfeldPointMap n φ (G.drinfeldPointShear hn k x) := by
  apply Subtype.ext
  apply Prod.ext
  · exact (G.toAnthropicRelativeGroupLaw_linComb_comp _ _
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) (algebraSpecMap_over φ)
      x.1.1 x.1.2 1 k).symm
  · rfl

/-- Composition adds the two actual shear coefficients. -/
theorem drinfeldPointShear_add {n : ℕ} (hn : 2 ≤ n) (a b : ℕ)
    {T : Type u} [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    G.drinfeldPointShear hn a (G.drinfeldPointShear hn b x) =
      G.drinfeldPointShear hn (b + a) x := by
  apply Subtype.ext
  apply Prod.ext
  · change G.toAnthropicRelativeGroupLaw.linCombOver
        (Spec.map (CommRingCat.ofHom (algebraMap R T)))
        (G.toAnthropicRelativeGroupLaw.linCombOver
          (Spec.map (CommRingCat.ofHom (algebraMap R T))) x.1.1 x.1.2 1 b) x.1.2 1 a =
      G.toAnthropicRelativeGroupLaw.linCombOver
        (Spec.map (CommRingCat.ofHom (algebraMap R T))) x.1.1 x.1.2 1 (b + a)
    simpa only [Nat.mul_one] using!
      G.toAnthropicRelativeGroupLaw_linComb_shear _ x.1.1 x.1.2 b 1 a
  · rfl

/-- Shearing by the full level is the identity because the second section is torsion. -/
theorem drinfeldPointShear_level {n : ℕ} (hn : 2 ≤ n)
    {T : Type u} [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    G.drinfeldPointShear hn n x = x := by
  apply Subtype.ext
  apply Prod.ext
  · apply (schemeHomOverEquivOverHom _ G.hom).injective
    change schemeHomOverToOverHom
        (G.toAnthropicRelativeGroupLaw.linCombOver
          (Spec.map (CommRingCat.ofHom (algebraMap R T))) x.1.1 x.1.2 1 n) =
      schemeHomOverToOverHom x.1.1
    rw [G.toAnthropicRelativeGroupLaw_linComb, pow_one,
      (x.2.generators_pow_eq_one G _ hn).2, mul_one]
  · rfl

/-- The coefficient `n-k` shear is a left inverse of the coefficient `k` shear. -/
theorem drinfeldPointShear_sub_shear {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    {T : Type u} [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    G.drinfeldPointShear hn (n - k) (G.drinfeldPointShear hn k x) = x := by
  rw [G.drinfeldPointShear_add, Nat.add_sub_of_le hk, G.drinfeldPointShear_level]

/-- The same coefficient `n-k` shear is also a right inverse. -/
theorem drinfeldPointShear_shear_sub {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    {T : Type u} [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    G.drinfeldPointShear hn k (G.drinfeldPointShear hn (n - k) x) = x := by
  rw [G.drinfeldPointShear_add, Nat.sub_add_cancel hk, G.drinfeldPointShear_level]

/-- The natural equivalence has a literal arithmetic inverse on its sections. -/
def drinfeldPointShearEquiv {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    (T : Type u) [CommRing T] [Algebra R T] : G.DrinfeldPoints n T ≃ G.DrinfeldPoints n T where
  toFun := G.drinfeldPointShear hn k
  invFun := G.drinfeldPointShear hn (n - k)
  left_inv := G.drinfeldPointShear_sub_shear hn hk
  right_inv := G.drinfeldPointShear_shear_sub hn hk

end VasiuICM.CommGroupSchemeOver
