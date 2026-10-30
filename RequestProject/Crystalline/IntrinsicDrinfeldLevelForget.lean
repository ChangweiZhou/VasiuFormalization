import RequestProject.Crystalline.IntrinsicDrinfeldLevelLowering
import RequestProject.Crystalline.IntrinsicDrinfeldLevelModuliDatum
import RequestProject.Concrete.LevelModuliTower

/-! # Actual natural level-forgetting maps

The maps scale the two original sections and preserve their literal divisor
basis condition by the geometric lower-kernel theorem. Their identity and
composition laws supply the existing principal-level tower interface.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]

theorem drinfeld_nsmul_nsmul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (a b : ℕ) (P : SchemeHomOver t G.hom) :
    G.toAnthropicRelativeGroupLaw.nsmul t a
        (G.toAnthropicRelativeGroupLaw.nsmul t b P) =
      G.toAnthropicRelativeGroupLaw.nsmul t (b * a) P := by
  apply (schemeHomOverEquivOverHom t G.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  simp only [G.toAnthropicRelativeGroupLaw_nsmul, pow_mul]

theorem drinfeld_quotient_comp {l m n : ℕ} (hl : 0 < l)
    (hlm : l ∣ m) (hmn : m ∣ n) : n / l = (n / m) * (m / l) := by
  apply Nat.eq_of_mul_eq_mul_right hl
  rw [Nat.div_mul_cancel (dvd_trans hlm hmn), Nat.mul_assoc,
    Nat.div_mul_cancel hlm, Nat.div_mul_cancel hmn]

def drinfeldPointLower {m n : ℕ} [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n)
    {T : Type u} [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    G.DrinfeldPoints m T :=
  ⟨(G.toAnthropicRelativeGroupLaw.nsmul _ (n / m) x.1.1,
    G.toAnthropicRelativeGroupLaw.nsmul _ (n / m) x.1.2),
    x.2.lower_schemeTest G _ hm hn hmn⟩

theorem drinfeldPointLower_map {m n : ℕ}
    [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n)
    {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    (φ : T →ₐ[R] T') (x : G.DrinfeldPoints n T) :
    G.drinfeldPointLower hm hn hmn (G.drinfeldPointMap n φ x) =
      G.drinfeldPointMap m φ (G.drinfeldPointLower hm hn hmn x) := by
  apply Subtype.ext
  apply Prod.ext
  · exact (G.toAnthropicRelativeGroupLaw.nsmul_natural _ _
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) (algebraSpecMap_over φ) (n / m) x.1.1).symm
  · exact (G.toAnthropicRelativeGroupLaw.nsmul_natural _ _
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) (algebraSpecMap_over φ) (n / m) x.1.2).symm

theorem drinfeldPointLower_self {n : ℕ} [Etale (G.torsion n).hom] (hn : 2 ≤ n)
    {T : Type u} [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    G.drinfeldPointLower hn hn (dvd_refl n) x = x := by
  apply Subtype.ext
  change (G.toAnthropicRelativeGroupLaw.nsmul _ (n / n) x.1.1,
    G.toAnthropicRelativeGroupLaw.nsmul _ (n / n) x.1.2) = x.1
  rw [Nat.div_self (by omega), RelativeGroupLaw.nsmul_one_apply,
    RelativeGroupLaw.nsmul_one_apply]

theorem drinfeldPointLower_comp {l m n : ℕ}
    [Etale (G.torsion l).hom] [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hl : 2 ≤ l) (hm : 2 ≤ m) (hn : 2 ≤ n) (hlm : l ∣ m) (hmn : m ∣ n)
    {T : Type u} [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    G.drinfeldPointLower hl hn (dvd_trans hlm hmn) x =
      G.drinfeldPointLower hl hm hlm (G.drinfeldPointLower hm hn hmn x) := by
  apply Subtype.ext
  apply Prod.ext
  · change G.toAnthropicRelativeGroupLaw.nsmul _ (n / l) x.1.1 =
      G.toAnthropicRelativeGroupLaw.nsmul _ (m / l)
        (G.toAnthropicRelativeGroupLaw.nsmul _ (n / m) x.1.1)
    rw [G.drinfeld_nsmul_nsmul, drinfeld_quotient_comp (by omega) hlm hmn]
  · change G.toAnthropicRelativeGroupLaw.nsmul _ (n / l) x.1.2 =
      G.toAnthropicRelativeGroupLaw.nsmul _ (m / l)
        (G.toAnthropicRelativeGroupLaw.nsmul _ (n / m) x.1.2)
    rw [G.drinfeld_nsmul_nsmul, drinfeld_quotient_comp (by omega) hlm hmn]

/-- The actual section-scaling map as a natural transformation of the represented data. -/
def drinfeldModuliForget (j₀ : R) {m n : ℕ}
    [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n) :
    LevelModuli.ModuliForget (G.drinfeldLevelModuliDatum n j₀)
      (G.drinfeldLevelModuliDatum m j₀) where
  forget := G.drinfeldPointLower hm hn hmn
  forget_map := G.drinfeldPointLower_map hm hn hmn

end VasiuICM.CommGroupSchemeOver

#print axioms VasiuICM.CommGroupSchemeOver.drinfeldPointLower
#print axioms VasiuICM.CommGroupSchemeOver.drinfeldPointLower_map
#print axioms VasiuICM.CommGroupSchemeOver.drinfeldPointLower_self
#print axioms VasiuICM.CommGroupSchemeOver.drinfeldPointLower_comp
#print axioms VasiuICM.CommGroupSchemeOver.drinfeldModuliForget
