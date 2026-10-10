import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleShear
import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleTower

/-! # The same elementary shear commutes with actual level scaling

At every level the forward coefficient stays fixed. Scaling both original
sections commutes with that linear combination, so the action respects the
existing transition on the same prescribed-marking functor.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]

/-- Scaling the actual pair commutes with a shear of the same coefficient. -/
theorem drinfeldPointLower_shear_comm {m n : ℕ}
    [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n) (k : ℕ)
    {T : Type u} [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    G.drinfeldPointLower hm hn hmn (G.drinfeldPointShear hn k x) =
      G.drinfeldPointShear hm k (G.drinfeldPointLower hm hn hmn x) := by
  apply Subtype.ext
  apply Prod.ext
  · change G.toAnthropicRelativeGroupLaw.nsmul
        (Spec.map (CommRingCat.ofHom (algebraMap R T))) (n / m)
        (G.toAnthropicRelativeGroupLaw.linCombOver
          (Spec.map (CommRingCat.ofHom (algebraMap R T))) x.1.1 x.1.2 1 k) =
      G.toAnthropicRelativeGroupLaw.linCombOver
        (Spec.map (CommRingCat.ofHom (algebraMap R T)))
        (G.toAnthropicRelativeGroupLaw.nsmul _ (n / m) x.1.1)
        (G.toAnthropicRelativeGroupLaw.nsmul _ (n / m) x.1.2) 1 k
    rw [G.toAnthropicRelativeGroupLaw_linComb_nsmul,
      G.toAnthropicRelativeGroupLaw_linComb_scaled,
      Nat.one_mul, Nat.mul_one, Nat.mul_comm k (n / m)]
  · rfl

/-- The fixed-marking transition intertwines the same congruence shear at both levels. -/
theorem compatibleDrinfeldPointLower_shear {r m n : ℕ}
    [Etale (G.torsion r).hom] [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hr : 2 ≤ r) (hm : 2 ≤ m) (hn : 2 ≤ n) (hrm : r ∣ m) (hmn : m ∣ n)
    (b : G.DrinfeldPoints r R)
    {T : Type u} [CommRing T] [Algebra R T]
    (x : G.CompatibleDrinfeldPoints hr hn (dvd_trans hrm hmn) b T) :
    G.compatibleDrinfeldPointLower hr hm hn hrm hmn b
        (G.compatibleDrinfeldPointShear hr hn (dvd_trans hrm hmn) b x) =
      G.compatibleDrinfeldPointShear hr hm hrm b
        (G.compatibleDrinfeldPointLower hr hm hn hrm hmn b x) := by
  apply Subtype.ext
  exact G.drinfeldPointLower_shear_comm hm hn hmn r x.1

end VasiuICM.CommGroupSchemeOver
