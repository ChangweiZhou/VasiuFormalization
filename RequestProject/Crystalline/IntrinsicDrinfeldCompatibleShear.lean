import RequestProject.Crystalline.IntrinsicDrinfeldBasisShear
import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleLevel

/-! # The elementary congruence shear on the actual marked Drinfeld tower

For `m ∣ n`, replacing `(P,Q)` by `(P+mQ,Q)` preserves the actual lower
marking, because scaling the added term by `n/m` gives `nQ = 0`.
In particular the shear by three acts within the fibre of a fixed genuine
level-three marking over every test algebra.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]

/-- The congruence shear has exactly the same scaled lower pair. -/
theorem drinfeldPointLower_shear {m n : ℕ}
    [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n)
    {T : Type u} [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    G.drinfeldPointLower hm hn hmn (G.drinfeldPointShear hn m x) =
      G.drinfeldPointLower hm hn hmn x := by
  apply Subtype.ext
  apply Prod.ext
  · change G.toAnthropicRelativeGroupLaw.nsmul
        (Spec.map (CommRingCat.ofHom (algebraMap R T))) (n / m)
        (G.toAnthropicRelativeGroupLaw.linCombOver
          (Spec.map (CommRingCat.ofHom (algebraMap R T))) x.1.1 x.1.2 1 m) =
      G.toAnthropicRelativeGroupLaw.nsmul
        (Spec.map (CommRingCat.ofHom (algebraMap R T))) (n / m) x.1.1
    exact G.toAnthropicRelativeGroupLaw_nsmul_shear_lower _ hmn x.1.1 x.1.2
      (x.2.generators_pow_eq_one G _ hn).2
  · rfl

/-- The actual shear stays in the fibre of the prescribed lower marking. -/
def compatibleDrinfeldPointShear {m n : ℕ}
    [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n) (b : G.DrinfeldPoints m R)
    {T : Type u} [CommRing T] [Algebra R T]
    (x : G.CompatibleDrinfeldPoints hm hn hmn b T) :
    G.CompatibleDrinfeldPoints hm hn hmn b T :=
  ⟨G.drinfeldPointShear hn m x.1,
    (G.drinfeldPointLower_shear hm hn hmn x.1).trans x.2⟩

/-- The congruence shear exists uniquely as a genuine basis with the same marking. -/
theorem existsUnique_compatibleDrinfeldPoint_shear {m n : ℕ}
    [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n) (b : G.DrinfeldPoints m R)
    {T : Type u} [CommRing T] [Algebra R T]
    (x : G.CompatibleDrinfeldPoints hm hn hmn b T) :
    ∃! y : G.CompatibleDrinfeldPoints hm hn hmn b T,
      y.1.1.1 = G.toAnthropicRelativeGroupLaw.linCombOver
        (Spec.map (CommRingCat.ofHom (algebraMap R T))) x.1.1.1 x.1.1.2 1 m ∧
      y.1.1.2 = x.1.1.2 := by
  refine ⟨G.compatibleDrinfeldPointShear hm hn hmn b x, ⟨rfl, rfl⟩, ?_⟩
  intro y hy
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext hy.1 hy.2

/-- The literal `(P+3Q,Q)` basis is unique in the fibre of the original level-three
marking, uniformly over arbitrary test algebras. -/
theorem existsUnique_compatibleDrinfeldPoint_shearThree {n : ℕ}
    [Etale (G.torsion 3).hom] [Etale (G.torsion n).hom]
    (hn : 2 ≤ n) (h3n : 3 ∣ n) (b : G.DrinfeldPoints 3 R)
    {T : Type u} [CommRing T] [Algebra R T]
    (x : G.CompatibleDrinfeldPoints (by decide : 2 ≤ 3) hn h3n b T) :
    ∃! y : G.CompatibleDrinfeldPoints (by decide : 2 ≤ 3) hn h3n b T,
      y.1.1.1 = G.toAnthropicRelativeGroupLaw.linCombOver
        (Spec.map (CommRingCat.ofHom (algebraMap R T))) x.1.1.1 x.1.1.2 1 3 ∧
      y.1.1.2 = x.1.1.2 :=
  G.existsUnique_compatibleDrinfeldPoint_shear (by decide : 2 ≤ 3) hn h3n b x

end VasiuICM.CommGroupSchemeOver
