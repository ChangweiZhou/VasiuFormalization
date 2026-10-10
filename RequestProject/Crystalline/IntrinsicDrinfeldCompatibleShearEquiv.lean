import RequestProject.Crystalline.IntrinsicDrinfeldShearLaws
import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleShear

/-! # The natural shear equivalence within the original fixed-marking fibre

The inverse literally replaces `(P,Q)` by `(P+(n-m)Q,Q)`. Its lower marking
is unchanged because the forward shear preserves that marking and cancels
the proposed inverse. Thus both directions remain in the same actual fibre.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
variable {m n : ℕ} [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
variable (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n)

/-- The explicit inverse shear preserves the very same scaled lower pair. -/
theorem drinfeldPointLower_shear_sub
    {T : Type u} [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    G.drinfeldPointLower hm hn hmn (G.drinfeldPointShear hn (n - m) x) =
      G.drinfeldPointLower hm hn hmn x := by
  have h := G.drinfeldPointLower_shear hm hn hmn (G.drinfeldPointShear hn (n - m) x)
  rw [G.drinfeldPointShear_shear_sub hn (Nat.le_of_dvd (by omega : 0 < n) hmn)] at h
  exact h.symm

variable (b : G.DrinfeldPoints m R)

/-- The accepted forward compatible shear is natural for every test-algebra map. -/
theorem compatibleDrinfeldPointShear_map
    {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    (φ : T →ₐ[R] T') (x : G.CompatibleDrinfeldPoints hm hn hmn b T) :
    G.compatibleDrinfeldPointShear hm hn hmn b
        (G.compatibleDrinfeldPointMap hm hn hmn b φ x) =
      G.compatibleDrinfeldPointMap hm hn hmn b φ
        (G.compatibleDrinfeldPointShear hm hn hmn b x) := by
  apply Subtype.ext
  exact G.drinfeldPointShear_map hn m φ x.1

/-- The inverse remains a genuine basis with the original prescribed marking. -/
def compatibleDrinfeldPointShearInv
    {T : Type u} [CommRing T] [Algebra R T]
    (x : G.CompatibleDrinfeldPoints hm hn hmn b T) :
    G.CompatibleDrinfeldPoints hm hn hmn b T :=
  ⟨G.drinfeldPointShear hn (n - m) x.1,
    (G.drinfeldPointLower_shear_sub hm hn hmn x.1).trans x.2⟩

theorem compatibleDrinfeldPointShearInv_shear
    {T : Type u} [CommRing T] [Algebra R T]
    (x : G.CompatibleDrinfeldPoints hm hn hmn b T) :
    G.compatibleDrinfeldPointShearInv hm hn hmn b
        (G.compatibleDrinfeldPointShear hm hn hmn b x) = x := by
  apply Subtype.ext
  exact G.drinfeldPointShear_sub_shear hn (Nat.le_of_dvd (by omega : 0 < n) hmn) x.1

theorem compatibleDrinfeldPointShear_shearInv
    {T : Type u} [CommRing T] [Algebra R T]
    (x : G.CompatibleDrinfeldPoints hm hn hmn b T) :
    G.compatibleDrinfeldPointShear hm hn hmn b
        (G.compatibleDrinfeldPointShearInv hm hn hmn b x) = x := by
  apply Subtype.ext
  exact G.drinfeldPointShear_shear_sub hn (Nat.le_of_dvd (by omega : 0 < n) hmn) x.1

/-- The actual congruence shear is an equivalence on the original marked functor. -/
def compatibleDrinfeldPointShearEquiv
    (T : Type u) [CommRing T] [Algebra R T] :
    G.CompatibleDrinfeldPoints hm hn hmn b T ≃
      G.CompatibleDrinfeldPoints hm hn hmn b T where
  toFun := G.compatibleDrinfeldPointShear hm hn hmn b
  invFun := G.compatibleDrinfeldPointShearInv hm hn hmn b
  left_inv := G.compatibleDrinfeldPointShearInv_shear hm hn hmn b
  right_inv := G.compatibleDrinfeldPointShear_shearInv hm hn hmn b

/-- Naturality holds on all test algebras, with the same lower marking on both sides. -/
theorem compatibleDrinfeldPointShearEquiv_map
    {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    (φ : T →ₐ[R] T') (x : G.CompatibleDrinfeldPoints hm hn hmn b T) :
    G.compatibleDrinfeldPointShearEquiv hm hn hmn b T'
        (G.compatibleDrinfeldPointMap hm hn hmn b φ x) =
      G.compatibleDrinfeldPointMap hm hn hmn b φ
        (G.compatibleDrinfeldPointShearEquiv hm hn hmn b T x) :=
  G.compatibleDrinfeldPointShear_map hm hn hmn b φ x

end VasiuICM.CommGroupSchemeOver
