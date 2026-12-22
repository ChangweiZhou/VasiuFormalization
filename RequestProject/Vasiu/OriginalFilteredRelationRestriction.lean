import RequestProject.Vasiu.OriginalFilteredWeierstrassRelation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The literal fixed-coefficient native section equation. Naming it does not
replace the original products, order maps, or structural scalar actions. -/
def IdentityDivisorFilteredRelation
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (a1 a2 a3 a4 a6 : Γ(S,⊤)) : Prop :=
      A.identityDivisorBaseProduct 3 3 ⊤ y y -
        A.identityDivisorBaseProduct 2 4 ⊤ x (A.identityDivisorBaseProduct 2 2 ⊤ x x) =
      (((a6 • A.identityDivisorBaseConstants 6 ⊤ 1 +
        a4 • A.identityDivisorBaseOrderMap (show 2 ≤ 6 by omega) x) +
        a3 • A.identityDivisorBaseOrderMap (show 3 ≤ 6 by omega) y) +
        a2 • A.identityDivisorBaseOrderMap (show 4 ≤ 6 by omega)
          (A.identityDivisorBaseProduct 2 2 ⊤ x x)) +
        a1 • A.identityDivisorBaseOrderMap (show 5 ≤ 6 by omega)
          (A.identityDivisorBaseProduct 2 3 ⊤ x y)

/-- The corresponding equation on an arbitrary carrier open, with all base
coefficients transported by the literal structure-map appLE. -/
def IdentityDivisorLocalFilteredRelation (W : A.carrier.Opens)
    (x : Γ(A.identityDivisorModule 2,W)) (y : Γ(A.identityDivisorModule 3,W))
    (a1 a2 a3 a4 a6 : Γ(S,⊤)) : Prop :=
      (A.identityDivisorBilinearProduct 3 3).app W le_top y y -
        (A.identityDivisorBilinearProduct 2 4).app W le_top x
          ((A.identityDivisorBilinearProduct 2 2).app W le_top x x) =
      (((((A.hom.appLE ⊤ W (by simp)).hom a6) •
          Hom.app (A.unitToIdentityDivisor 6) W (1 : Γ(A.carrier,W)) +
        ((A.hom.appLE ⊤ W (by simp)).hom a4) •
          Hom.app (A.identityDivisorOrderMap (show 2 ≤ 6 by omega)) W x) +
        ((A.hom.appLE ⊤ W (by simp)).hom a3) •
          Hom.app (A.identityDivisorOrderMap (show 3 ≤ 6 by omega)) W y) +
        ((A.hom.appLE ⊤ W (by simp)).hom a2) •
          Hom.app (A.identityDivisorOrderMap (show 4 ≤ 6 by omega)) W
            ((A.identityDivisorBilinearProduct 2 2).app W le_top x x)) +
        ((A.hom.appLE ⊤ W (by simp)).hom a1) •
          Hom.app (A.identityDivisorOrderMap (show 5 ≤ 6 by omega)) W
            ((A.identityDivisorBilinearProduct 2 3).app W le_top x y)

/-- Restrict the SAME fixed-coefficient native relation to ANY carrier open.
This avoids independent existential coefficient choices on different charts. -/
theorem identityDivisor_filtered_relation_restrict
    (W : A.carrier.Opens)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (hrel : A.IdentityDivisorFilteredRelation x y a1 a2 a3 a4 a6) :
    A.IdentityDivisorLocalFilteredRelation W
      ((A.identityDivisorModule 2).presheaf.map (homOfLE le_top).op x)
      ((A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op y)
      a1 a2 a3 a4 a6 := by
  dsimp only [IdentityDivisorFilteredRelation] at hrel
  let r (n : ℕ) (s : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
      Γ(A.identityDivisorModule n,W) :=
    (A.identityDivisorModule n).presheaf.map (homOfLE le_top).op s
  have radd (n : ℕ) (s z : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
      r n (s+z) = r n s + r n z := map_add _ _ _
  have rsub (n : ℕ) (s z : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
      r n (s-z) = r n s - r n z := map_sub _ _ _
  have rsmul (n : ℕ) (a : Γ(S,⊤))
      (s : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
      r n (a • s) = (A.hom.appLE ⊤ W (by simp)).hom a • r n s :=
    (A.identityDivisorModule n).map_smul (homOfLE le_top) (A.hom.appTop.hom a) s
  have rprod (m n : ℕ)
      (s : Γ((pushforward A.hom).obj (A.identityDivisorModule m),⊤))
      (z : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
      r (m+n) (A.identityDivisorBaseProduct m n ⊤ s z) =
      (A.identityDivisorBilinearProduct m n).app W le_top (r m s) (r n z) :=
    (A.identityDivisorBilinearProduct m n).naturality le_top le_top s z
  have rord {m n : ℕ} (h : m ≤ n)
      (s : Γ((pushforward A.hom).obj (A.identityDivisorModule m),⊤)) :
      r n (A.identityDivisorBaseOrderMap h s) =
        Hom.app (A.identityDivisorOrderMap h) W (r m s) := by
    exact (ConcreteCategory.congr_hom
      ((Hom.mapPresheaf (A.identityDivisorOrderMap h)).naturality
        (homOfLE (show W ≤ ⊤ from le_top)).op) s).symm
  have rconst (n : ℕ) : r n (A.identityDivisorBaseConstants n ⊤ 1) =
      Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier,W)) := by
    change (A.identityDivisorModule n).presheaf.map (homOfLE le_top).op
      (Hom.app (A.unitToIdentityDivisor n) ⊤ (A.hom.appTop 1)) = _
    rw [map_one]
    have hn := ConcreteCategory.congr_hom
      ((Hom.mapPresheaf (A.unitToIdentityDivisor n)).naturality
        (homOfLE (show W ≤ ⊤ from le_top)).op) (1 : Γ(A.carrier,⊤))
    change Hom.app (A.unitToIdentityDivisor n) W
      (A.carrier.presheaf.map (homOfLE le_top).op (1 : Γ(A.carrier,⊤))) = _ at hn
    simpa only [map_one] using! hn.symm
  have hlocal := congrArg (r 6) hrel
  simp only [radd,rsub,rsmul,rord,rconst] at hlocal
  simp only [rprod 3 3,rprod 2 4,rprod 2 2,rprod 2 3] at hlocal
  exact hlocal

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_filtered_relation_restrict
