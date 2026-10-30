import RequestProject.Vasiu.NativeFullBasisIndexHom
import RequestProject.Vasiu.ResidualModularIndexMatrix

/-! Arbitrary full GL source reindexing, with the full basis produced from
the original one. No triangular or kernel-preserving condition is imposed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open DrinfeldMatrixIndex
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (m : ℕ) [NeZero m] (hm : 2≤m)
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver m (𝟙 _) A B)
variable (P : Matrix.GeneralLinearGroup (Fin 2) (ZMod m))
local notation "G" => projectiveCommGroupScheme W
local notation "AP" => CommGroupSchemeOver.matrixFirstSection G (𝟙 _) A B (Units.val P)
local notation "BP" => CommGroupSchemeOver.matrixSecondSection G (𝟙 _) A B (Units.val P)
include hm hb in
theorem nativeFullBasis_matrix_basis : (G).IsDrinfeldBasisOver m (𝟙 _) AP BP := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  letI : IsSeparated (projectiveCommGroupScheme W).hom :=
    inferInstanceAs (IsSeparated (structureMorphism W))
  exact hb.matrix G hm P
local notation "hbP" => nativeFullBasis_matrix_basis W m hm A B hb P
local notation "F" => nativeFullBasisIndexHom W m hm A B hb

theorem nativeFullBasisIndexHom_matrix (z : ZMod m × ZMod m) :
    nativeFullBasisIndexHom W m hm AP BP hbP (Multiplicative.ofAdd z) =
      F (Multiplicative.ofAdd (pairMap P.val z)) := by
  have h0 : F (Multiplicative.ofAdd (P.val 0 0,P.val 1 0)) = schemeHomOverToOverHom AP :=
    (G).drinfeldIndexHom_apply (𝟙 _) A B _ _ _
  have h1 : F (Multiplicative.ofAdd (P.val 0 1,P.val 1 1)) = schemeHomOverToOverHom BP :=
    (G).drinfeldIndexHom_apply (𝟙 _) A B _ _ _
  have hh := DrinfeldMatrixIndex.indexHom_pairMap F P.val z
  rw [h0,h1] at hh
  change (schemeHomOverToOverHom AP)^z.1.val * (schemeHomOverToOverHom BP)^z.2.val = _
  exact hh.symm

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeFullBasisIndexHom_matrix
