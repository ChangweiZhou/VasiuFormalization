import RequestProject.Vasiu.PointedCubicModelAffineBaseChange
import RequestProject.Vasiu.OriginalGlobalPointedCubicFromScalarBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! ORIGINAL-ONLY local pointed elliptic cubic models over arbitrary schemes.
All coefficient descent, geometric connectedness, cubic scalar base change,
and infinity compatibility are produced by the imported checked chain.
This does not identify a separately defined chord-and-tangent group law. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem exists_local_pointed_elliptic_model_arbitrarySource
    {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom] (s : S) :
    ∃ U : S.affineOpens,
      ∃ V : (Spec (.of Γ(S,U.1))).affineOpens,
        s ∈ Set.range (V.1.ι ≫ U.2.fromSpec) ∧
        IsOpenImmersion (V.1.ι ≫ U.2.fromSpec) ∧
        letI : IsAffine V.1.toScheme := V.2
        HasPointedEllipticCubicModel (A.baseChange (V.1.ι ≫ U.2.fromSpec)) :=
  A.exists_local_pointed_elliptic_model_of_scalar_baseChange
    (fun C g hm => C.pointedCubicModel_affine_baseChange g hm) s

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_local_pointed_elliptic_model_arbitrarySource
