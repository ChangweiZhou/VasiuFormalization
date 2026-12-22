import RequestProject.Vasiu.RelativeIdentityGoodParameterLocus
import RequestProject.Vasiu.OriginalLocalRelativeRigidity
import Mathlib.AlgebraicGeometry.PullbackCarrier

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Openness of the actual identity-range good locus. The essential extra
input is a literal zero-axis equality, not equality only on geometric points.
Local scheme rigidity then proves every nearby parameter is good. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {Y : Scheme.{u}} (A : AbelianSchemeCore Y)
  [SmoothOfRelativeDimension 1 A.hom]

theorem relativeIdentityGoodParameterLocus_isOpen
    {Z T : Scheme.{u}} (f : A.carrier ⟶ Z) (e : T ⟶ Z)
    (q : Z ⟶ T) (b : Y ⟶ T) (he : e ≫ q = 𝟙 T)
    (hf : f ≫ q = A.hom ≫ b) (haxis : A.one ≫ f = b ≫ e) :
    IsOpen (relativeIdentityGoodParameterLocus A.hom f e) := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  have hyconst : ∀ x : A.carrier, A.hom x = y → f x = e (b y) :=
    (mem_relativeIdentityGoodParameterLocus_iff A.hom f e q b he hf y).mp hy
  obtain ⟨U,hyU,hU⟩ :=
    A.exists_affine_local_factorization_through_identity f y (e (b y)) hyconst
  refine ⟨U.1,?_,U.1.2,hyU⟩
  intro y' hy'
  intro x hxy
  have hxU : A.hom x ∈ U.1 := hxy.symm ▸ hy'
  have hxrange : x ∈ Set.range (pullback.fst A.hom U.1.ι) := by
    rw [Scheme.Pullback.range_fst,Scheme.Opens.range_ι]
    exact hxU
  obtain ⟨w,hw⟩ := hxrange
  have hwEq : f (pullback.fst A.hom U.1.ι w) =
      f (A.one (U.1.ι (pullback.snd A.hom U.1.ι w))) :=
    congrArg (fun k : pullback A.hom U.1.ι ⟶ Z => k w) hU
  have haxisPoint : f (A.one (U.1.ι (pullback.snd A.hom U.1.ι w))) =
      e (b (U.1.ι (pullback.snd A.hom U.1.ι w))) :=
    congrArg (fun k : Y ⟶ Z => k (U.1.ι (pullback.snd A.hom U.1.ι w))) haxis
  refine ⟨b (U.1.ι (pullback.snd A.hom U.1.ι w)),?_⟩
  exact (hwEq.trans haxisPoint).symm.trans (congrArg f hw)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.relativeIdentityGoodParameterLocus_isOpen
