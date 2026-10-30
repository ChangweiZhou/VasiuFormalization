import RequestProject.Vasiu.NativeCubicCyclicDualMultiplication
import RequestProject.Vasiu.NativeGroupHomCancelCover
import RequestProject.Crystalline.TorsionScheme

/-! The produced dual multiplication factor is a native group-object
morphism. This is proved by actual product-cover cancellation, not assumed
from pointedness or from target smoothness. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
open MonoidalCategory CartesianMonoidalCategory
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

def nativeCyclicDualOverHom : (nativeCyclicQuotientCommGroup W n hu P Q hn hb).overObj ⟶
    (projectiveCommGroupScheme W).overObj :=
  Over.homMk (nativeCyclicDual W n hu P Q hn hb)
    (nativeCyclicDual_over W n hu P Q hn hb)

instance nativeCyclicDualOverHom_isMonHom :
    IsMonHom (nativeCyclicDualOverHom W n hu P Q hn hb) := by
  let f := (nativeCyclicQuotientGroupHom W n hu P Q hn hb).hom.hom
  have hq := nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb
  letI : Etale f.left := hq.2.1
  letI : Surjective f.left := hq.2.2
  letI : Epi (f ⊗ₘ f) := overTensorHom_epi_of_etale_surjective f
  have hcomp : f ≫ nativeCyclicDualOverHom W n hu P Q hn hb =
      (projectiveCommGroupScheme W).mulByNOver n := by
    apply Over.OverMorphism.ext
    exact nativeCyclicQuotientProjection_dual W n hu P Q hn hb
  letI : IsMonHom (f ≫ nativeCyclicDualOverHom W n hu P Q hn hb) := by
    rw [hcomp]
    infer_instance
  exact native_isMonHom_of_comp f (nativeCyclicDualOverHom W n hu P Q hn hb)

def nativeCyclicDualGroupHom :
    Grp.mk (nativeCyclicQuotientCommGroup W n hu P Q hn hb).overObj ⟶
      Grp.mk (projectiveCommGroupScheme W).overObj :=
  Grp.homMk (nativeCyclicDualOverHom W n hu P Q hn hb)

@[simp] theorem nativeCyclicDualGroupHom_left :
    (nativeCyclicDualGroupHom W n hu P Q hn hb).hom.hom.left =
      nativeCyclicDual W n hu P Q hn hb := rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicDualOverHom_isMonHom
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicDualGroupHom_left
