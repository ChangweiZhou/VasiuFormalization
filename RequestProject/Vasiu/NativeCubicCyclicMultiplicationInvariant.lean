import RequestProject.Vasiu.NativeCubicCyclicInverseSectionHom
import RequestProject.Vasiu.NativeTorsionTranslationMultiplication

/-! The actual inverse-labelled cyclic sections are killed by n, and the
original multiplication morphism is invariant under their native translations.
No factorization or dual map is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n]
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicInverseSectionHom_pow (c : Multiplicative (ZMod n)) :
    (nativeCyclicInverseSectionHom W n P Q hn hb c)^n = 1 := by
  have hc : c^n=1 := by
    apply Multiplicative.toAdd.injective
    change n • c.toAdd = 0
    simp only [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  calc
    _ = nativeCyclicInverseSectionHom W n P Q hn hb (c^n) :=
      ((nativeCyclicInverseSectionHom W n P Q hn hb).map_pow c n).symm
    _ = 1 := by rw [hc,map_one]

@[reassoc] theorem nativeCyclicTranslation_mulByN (c : Multiplicative (ZMod n)) :
    nativeCyclicAmbientTranslation W n P Q hn hb c⁻¹ ≫
      (projectiveCommGroupScheme W).mulByN n = (projectiveCommGroupScheme W).mulByN n := by
  rw [← nativeCyclicInverseSectionHom_translation]
  exact (projectiveCommGroupScheme W).torsionTranslation_mulByN n
    (nativeCyclicInverseSectionHom W n P Q hn hb c)
    (nativeCyclicInverseSectionHom_pow W n P Q hn hb c)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicInverseSectionHom_pow
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicTranslation_mulByN
