import RequestProject.Vasiu.NativeCubicCyclicQuotientCoefficientIso
import RequestProject.Vasiu.NativeCubicCyclicQuotientProjectionOverHom
import RequestProject.Vasiu.NativeCubicCoefficientGroupHom
import RequestProject.Vasiu.NativeBaseChangeGroupHom
import RequestProject.Vasiu.NativeGroupHomDescentFiniteEtale

/-! The SAME coefficient quotient comparison preserves the already descended
native group laws. The proof cancels the actual finite étale quotient cover;
no smoothness, rigidity, or newly transported group structure is used. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R S : Type} [CommRing R] [CommRing S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

local notation "Pₛ" => cyclicCoefficientSection W f P
local notation "Qₛ" => cyclicCoefficientSection W f Q
local notation "hbₛ" => cyclicCoefficientSection_basis W f P Q n hb
local notation "huₛ" => cyclicCoefficient_level_unit f n hu
local notation "q₀" => nativeCyclicGluedQuotientProjection W n hu P Q hn hb
local notation "r₀" => nativeCyclicGluedQuotientStructure W n hu P Q hn hb
local notation "qₛ" => nativeCyclicGluedQuotientProjection (W.map f) n huₛ Pₛ Qₛ hn hbₛ
local notation "rₛ" => nativeCyclicGluedQuotientStructure (W.map f) n huₛ Pₛ Qₛ hn hbₛ
local notation "b" => Spec.map (CommRingCat.ofHom f)



local notation "G₀" => projectiveCommGroupScheme W
local notation "Gₛ" => projectiveCommGroupScheme (W.map f)
local notation "H₀" => nativeCyclicQuotientCommGroup W n hu P Q hn hb
local notation "Hₛ" => nativeCyclicQuotientCommGroup (W.map f) n huₛ Pₛ Qₛ hn hbₛ
local notation "qOver₀" => nativeCyclicQuotientProjectionOverHom W n hu P Q hn hb
local notation "qOverₛ" => nativeCyclicQuotientProjectionOverHom (W.map f) n huₛ Pₛ Qₛ hn hbₛ

def nativeCyclicQuotientCoefficientOverHom : (Hₛ).overObj ⟶ ((H₀).baseChange b).overObj :=
  Over.homMk (nativeCyclicQuotientCoefficientIso W f n hu P Q hn hb).hom
    (nativeCyclicQuotientCoefficientIso_over W f n hu P Q hn hb)

theorem nativeCyclicQuotientCoefficientOverHom_comp :
    qOverₛ ≫ nativeCyclicQuotientCoefficientOverHom W f n hu P Q hn hb =
      nativeCubicCoefficientOverHom W f ≫ (G₀).nativeBaseChangeOverHom H₀ b qOver₀ := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change qₛ ≫ (nativeCyclicQuotientCoefficientIso W f n hu P Q hn hb).hom ≫
        pullback.fst r₀ b =
      (nativeCubicCoefficientOverHom W f ≫ (G₀).nativeBaseChangeOverHom H₀ b qOver₀).left ≫
        pullback.fst r₀ b
    have hbc : ((G₀).nativeBaseChangeOverHom H₀ b qOver₀).left ≫ pullback.fst r₀ b =
        pullback.fst (structureMorphism W) b ≫ q₀ :=
      (G₀).nativeBaseChangeOverHom_fst H₀ b qOver₀
    simp only [Over.comp_left,Category.assoc,nativeCyclicQuotientCoefficientIso_coefficient]
    rw [hbc,nativeCubicCoefficientOverHom_fst_assoc]

  · exact (Over.w (qOverₛ ≫ nativeCyclicQuotientCoefficientOverHom W f n hu P Q hn hb)).trans
      (Over.w (nativeCubicCoefficientOverHom W f ≫ (G₀).nativeBaseChangeOverHom H₀ b qOver₀)).symm

instance nativeCyclicQuotientCoefficientOverHom_isMonHom :
    IsMonHom (nativeCyclicQuotientCoefficientOverHom W f n hu P Q hn hb) := by
  letI : IsMonHom (qOverₛ ≫ nativeCyclicQuotientCoefficientOverHom W f n hu P Q hn hb) := by
    rw [nativeCyclicQuotientCoefficientOverHom_comp]
    infer_instance
  have hq := nativeCyclicGluedQuotientProjection_finiteEtale_surjective
    (W.map f) n huₛ Pₛ Qₛ hn hbₛ
  letI : Etale (qOverₛ).left := hq.2.1
  letI : Surjective (qOverₛ).left := hq.2.2
  exact (Gₛ).isMonHom_of_comp_etale_surjective Hₛ ((H₀).baseChange b)
    qOverₛ (nativeCyclicQuotientCoefficientOverHom W f n hu P Q hn hb)

def nativeCyclicQuotientCoefficientGroupIso :
    Grp.mk (Hₛ).overObj ≅ Grp.mk ((H₀).baseChange b).overObj := by
  let e : (Hₛ).overObj ≅ ((H₀).baseChange b).overObj := Over.isoMk (nativeCyclicQuotientCoefficientIso W f n hu P Q hn hb)
    (nativeCyclicQuotientCoefficientIso_over W f n hu P Q hn hb)
  letI : IsMonHom e.hom := nativeCyclicQuotientCoefficientOverHom_isMonHom W f n hu P Q hn hb
  exact Grp.mkIso' e

@[simp] theorem nativeCyclicQuotientCoefficientGroupIso_hom_left :
    (nativeCyclicQuotientCoefficientGroupIso W f n hu P Q hn hb).hom.hom.hom.left =
      (nativeCyclicQuotientCoefficientIso W f n hu P Q hn hb).hom := rfl

#print axioms nativeCyclicQuotientCoefficientOverHom_comp
#print axioms nativeCyclicQuotientCoefficientOverHom_isMonHom
#print axioms nativeCyclicQuotientCoefficientGroupIso
end VasiuICM.WeierstrassCubic
