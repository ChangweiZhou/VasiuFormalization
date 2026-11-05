import RequestProject.Crystalline.TorsionHom
import RequestProject.Crystalline.IntrinsicTorsionDivisibility

/-! Restriction of actual group morphisms to intrinsic torsion, with functorial readbacks. -/
noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{u}} (G H : CommGroupSchemeOver S)
variable (f : G.overObj ⟶ H.overObj) [IsMonHom f] (n : ℕ)

/-- Multiplication commutes with the given actual group morphism. -/
theorem mulByN_comp_groupHom : G.mulByN n ≫ f.left = f.left ≫ H.mulByN n := by
  have h : ((𝟙 G.overObj) ^ n) ≫ f = f ≫ ((𝟙 H.overObj) ^ n) := by
    rw [MonObj.pow_comp, MonObj.comp_pow, Category.id_comp, Category.comp_id]
  exact congrArg (fun q => q.left) h

/-- The induced map is the literal lift into the torsion pullback. -/
def intrinsicTorsionHom : (G.torsion n).carrier ⟶ (H.torsion n).carrier :=
  pullback.lift (G.torsionIncl n ≫ f.left) (G.torsionStruct n) (by
    have he : G.one ≫ f.left = H.one :=
      congrArg (fun q => q.left) (IsMonHom.one_hom f)
    rw [Category.assoc, ← mulByN_comp_groupHom G H f n, ← Category.assoc,
      G.torsionIncl_comp_mulByN, Category.assoc, he])

@[reassoc (attr := simp)] theorem intrinsicTorsionHom_incl :
    intrinsicTorsionHom G H f n ≫ H.torsionIncl n = G.torsionIncl n ≫ f.left :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem intrinsicTorsionHom_over :
    intrinsicTorsionHom G H f n ≫ (H.torsion n).hom = (G.torsion n).hom :=
  pullback.lift_snd _ _ _

/-- The restriction with its actual structural equation. -/
def intrinsicTorsionHomOver : (G.torsion n).overObj ⟶ (H.torsion n).overObj :=
  Over.homMk (intrinsicTorsionHom G H f n) (intrinsicTorsionHom_over G H f n)

@[simp] theorem intrinsicTorsionHomOver_left :
    (intrinsicTorsionHomOver G H f n).left = intrinsicTorsionHom G H f n := rfl

theorem intrinsicTorsionHomOver_comp_incl :
    intrinsicTorsionHomOver G H f n ≫ H.torsionInclOver n = G.torsionInclOver n ≫ f := by
  apply Over.OverMorphism.ext
  exact intrinsicTorsionHom_incl G H f n

/-- The constructed restriction preserves the group operations. -/
theorem intrinsicTorsionHomOver_isMonHom : IsMonHom (intrinsicTorsionHomOver G H f n) := by
  haveI : Mono (H.torsionInclOver n).left := by
    change Mono (H.torsionIncl n)
    infer_instance
  haveI : Mono (H.torsionInclOver n) := Over.mono_of_mono_left _
  apply isMonHom_of_pointwise
  · intro Y
    apply (cancel_mono (H.torsionInclOver n)).1
    simp only [Category.assoc, intrinsicTorsionHomOver_comp_incl, MonObj.one_comp]
  · intro Y a b
    apply (cancel_mono (H.torsionInclOver n)).1
    simp only [Category.assoc, intrinsicTorsionHomOver_comp_incl, MonObj.mul_comp]

/-- The inclusion readback uniquely determines the restriction. -/
theorem intrinsicTorsionHom_unique (a : (G.torsion n).carrier ⟶ (H.torsion n).carrier)
    (ha : a ≫ H.torsionIncl n = G.torsionIncl n ≫ f.left) :
    a = intrinsicTorsionHom G H f n := by
  apply (cancel_mono (H.torsionIncl n)).1
  exact ha.trans (intrinsicTorsionHom_incl G H f n).symm

/-- The restriction of identity is identity on the actual torsion scheme. -/
theorem intrinsicTorsionHom_id (G : CommGroupSchemeOver S) (n : ℕ) :
    intrinsicTorsionHom G G (𝟙 G.overObj) n = 𝟙 (G.torsion n).carrier := by
  apply (cancel_mono (G.torsionIncl n)).1
  rw [intrinsicTorsionHom_incl]
  change G.torsionIncl n ≫ 𝟙 G.carrier = 𝟙 (G.torsion n).carrier ≫ G.torsionIncl n
  simp only [Category.comp_id, Category.id_comp]

/-- Restrictions compose without any new choices of torsion carriers. -/
theorem intrinsicTorsionHom_comp (K : CommGroupSchemeOver S)
    (g : H.overObj ⟶ K.overObj) [IsMonHom g] :
    intrinsicTorsionHom G H f n ≫ intrinsicTorsionHom H K g n =
      intrinsicTorsionHom G K (f ≫ g) n := by
  apply (cancel_mono (K.torsionIncl n)).1
  simp only [Category.assoc, intrinsicTorsionHom_incl, intrinsicTorsionHom_incl_assoc, Over.comp_left]

/-- Restriction is compatible with the existing divisibility transitions. -/
theorem intrinsicTorsionHom_transition {m : ℕ} (hmn : m ∣ n) :
    G.torsionInclusionOfDvd hmn ≫ intrinsicTorsionHom G H f n =
      intrinsicTorsionHom G H f m ≫ H.torsionInclusionOfDvd hmn := by
  apply (cancel_mono (H.torsionIncl n)).1
  simp only [Category.assoc, intrinsicTorsionHom_incl,
    torsionInclusionOfDvd_incl_assoc, torsionInclusionOfDvd_incl]

end VasiuICM.CommGroupSchemeOver
