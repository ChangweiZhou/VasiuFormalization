import RequestProject.Vasiu.ModularCurveConjugacyClass
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-!
# Complex uniformization of the modular Shimura datum

This file constructs the set underlying Deligne's complex uniformization

`GL₂(ℚ) \ (X × GL₂(𝔸_f)) / K`

for the represented modular datum.  The finite adeles are Mathlib's actual
restricted product, the rational and adelic groups are actual functor-of-points
groups of the represented `GL₂`, and `X` is the conjugacy class constructed in
`ModularCurveConjugacyClass`.
-/

namespace VasiuICM
namespace ModularCurveShimura

/-- The finite adele ring of `ℚ`. -/
abbrev FiniteAdeles := IsDedekindDomain.FiniteAdeleRing ℤ ℚ

/-- Rational points of the represented standard `GL₂`. -/
abbrev RationalGL2 := rationalGroup.Points ℚ

/-- Finite-adelic points of the represented standard `GL₂`. -/
abbrev FiniteAdelicGL2 := rationalGroup.Points FiniteAdeles

/-- The actual modular Hodge domain `X`. -/
abbrev HodgeDomain := {J : RealGL2 // J ∈ HodgeConjugacyClass}

/-- The diagonal map `GL₂(ℚ) → GL₂(𝔸_f)`. -/
noncomputable def rationalToFiniteAdeles : RationalGL2 →* FiniteAdelicGL2 :=
  AffineGroupHopf.Points.mapAlg rationalGroup
    (IsScalarTower.toAlgHom ℚ ℚ FiniteAdeles)

/-- The diagonal map `GL₂(ℚ) → GL₂(ℝ)`, written through the represented
base-change equivalences. -/
noncomputable def rationalToRealGL2 : RationalGL2 →* RealGL2 :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℝ).toMonoidHom.comp
    ((GeneralLinearCoordinate.affineGroupBaseChangePointsMulEquiv
      (Fin 2) ℚ ℝ ℝ).toMonoidHom.comp
      ((AffineGroupHopf.pointsBaseChangeEquiv rationalGroup ℝ ℝ).symm.toMonoidHom.comp
        (AffineGroupHopf.Points.mapAlg rationalGroup
          (IsScalarTower.toAlgHom ℚ ℚ ℝ))))

/-- Representatives before dividing by rational points on the left and a
finite-adelic level on the right. -/
abbrev ComplexUniformizationPairs := HodgeDomain × FiniteAdelicGL2

/-- The double-quotient relation
`(x,a) ~ (q x q⁻¹, q a k)` for `q ∈ GL₂(ℚ)` and `k ∈ K`. -/
def ComplexUniformizationRel (K : Subgroup FiniteAdelicGL2)
    (x y : ComplexUniformizationPairs) : Prop :=
  ∃ q : RationalGL2, ∃ k : K,
    y.1.1 = rationalToRealGL2 q * x.1.1 * (rationalToRealGL2 q)⁻¹ ∧
    y.2 = rationalToFiniteAdeles q * x.2 * (k : FiniteAdelicGL2)

theorem complexUniformizationRel_refl (K : Subgroup FiniteAdelicGL2)
    (x : ComplexUniformizationPairs) : ComplexUniformizationRel K x x := by
  refine ⟨1, ⟨1, K.one_mem⟩, ?_, ?_⟩
  · simp
  · simp

theorem complexUniformizationRel_symm (K : Subgroup FiniteAdelicGL2)
    {x y : ComplexUniformizationPairs}
    (hxy : ComplexUniformizationRel K x y) :
    ComplexUniformizationRel K y x := by
  obtain ⟨q, k, hX, hA⟩ := hxy
  refine ⟨q⁻¹, k⁻¹, ?_, ?_⟩
  · rw [map_inv, hX]
    group
  · rw [map_inv, hA]
    change x.2 = (rationalToFiniteAdeles q)⁻¹ *
      (rationalToFiniteAdeles q * x.2 * (k : FiniteAdelicGL2)) *
        ((k : FiniteAdelicGL2)⁻¹)
    group

theorem complexUniformizationRel_trans (K : Subgroup FiniteAdelicGL2)
    {x y z : ComplexUniformizationPairs}
    (hxy : ComplexUniformizationRel K x y)
    (hyz : ComplexUniformizationRel K y z) :
    ComplexUniformizationRel K x z := by
  obtain ⟨q₁, k₁, hX₁, hA₁⟩ := hxy
  obtain ⟨q₂, k₂, hX₂, hA₂⟩ := hyz
  refine ⟨q₂ * q₁, k₁ * k₂, ?_, ?_⟩
  · rw [map_mul, hX₂, hX₁]
    group
  · rw [map_mul, hA₂, hA₁]
    change _ = (rationalToFiniteAdeles q₂ * rationalToFiniteAdeles q₁) *
      x.2 * ((k₁ : FiniteAdelicGL2) * (k₂ : FiniteAdelicGL2))
    group

/-- The proved equivalence relation defining the modular double quotient. -/
def complexUniformizationSetoid (K : Subgroup FiniteAdelicGL2) :
    Setoid ComplexUniformizationPairs where
  r := ComplexUniformizationRel K
  iseqv := ⟨complexUniformizationRel_refl K,
    @complexUniformizationRel_symm K,
    @complexUniformizationRel_trans K⟩

/-- The actual complex-point double quotient of the modular Shimura datum at
finite-adelic level `K`. -/
def ComplexShimuraPoints (K : Subgroup FiniteAdelicGL2) : Type :=
  Quotient (complexUniformizationSetoid K)

/-- The class of the constructed Hodge point and the identity finite adele
shows that every level has a nonempty complex uniformization. -/
theorem complexShimuraPoints_nonempty (K : Subgroup FiniteAdelicGL2) :
    Nonempty (ComplexShimuraPoints K) := by
  exact ⟨Quotient.mk (complexUniformizationSetoid K)
    (⟨hImaginaryMatrix, hImaginaryMatrix_mem_hodgeConjugacyClass⟩, 1)⟩

/-! ## The full Shimura tower and its finite-adelic action -/

/-- The rational-left quotient before imposing a finite-adelic level.

This is the complex-point carrier of the full Shimura tower occurring in
Va3 §2.8.  Keeping the right level quotient out of this relation is essential:
the full tower, unlike an arbitrary fixed `K`-quotient, carries right
translation by every finite-adelic point. -/
def FullComplexUniformizationRel
    (x y : ComplexUniformizationPairs) : Prop :=
  ∃ q : RationalGL2,
    y.1.1 = rationalToRealGL2 q * x.1.1 * (rationalToRealGL2 q)⁻¹ ∧
    y.2 = rationalToFiniteAdeles q * x.2

theorem fullComplexUniformizationRel_refl
    (x : ComplexUniformizationPairs) : FullComplexUniformizationRel x x := by
  refine ⟨1, ?_, ?_⟩ <;> simp

theorem fullComplexUniformizationRel_symm
    {x y : ComplexUniformizationPairs}
    (hxy : FullComplexUniformizationRel x y) :
    FullComplexUniformizationRel y x := by
  obtain ⟨q, hX, hA⟩ := hxy
  refine ⟨q⁻¹, ?_, ?_⟩
  · rw [map_inv, hX]
    group
  · rw [map_inv, hA]
    group

theorem fullComplexUniformizationRel_trans
    {x y z : ComplexUniformizationPairs}
    (hxy : FullComplexUniformizationRel x y)
    (hyz : FullComplexUniformizationRel y z) :
    FullComplexUniformizationRel x z := by
  obtain ⟨q₁, hX₁, hA₁⟩ := hxy
  obtain ⟨q₂, hX₂, hA₂⟩ := hyz
  refine ⟨q₂ * q₁, ?_, ?_⟩
  · rw [map_mul, hX₂, hX₁]
    group
  · rw [map_mul, hA₂, hA₁]
    group

/-- The equivalence relation defining the full modular Shimura tower over
`Complex`. -/
def fullComplexUniformizationSetoid :
    Setoid ComplexUniformizationPairs where
  r := FullComplexUniformizationRel
  iseqv := ⟨fullComplexUniformizationRel_refl,
    @fullComplexUniformizationRel_symm,
    @fullComplexUniformizationRel_trans⟩

/-- Complex points of the full modular Shimura tower, before choosing a
finite-adelic level. -/
def ComplexShimuraTowerPoints : Type :=
  Quotient fullComplexUniformizationSetoid

/-- Right translation by a finite-adelic point on the full tower.  The
definition is independent of the rational representative. -/
noncomputable def towerRightTranslate
    (r : FiniteAdelicGL2) :
    ComplexShimuraTowerPoints → ComplexShimuraTowerPoints :=
  Quotient.map (fun x => (x.1, x.2 * r)) (by
    intro x y hxy
    obtain ⟨q, hX, hA⟩ := hxy
    refine ⟨q, hX, ?_⟩
    change y.2 * r = rationalToFiniteAdeles q * (x.2 * r)
    rw [hA]
    group)

theorem towerRightTranslate_one (x : ComplexShimuraTowerPoints) :
    towerRightTranslate 1 x = x := by
  induction x using Quotient.inductionOn with
  | _ x =>
      change Quotient.mk _ (x.1, x.2 * 1) = Quotient.mk _ x
      simp

theorem towerRightTranslate_mul (r s : FiniteAdelicGL2)
    (x : ComplexShimuraTowerPoints) :
    towerRightTranslate (r * s) x =
      towerRightTranslate s (towerRightTranslate r x) := by
  induction x using Quotient.inductionOn with
  | _ x =>
      apply Quotient.sound
      refine ⟨1, ?_, ?_⟩
      · simp
      · simp [mul_assoc]

/-- The canonical projection from the full tower to level `K`. -/
noncomputable def towerToLevel
    (K : Subgroup FiniteAdelicGL2) :
    ComplexShimuraTowerPoints → ComplexShimuraPoints K :=
  Quotient.map id (by
    intro x y hxy
    obtain ⟨q, hX, hA⟩ := hxy
    refine ⟨q, ⟨1, K.one_mem⟩, hX, ?_⟩
    simpa using! hA)

end ModularCurveShimura
end VasiuICM
