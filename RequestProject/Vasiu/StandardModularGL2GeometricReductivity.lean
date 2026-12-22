import RequestProject.Vasiu.StandardModularIntegralA1
import RequestProject.Concrete.AffineGroupMorphismProperties
import RequestProject.Concrete.AffineGroupProperties
import RequestProject.Verified.SmoothOverFieldReduced

/-!
# The smooth normal unipotent radical of represented `GL₂` is trivial

This file proves the missing geometric-fibre group theory for the modular
reductivity route.  Unipotence is the standard faithful-representation
condition specialized to a closed subgroup of `GL₂`: on every commutative
test algebra the square of `g - 1` is zero.  Normality is tested on the full
functor of points.

The proof is characteristic-free.  For a normal subgroup `S` of `GL₂(A)`,
conjugating an element `g` by the upper and lower elementary root matrices
shows that the trace defects of the two commutators are respectively
`g₁₀² / det(g)` and `g₀₁² / det(g)`.  If every element of `S` is unipotent,
both defects vanish.  Over a reduced ring all four entries of `g - 1` then
vanish.

For a smooth closed subgroup scheme `H`, its coordinate algebra is reduced.
Applying the point-level theorem to the universal point of `H` identifies its
defining Hopf ideal with the augmentation ideal, hence `H` is the actual
trivial closed subgroup scheme.  No reductivity predicate or desired
conclusion is carried as input data.
-/

namespace VasiuICM

open Matrix

namespace StandardModularGL2GeometricReductivity

abbrev GL2Point (A : Type) [CommRing A] :=
  Matrix.GeneralLinearGroup (Fin 2) A

/-- The faithful rank-two unipotence equation.  For a subgroup of `GL₂`, this
is the usual unipotent-matrix condition in the defining representation. -/
def MatrixIsUnipotent {A : Type} [CommRing A] (g : GL2Point A) : Prop :=
  (((g : Matrix (Fin 2) (Fin 2) A) - 1) ^ 2) = 0

/-- A unipotent invertible two-by-two matrix over a reduced ring has trace
two. -/
theorem trace_eq_two_of_matrixIsUnipotent
    {A : Type} [CommRing A] [IsReduced A] {g : GL2Point A}
    (hg : MatrixIsUnipotent g) :
    Matrix.trace (g : Matrix (Fin 2) (Fin 2) A) = 2 := by
  let N : Matrix (Fin 2) (Fin 2) A :=
    (g : Matrix (Fin 2) (Fin 2) A) - 1
  have hN : N ^ 2 = 0 := hg
  have hdetSq : Matrix.det N ^ 2 = 0 := by
    calc
      Matrix.det N ^ 2 = Matrix.det (N ^ 2) := by
        simpa only [pow_two] using! (Matrix.det_mul N N).symm
      _ = Matrix.det 0 := congrArg Matrix.det hN
      _ = 0 := by rw [Matrix.det_fin_two]; simp
  have hdet : Matrix.det N = 0 := eq_zero_of_pow_eq_zero hdetSq
  have htraceSq : Matrix.trace N ^ 2 = 0 := by
    calc
      Matrix.trace N ^ 2 = Matrix.trace (N ^ 2) + 2 * Matrix.det N := by
        simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two, pow_two]
        ring
      _ = 0 := by rw [hN, hdet]; simp
  have htrace : Matrix.trace N = 0 := eq_zero_of_pow_eq_zero htraceSq
  have htrace' :
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) A) - 2 = 0 := by
    simpa [N, Matrix.trace, Fin.sum_univ_two] using! htrace
  exact sub_eq_zero.mp htrace'

/-- The upper elementary root point with parameter one. -/
noncomputable def upperOne (A : Type) [CommRing A] : GL2Point A :=
  StandardModularIntegralA1.upperPointMatrix (1 : A)

/-- The lower elementary root point with parameter one. -/
noncomputable def lowerOne (A : Type) [CommRing A] : GL2Point A :=
  StandardModularIntegralA1.lowerPointMatrix (1 : A)

/-- The upper-root commutator detects the square of the lower-left entry. -/
theorem upper_commutator_trace_sub_two_mul_det
    {A : Type} [CommRing A] (g : GL2Point A) :
    (Matrix.trace
        (((upperOne A * g * (upperOne A)⁻¹ * g⁻¹ : GL2Point A) :
          Matrix (Fin 2) (Fin 2) A)) - 2) *
        Matrix.det (g : Matrix (Fin 2) (Fin 2) A) =
      (g 1 0) ^ 2 := by
  have hginv : ((g⁻¹ : GL2Point A) : Matrix (Fin 2) (Fin 2) A) =
      Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) •
        !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def,
      Matrix.adjugate_fin_two]
  have hdetInv :
      Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          Matrix.det (g : Matrix (Fin 2) (Fin 2) A) = 1 := by
    change Ring.inverse (Matrix.GeneralLinearGroup.det g : A) *
        (Matrix.GeneralLinearGroup.det g : A) = 1
    rw [Ring.inverse_unit]
    exact Units.inv_mul (Matrix.GeneralLinearGroup.det g)
  have hdetInvEntries :
      Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 1 := by
    simpa [Matrix.det_fin_two] using! hdetInv
  have huinv :
      (((upperOne A)⁻¹ : GL2Point A) : Matrix (Fin 2) (Fin 2) A) =
        !![1, -1; 0, 1] := by
    rw [Matrix.GeneralLinearGroup.coe_inv]
    simp [upperOne, StandardModularIntegralA1.upperPointMatrix,
      Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two]
  have htrace :
      Matrix.trace
          (((upperOne A * g * (upperOne A)⁻¹ * g⁻¹ : GL2Point A) :
            Matrix (Fin 2) (Fin 2) A)) - 2 =
        Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          (g 1 0) ^ 2 := by
    simp only [Matrix.GeneralLinearGroup.coe_mul]
    rw [hginv, huinv]
    simp [upperOne, StandardModularIntegralA1.upperPointMatrix,
      Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]
    linear_combination 2 * hdetInvEntries
  rw [htrace]
  calc
    (Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
        (g 1 0) ^ 2) * Matrix.det (g : Matrix (Fin 2) (Fin 2) A) =
      (g 1 0) ^ 2 *
        (Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) := by ring
    _ = (g 1 0) ^ 2 := by rw [hdetInv, mul_one]

/-- The lower-root commutator detects the square of the upper-right entry. -/
theorem lower_commutator_trace_sub_two_mul_det
    {A : Type} [CommRing A] (g : GL2Point A) :
    (Matrix.trace
        (((lowerOne A * g * (lowerOne A)⁻¹ * g⁻¹ : GL2Point A) :
          Matrix (Fin 2) (Fin 2) A)) - 2) *
        Matrix.det (g : Matrix (Fin 2) (Fin 2) A) =
      (g 0 1) ^ 2 := by
  have hginv : ((g⁻¹ : GL2Point A) : Matrix (Fin 2) (Fin 2) A) =
      Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) •
        !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def,
      Matrix.adjugate_fin_two]
  have hdetInv :
      Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          Matrix.det (g : Matrix (Fin 2) (Fin 2) A) = 1 := by
    change Ring.inverse (Matrix.GeneralLinearGroup.det g : A) *
        (Matrix.GeneralLinearGroup.det g : A) = 1
    rw [Ring.inverse_unit]
    exact Units.inv_mul (Matrix.GeneralLinearGroup.det g)
  have hdetInvEntries :
      Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          (g 0 0 * g 1 1 - g 0 1 * g 1 0) = 1 := by
    simpa [Matrix.det_fin_two] using! hdetInv
  have hlinv :
      (((lowerOne A)⁻¹ : GL2Point A) : Matrix (Fin 2) (Fin 2) A) =
        !![1, 0; -1, 1] := by
    rw [Matrix.GeneralLinearGroup.coe_inv]
    simp [lowerOne, StandardModularIntegralA1.lowerPointMatrix,
      Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two]
  have htrace :
      Matrix.trace
          (((lowerOne A * g * (lowerOne A)⁻¹ * g⁻¹ : GL2Point A) :
            Matrix (Fin 2) (Fin 2) A)) - 2 =
        Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          (g 0 1) ^ 2 := by
    simp only [Matrix.GeneralLinearGroup.coe_mul]
    rw [hginv, hlinv]
    simp [lowerOne, StandardModularIntegralA1.lowerPointMatrix,
      Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]
    linear_combination 2 * hdetInvEntries
  rw [htrace]
  calc
    (Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
        (g 0 1) ^ 2) * Matrix.det (g : Matrix (Fin 2) (Fin 2) A) =
      (g 0 1) ^ 2 *
        (Ring.inverse (Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) *
          Matrix.det (g : Matrix (Fin 2) (Fin 2) A)) := by ring
    _ = (g 0 1) ^ 2 := by rw [hdetInv, mul_one]

/-- Over a reduced ring, a normal subgroup of `GL₂` consisting of unipotent
matrices is trivial. -/
theorem subgroup_eq_bot_of_normal_matrixIsUnipotent
    {A : Type} [CommRing A] [IsReduced A]
    (S : Subgroup (GL2Point A)) (hnormal : S.Normal)
    (hunipotent : ∀ g : GL2Point A, g ∈ S → MatrixIsUnipotent g) :
    S = ⊥ := by
  apply le_antisymm
  · intro g hg
    let cu : GL2Point A := upperOne A * g * (upperOne A)⁻¹ * g⁻¹
    have hcu : cu ∈ S :=
      S.mul_mem (hnormal.conj_mem g hg (upperOne A)) (S.inv_mem hg)
    have hcuTrace :
        Matrix.trace (cu : Matrix (Fin 2) (Fin 2) A) = 2 :=
      trace_eq_two_of_matrixIsUnipotent (hunipotent cu hcu)
    have hcSq : (g 1 0) ^ 2 = 0 := by
      rw [← upper_commutator_trace_sub_two_mul_det g]
      change (Matrix.trace (cu : Matrix (Fin 2) (Fin 2) A) - 2) * _ = 0
      rw [hcuTrace, sub_self, zero_mul]
    have hc : g 1 0 = 0 := eq_zero_of_pow_eq_zero hcSq

    let cl : GL2Point A := lowerOne A * g * (lowerOne A)⁻¹ * g⁻¹
    have hcl : cl ∈ S :=
      S.mul_mem (hnormal.conj_mem g hg (lowerOne A)) (S.inv_mem hg)
    have hclTrace :
        Matrix.trace (cl : Matrix (Fin 2) (Fin 2) A) = 2 :=
      trace_eq_two_of_matrixIsUnipotent (hunipotent cl hcl)
    have hbSq : (g 0 1) ^ 2 = 0 := by
      rw [← lower_commutator_trace_sub_two_mul_det g]
      change (Matrix.trace (cl : Matrix (Fin 2) (Fin 2) A) - 2) * _ = 0
      rw [hclTrace, sub_self, zero_mul]
    have hb : g 0 1 = 0 := eq_zero_of_pow_eq_zero hbSq

    have hgUni := hunipotent g hg
    have h00 := congrFun (congrFun hgUni 0) 0
    have h11 := congrFun (congrFun hgUni 1) 1
    have haSq : (g 0 0 - 1) ^ 2 = 0 := by
      simpa [MatrixIsUnipotent, Matrix.mul_apply, Fin.sum_univ_two,
        hb, hc, pow_two] using h00
    have hdSq : (g 1 1 - 1) ^ 2 = 0 := by
      simpa [MatrixIsUnipotent, Matrix.mul_apply, Fin.sum_univ_two,
        hb, hc, pow_two] using h11
    have ha : g 0 0 = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero haSq)
    have hd : g 1 1 = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdSq)
    rw [Subgroup.mem_bot]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ha, hb, hc, hd]
  · exact bot_le

noncomputable abbrev StandardGL2 (K : Type) [CommRing K] :
    AffineGroupHopf K :=
  GeneralLinearCoordinate.affineGroup (Fin 2) K

/-- Scheme-theoretic normality, tested on the complete functor of points. -/
def IsFunctoriallyNormal
    {K : Type} [CommRing K] {G : AffineGroupHopf K}
    (H : G.ClosedSubgroup) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra K A], (H.points A).Normal

/-- Scheme-theoretic unipotence in the faithful defining representation of
`GL₂`, tested on every commutative algebra. -/
def IsNaturallyUnipotent
    {K : Type} [CommRing K] (H : (StandardGL2 K).ClosedSubgroup) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra K A],
    ∀ g ∈ H.points A,
      MatrixIsUnipotent
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) K g)

/-- A smooth normal unipotent closed subgroup scheme of represented `GL₂/K`
is the actual trivial subgroup scheme.  Smoothness is used to make the
coordinate algebra reduced; the universal point then identifies the defining
Hopf ideal with the augmentation ideal. -/
theorem smooth_normal_unipotent_closedSubgroup_eq_trivial
    {K : Type} [Field K] (H : (StandardGL2 K).ClosedSubgroup)
    (hsmooth : H.toAffineGroup.IsSmooth)
    (hnormal : IsFunctoriallyNormal H)
    (hunipotent : IsNaturallyUnipotent H) :
    H = AffineGroupHopf.ClosedSubgroup.trivialSubgroup (StandardGL2 K) := by
  let B := H.toAffineGroup.Coord
  letI : Algebra.Smooth K B := hsmooth
  letI : IsReduced B := SmoothReduced.isReduced_of_smooth K B
  let e : (StandardGL2 K).Points B ≃* GL2Point B :=
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) K
  let S : Subgroup (GL2Point B) := (H.points B).map e.toMonoidHom
  have hSNormal : S.Normal :=
    Subgroup.Normal.map (hnormal B) e.toMonoidHom e.surjective
  have hSUnipotent :
      ∀ g : GL2Point B, g ∈ S → MatrixIsUnipotent g := by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := hg
    exact hunipotent B q hq
  have hS : S = ⊥ :=
    subgroup_eq_bot_of_normal_matrixIsUnipotent S hSNormal hSUnipotent

  let u : H.toAffineGroup.Points B :=
    AffineGroupHopf.Points.ofAlgHom (AlgHom.id K B)
  let q : (StandardGL2 K).Points B :=
    AffineGroupHopf.Hom.pointsMap (A := B) H.inclusion u
  have hqMem : q ∈ H.points B := ⟨u, rfl⟩
  have heqMem : e q ∈ S := ⟨q, hqMem, rfl⟩
  have heqOne : e q = 1 := by
    have : e q ∈ (⊥ : Subgroup (GL2Point B)) := hS ▸ heqMem
    simpa using! this
  have hqOne : q = 1 := by
    apply e.injective
    simpa using! heqOne
  have hqApply (a : (StandardGL2 K).Coord) :
      H.ideal.mkAlgHom a =
        algebraMap K B (Coalgebra.counit (R := K) a) := by
    have h := congrArg (fun z : (StandardGL2 K).Points B => z a) hqOne
    have hSimpa := h
    simp [q, u, AffineGroupHopf.Hom.pointsMap_apply,
      AffineGroupHopf.Points.one_apply] at hSimpa ⊢
    exact hSimpa
  have hIdeal : H.ideal.toIdeal =
      HopfIdeal.augmentationIdeal K (StandardGL2 K).Coord := by
    apply le_antisymm
    · intro a ha
      exact HopfIdeal.mem_augmentationIdeal.mpr
        (H.ideal.counit_zero a ha)
    · intro a ha
      have hzero : H.ideal.mkAlgHom a = 0 := by
        rw [hqApply a, HopfIdeal.mem_augmentationIdeal.mp ha, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hzero
  apply AffineGroupHopf.ClosedSubgroup.ext
  apply HopfIdeal.ext
  change H.ideal.toIdeal =
    Ideal.map (AffineGroupHopf.Hom.id (StandardGL2 K))
      (HopfIdeal.augmentationIdeal K (StandardGL2 K).Coord)
  rw [hIdeal]
  change HopfIdeal.augmentationIdeal K (StandardGL2 K).Coord =
    Ideal.map (RingHom.id (StandardGL2 K).Coord)
      (HopfIdeal.augmentationIdeal K (StandardGL2 K).Coord)
  rw [Ideal.map_id]

/-- Represented `GL₂` is smooth over every field. -/
theorem standardGL2_isSmooth (K : Type) [Field K] :
    (StandardGL2 K).IsSmooth := by
  letI : Algebra.Smooth K (MvPolynomial (Fin 2 × Fin 2) K) :=
    ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth (MvPolynomial (Fin 2 × Fin 2) K)
      (GeneralLinearCoordinate.Coordinate (Fin 2) K) :=
    Algebra.Smooth.of_isLocalization_Away
      (GeneralLinearCoordinate.universalDeterminant (Fin 2) K)
  exact Algebra.Smooth.comp K (MvPolynomial (Fin 2 × Fin 2) K)
    (GeneralLinearCoordinate.Coordinate (Fin 2) K)

/-- Represented `GL₂` is connected over every field.  Its coordinate ring is
the localization of a polynomial domain at the nonzero determinant. -/
theorem standardGL2_isConnected (K : Type) [Field K] :
    (StandardGL2 K).IsConnected := by
  letI : IsDomain (GeneralLinearCoordinate.Coordinate (Fin 2) K) := by
    change IsDomain (Localization.Away
      (GeneralLinearCoordinate.universalDeterminant (Fin 2) K))
    exact IsLocalization.isDomain_of_le_nonZeroDivisors
      (M := Submonoid.powers
        (GeneralLinearCoordinate.universalDeterminant (Fin 2) K))
      (S := Localization.Away
        (GeneralLinearCoordinate.universalDeterminant (Fin 2) K))
      (powers_le_nonZeroDivisors_of_noZeroDivisors
        GL2SplitReductive.universalDeterminant_ne_zero)
  letI : IrreducibleSpace
      (PrimeSpectrum (GeneralLinearCoordinate.Coordinate (Fin 2) K)) :=
    PrimeSpectrum.irreducibleSpace
  change ConnectedSpace
    (PrimeSpectrum (GeneralLinearCoordinate.Coordinate (Fin 2) K))
  exact IrreducibleSpace.connectedSpace _

/-- Genuine geometric reductivity for represented `GL₂/K`: smoothness,
geometric connectedness, and triviality of every smooth connected normal
unipotent closed subgroup after algebraically closed field extension.

The unipotence clause is the standard faithful defining-representation
criterion above, not the legacy weighted-root-generation predicate. -/
def IsGeometricallyReductive (K : Type) [Field K] : Prop :=
  (StandardGL2 K).IsSmooth ∧
    (∀ (L : Type) [Field L] [Algebra K L],
      (StandardGL2 L).IsConnected) ∧
    ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L],
      ∀ H : (StandardGL2 L).ClosedSubgroup,
        H.toAffineGroup.IsSmooth →
        H.toAffineGroup.IsConnected →
        IsFunctoriallyNormal H →
        IsNaturallyUnipotent H →
        H = AffineGroupHopf.ClosedSubgroup.trivialSubgroup (StandardGL2 L)

/-- Represented `GL₂` is geometrically reductive in the intrinsic
smooth/connected/trivial-unipotent-radical sense specialized above. -/
theorem standardGL2_isGeometricallyReductive (K : Type) [Field K] :
    IsGeometricallyReductive K := by
  refine ⟨standardGL2_isSmooth K, ?_, ?_⟩
  · intro L _ _
    exact standardGL2_isConnected L
  · intro L _ _ _ H hsmooth _ hnormal hunipotent
    exact smooth_normal_unipotent_closedSubgroup_eq_trivial
      H hsmooth hnormal hunipotent

end StandardModularGL2GeometricReductivity
end VasiuICM
