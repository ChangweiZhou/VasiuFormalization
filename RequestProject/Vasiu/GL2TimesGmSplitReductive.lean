import RequestProject.Vasiu.GL2SplitReductive
import RequestProject.Concrete.AffineGroupDirectProduct

namespace VasiuICM
namespace GL2TimesGmSplitReductive

open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R] [IsDomain R]

-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
local notation "GL2" => GeneralLinearCoordinate.affineGroup (Fin 2) R
local notation "GM" => AffineGroupHopf.multiplicativeGroup R
local notation "T2" => splitTorus R 2
local notation "T3" => splitTorus R 3
local notation "P" => AffineGroupHopf.prod GL2 GM

noncomputable local instance : HopfAlgebra R
    (GeneralLinearCoordinate.Coordinate (Fin 2) R) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) R

/-- The constant identity homomorphism from `X` to `H`. -/
noncomputable def identitySection
    (X H : AffineGroupHopf.{u, u} R) : AffineGroupHopf.Hom X H :=
  (Bialgebra.unitBialgHom R X.Coord).comp
    (Bialgebra.counitBialgHom R H.Coord)

@[simp]
theorem identitySection_apply
    (X H : AffineGroupHopf.{u, u} R) (a : H.Coord) :
    identitySection X H a = algebraMap R X.Coord
      (Coalgebra.counit (R := R) a) := by
  rfl

@[simp]
theorem identitySection_comp
    {X Y : AffineGroupHopf.{u, u} R} (H : AffineGroupHopf.{u, u} R)
    (f : AffineGroupHopf.Hom X Y) :
    AffineGroupHopf.Hom.comp (identitySection Y H) f =
      identitySection X H := by
  apply AffineGroupHopf.Hom.ext
  intro a
  change f (algebraMap R Y.Coord (Coalgebra.counit (R := R) a)) =
    algebraMap R X.Coord (Coalgebra.counit (R := R) a)
  exact (f : Y.Coord →ₐ[R] X.Coord).commutes
    (Coalgebra.counit (R := R) a)

@[simp]
theorem comp_identitySection
    (X : AffineGroupHopf.{u, u} R) {Y H : AffineGroupHopf.{u, u} R}
    (f : AffineGroupHopf.Hom Y H) :
    AffineGroupHopf.Hom.comp f (identitySection X Y) =
      identitySection X H := by
  apply AffineGroupHopf.Hom.ext
  intro a
  change algebraMap R X.Coord (Coalgebra.counit (R := R) (f a)) =
    algebraMap R X.Coord (Coalgebra.counit (R := R) a)
  have hc : Coalgebra.counit (R := R) (f a) =
      Coalgebra.counit (R := R) a :=
    LinearMap.congr_fun (CoalgHomClass.counit_comp (R := R) f) a
  rw [hc]

/-- The rank-three torus acts through the last two coordinates on `GL₂`. -/
noncomputable def torusToGL2 : AffineGroupHopf.Hom T3 GL2 :=
  AffineGroupHopf.Hom.comp (GL2SplitReductive.diagonalTorus (R := R))
    (AffineGroupHopf.snd GM T2)

noncomputable def torusToGM : AffineGroupHopf.Hom T3 GM :=
  AffineGroupHopf.fst GM T2

/-- The full rank-three torus in `GL₂ × Gₘ`: the first coordinate is the
external `Gₘ`, and the last two coordinates form the diagonal torus of `GL₂`. -/
noncomputable def torusEmb : AffineGroupHopf.Hom T3 P :=
  AffineGroupHopf.pair GL2 GM torusToGL2 torusToGM

theorem torusEmb_surjective : Function.Surjective (torusEmb (R := R)) := by
  intro z
  change LaurentPolynomial R ⊗[R] (T2).Coord at z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x' + y', by rw [map_add, hx', hy']⟩
  | tmul b t =>
      obtain ⟨a, ha⟩ :=
        GL2SplitReductive.diagonalTorus_surjective (R := R) t
      refine ⟨a ⊗ₜ[R] b, ?_⟩
      rw [torusEmb, AffineGroupHopf.pair_tmul]
      change torusToGL2 a * torusToGM b = b ⊗ₜ[R] t
      have hgl : torusToGL2 a =
          (AffineGroupHopf.snd GM T2)
            (GL2SplitReductive.diagonalTorus a) := rfl
      have hsnd : (AffineGroupHopf.snd GM T2) t =
          (1 : LaurentPolynomial R) ⊗ₜ[R] t :=
        AffineGroupHopf.snd_apply GM T2 t
      have hgm : torusToGM b =
          b ⊗ₜ[R] (1 : (T2).Coord) :=
        AffineGroupHopf.fst_apply GM T2 b
      rw [hgl, ha, hsnd, hgm]
      simp [Algebra.TensorProduct.tmul_mul_tmul]
      erw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

def liftWeight (alpha : Fin 2 → ℤ) : Fin 3 → ℤ :=
  Fin.cases 0 alpha

def firstWeight : Fin 3 → ℤ :=
  liftWeight GL2SplitReductive.firstWeight

def secondWeight : Fin 3 → ℤ :=
  liftWeight GL2SplitReductive.secondWeight

def upperWeight : Fin 3 → ℤ :=
  liftWeight GL2SplitReductive.upperWeight

def lowerWeight : Fin 3 → ℤ :=
  liftWeight GL2SplitReductive.lowerWeight

theorem upperWeight_ne_zero : upperWeight ≠ 0 := by
  intro h
  have htail : GL2SplitReductive.upperWeight = 0 := by
    funext i
    have hi := congrFun h i.succ
    simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, upperWeight, liftWeight] using! hi
  exact GL2SplitReductive.upperWeight_ne_zero htail

theorem lowerWeight_ne_zero : lowerWeight ≠ 0 := by
  intro h
  have htail : GL2SplitReductive.lowerWeight = 0 := by
    funext i
    have hi := congrFun h i.succ
    simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, lowerWeight, liftWeight] using! hi
  exact GL2SplitReductive.lowerWeight_ne_zero htail

theorem lowerWeight_eq_neg_upperWeight : lowerWeight = -upperWeight := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, upperWeight, lowerWeight, liftWeight]
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, upperWeight, lowerWeight, liftWeight,
      GL2SplitReductive.lowerWeight]

theorem lowerWeight_ne_upperWeight : lowerWeight ≠ upperWeight := by
  intro h
  have htail : GL2SplitReductive.lowerWeight =
      GL2SplitReductive.upperWeight := by
    funext i
    have hi := congrFun h i.succ
    simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, upperWeight, lowerWeight, liftWeight] using! hi
  exact GL2SplitReductive.lowerWeight_ne_upperWeight htail

@[simp]
theorem torusCharacter_liftWeight (alpha : Fin 2 → ℤ) :
    torusCharacter R 3 (liftWeight alpha) =
      (1 : LaurentPolynomial R) ⊗ₜ[R] torusCharacter R 2 alpha := by
  rfl

@[simp]
theorem liftWeight_neg (alpha : Fin 2 → ℤ) :
    liftWeight (-alpha) = -liftWeight alpha := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

theorem torusCharacter_neg_liftWeight (alpha : Fin 2 → ℤ) :
    torusCharacter R 3 (-liftWeight alpha) =
      (1 : LaurentPolynomial R) ⊗ₜ[R]
        torusCharacter R 2 (-alpha) := by
  rw [← liftWeight_neg]
  exact torusCharacter_liftWeight (-alpha)

@[simp]
theorem snd_torus_apply (t : (T2).Coord) :
    (AffineGroupHopf.snd GM T2) t =
      (1 : LaurentPolynomial R) ⊗ₜ[R] t :=
  AffineGroupHopf.snd_apply GM T2 t

@[simp]
theorem torusToGM_apply (t : LaurentPolynomial R) :
    torusToGM (R := R) t =
      t ⊗ₜ[R] (1 : (T2).Coord) := by
  exact AffineGroupHopf.fst_apply GM T2 t

@[simp]
theorem identitySection_T (n : ℤ) :
    identitySection (AdditiveGroupCoordinate.affineGroup R) GM
        (LaurentPolynomial.T n) = 1 := by
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, identitySection, LaurentPolynomial.counit_T]

@[simp]
theorem inverseTorusToGM_T (n : ℤ) :
    AffineGroupHopf.inverseSchemeHom (torusToGM (R := R))
        (LaurentPolynomial.T n) =
      (LaurentPolynomial.T (-n) : LaurentPolynomial R) ⊗ₜ[R]
        (1 : (T2).Coord) := by
  change torusToGM (R := R)
    (HopfAlgebra.antipode R (LaurentPolynomial.T n)) = _
  have hS : HopfAlgebra.antipode R
      (LaurentPolynomial.T n : LaurentPolynomial R) =
      LaurentPolynomial.T (-n) := LaurentPolynomial.antipode_T n
  calc
    torusToGM (R := R)
        (HopfAlgebra.antipode R (LaurentPolynomial.T n)) =
      torusToGM (R := R) (LaurentPolynomial.T (-n)) :=
        congrArg (torusToGM (R := R)) hS
    _ = _ := torusToGM_apply (R := R) (LaurentPolynomial.T (-n))

theorem gm_comul_T (n : ℤ) :
    (GM).comulAlgHom (LaurentPolynomial.T n) =
      (LaurentPolynomial.T n : LaurentPolynomial R) ⊗ₜ[R]
        LaurentPolynomial.T n := by
  exact LaurentPolynomial.comul_T n

@[simp]
theorem torusToGL2_entry (i j : Fin 2) :
    torusToGL2 (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then
        if i = 0 then torusCharacter R 3 firstWeight
        else torusCharacter R 3 secondWeight
      else 0 := by
  change (AffineGroupHopf.snd GM T2)
    (GL2SplitReductive.diagonalTorus
      (GeneralLinearCoordinate.entry (Fin 2) R i j)) = _
  rw [GL2SplitReductive.diagonalTorus_entry]
  split_ifs
  · rw [snd_torus_apply]
    rfl
  · rw [snd_torus_apply]
    rfl
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord] <;> first | exact map_zero _ | exact map_one _ | (erw [map_zero]; done) | (erw [map_one]; done) | skip

@[simp]
theorem inverseTorusToGL2_entry (i j : Fin 2) :
    AffineGroupHopf.inverseSchemeHom torusToGL2
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then
        if i = 0 then torusCharacter R 3 (-firstWeight)
        else torusCharacter R 3 (-secondWeight)
      else 0 := by
  change (AffineGroupHopf.snd GM T2)
    (GL2SplitReductive.diagonalTorus
      (HopfAlgebra.antipode R
        (GeneralLinearCoordinate.entry (Fin 2) R i j))) = _
  rw [GL2SplitReductive.diagonalTorus_antipode_apply,
    GL2SplitReductive.diagonalTorus_entry]
  split_ifs with hij hi
  · rw [GL2SplitReductive.torusCharacter_antipode]
    rw [AffineGroupHopf.snd_apply]
    exact torusCharacter_neg_liftWeight GL2SplitReductive.firstWeight |>.symm
  · rw [GL2SplitReductive.torusCharacter_antipode]
    rw [AffineGroupHopf.snd_apply]
    exact torusCharacter_neg_liftWeight GL2SplitReductive.secondWeight |>.symm
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord] <;> first | exact map_zero _ | exact map_one _ | (erw [map_zero]; done) | (erw [map_one]; done) | skip

theorem gl2_comul_entry (i j : Fin 2) :
    (GL2).comulAlgHom (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      ∑ r, GeneralLinearCoordinate.entry (Fin 2) R i r ⊗ₜ[R]
        GeneralLinearCoordinate.entry (Fin 2) R r j :=
  GeneralLinearCoordinate.comulAlgHom_entry (Fin 2) R i j

theorem multiplyThreeMaps_entry
    (f : GeneralLinearCoordinate.Coordinate (Fin 2) R →ₐ[R] (T3).Coord)
    (g : GeneralLinearCoordinate.Coordinate (Fin 2) R →ₐ[R] Polynomial R)
    (h : GeneralLinearCoordinate.Coordinate (Fin 2) R →ₐ[R] (T3).Coord)
    (i j : Fin 2) :
    AffineGroupHopf.multiplyThreeMaps
        (G := GL2) (X := T3)
        (Y := AdditiveGroupCoordinate.affineGroup R) (Z := T3) f g h
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      ∑ a, f (GeneralLinearCoordinate.entry (Fin 2) R i a) ⊗ₜ[R]
        (∑ b, g (GeneralLinearCoordinate.entry (Fin 2) R a b) ⊗ₜ[R]
          h (GeneralLinearCoordinate.entry (Fin 2) R b j)) := by
  rw [AffineGroupHopf.multiplyThreeMaps,
    AffineGroupHopf.multiplyMaps_apply, gl2_comul_entry]
  simp only [map_sum, Algebra.TensorProduct.map_tmul]
  apply Finset.sum_congr rfl
  intro a _
  rw [AffineGroupHopf.multiplyMaps_apply, gl2_comul_entry]
  simp only [map_sum, Algebra.TensorProduct.map_tmul]
  rfl

theorem duplicateTorusFactor_tmul
    (s t : (T3).Coord) (q : Polynomial R) :
    duplicateTorusFactor R 3 (s ⊗ₜ[R] (q ⊗ₜ[R] t)) =
      (s * t) ⊗ₜ[R] q := by
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, duplicateTorusFactor, Algebra.TensorProduct.tmul_mul_tmul]

@[simp]
theorem torusCharacter_mul_neg (alpha : Fin 3 → ℤ) :
    torusCharacter R 3 alpha * torusCharacter R 3 (-alpha) = 1 := by
  rw [mul_comm]
  exact GL2SplitReductive.torusCharacter_neg_mul 3 alpha

theorem torusConjugationMap_entry
    (u : AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup R) GL2)
    (i j : Fin 2) :
    AffineGroupHopf.torusConjugationMap torusToGL2 u
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      ∑ a, ∑ b,
        (torusToGL2 (GeneralLinearCoordinate.entry (Fin 2) R i a) *
          AffineGroupHopf.inverseSchemeHom torusToGL2
            (GeneralLinearCoordinate.entry (Fin 2) R b j)) ⊗ₜ[R]
          u (GeneralLinearCoordinate.entry (Fin 2) R a b) := by
  let E := GeneralLinearCoordinate.entry (Fin 2) R
  calc
    AffineGroupHopf.torusConjugationMap torusToGL2 u (E i j) =
        duplicateTorusFactor R 3
          (AffineGroupHopf.multiplyThreeMaps torusToGL2.toSchemeHom
            u.toSchemeHom (AffineGroupHopf.inverseSchemeHom torusToGL2)
              (E i j)) := rfl
    _ = duplicateTorusFactor R 3
        (∑ a, torusToGL2 (E i a) ⊗ₜ[R]
          (∑ b, u (E a b) ⊗ₜ[R]
            AffineGroupHopf.inverseSchemeHom torusToGL2 (E b j))) :=
      congrArg (duplicateTorusFactor R 3)
        (multiplyThreeMaps_entry torusToGL2.toSchemeHom u.toSchemeHom
          (AffineGroupHopf.inverseSchemeHom torusToGL2) i j)
    _ = ∑ a, ∑ b,
        (torusToGL2 (E i a) *
          AffineGroupHopf.inverseSchemeHom torusToGL2 (E b j)) ⊗ₜ[R]
          u (E a b) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [TensorProduct.tmul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro b _
      exact duplicateTorusFactor_tmul _ _ _

@[simp]
theorem firstWeight_mul_neg_secondWeight :
    torusCharacter R 3 firstWeight * torusCharacter R 3 (-secondWeight) =
      torusCharacter R 3 upperWeight := by
  rw [GL2SplitReductive.torusCharacter_mul]
  congr
  funext i
  fin_cases i <;> rfl

@[simp]
theorem secondWeight_mul_neg_firstWeight :
    torusCharacter R 3 secondWeight * torusCharacter R 3 (-firstWeight) =
      torusCharacter R 3 lowerWeight := by
  rw [GL2SplitReductive.torusCharacter_mul]
  congr
  funext i
  fin_cases i <;> rfl

theorem upperRootWeightMap_entry (i j : Fin 2) :
    AffineGroupHopf.rootWeightMap upperWeight
        (GL2SplitReductive.upperRoot (R := R))
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then 1
      else if i = 0 ∧ j = 1 then
        torusCharacter R 3 upperWeight ⊗ₜ[R] Polynomial.X
      else 0 := by
  change (Polynomial.aeval
    (torusCharacter R 3 upperWeight ⊗ₜ[R] Polynomial.X))
      (GL2SplitReductive.upperPullback
        (GeneralLinearCoordinate.entry (Fin 2) R i j)) = _
  rw [GL2SplitReductive.upperPullback_entry]
  fin_cases i <;> fin_cases j <;> simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord]
  all_goals first | exact map_zero _ | exact map_one _ | (erw [map_zero]; done) | (erw [map_one]; done) | skip

theorem lowerRootWeightMap_entry (i j : Fin 2) :
    AffineGroupHopf.rootWeightMap lowerWeight
        (GL2SplitReductive.lowerRoot (R := R))
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      if i = j then 1
      else if i = 1 ∧ j = 0 then
        torusCharacter R 3 lowerWeight ⊗ₜ[R] Polynomial.X
      else 0 := by
  change (Polynomial.aeval
    (torusCharacter R 3 lowerWeight ⊗ₜ[R] Polynomial.X))
      (GL2SplitReductive.lowerPullback
        (GeneralLinearCoordinate.entry (Fin 2) R i j)) = _
  rw [GL2SplitReductive.lowerPullback_entry]
  fin_cases i <;> fin_cases j <;> simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord]
  all_goals first | exact map_zero _ | exact map_one _ | (erw [map_zero]; done) | (erw [map_one]; done) | skip

theorem upperRoot_weight_onGL2 :
    AffineGroupHopf.torusConjugationMap (torusToGL2 (R := R))
        (GL2SplitReductive.upperRoot (R := R)) =
      AffineGroupHopf.rootWeightMap upperWeight
        (GL2SplitReductive.upperRoot (R := R)) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  calc
    AffineGroupHopf.torusConjugationMap torusToGL2
        (GL2SplitReductive.upperRoot (R := R))
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      ∑ a, ∑ b,
        (torusToGL2 (GeneralLinearCoordinate.entry (Fin 2) R i a) *
          AffineGroupHopf.inverseSchemeHom torusToGL2
            (GeneralLinearCoordinate.entry (Fin 2) R b j)) ⊗ₜ[R]
          GL2SplitReductive.upperRoot
            (GeneralLinearCoordinate.entry (Fin 2) R a b) :=
      torusConjugationMap_entry _ i j
    _ = AffineGroupHopf.rootWeightMap upperWeight
        (GL2SplitReductive.upperRoot (R := R))
        (GeneralLinearCoordinate.entry (Fin 2) R i j) := by
      fin_cases i <;> fin_cases j <;> simp only [Fin.sum_univ_two]
      all_goals
        simp only [torusToGL2_entry, inverseTorusToGL2_entry,
          GL2SplitReductive.upperRoot_entry, torusCharacter_mul_neg]
      all_goals norm_num
      all_goals rw [upperRootWeightMap_entry]
      all_goals norm_num
      all_goals exact Algebra.TensorProduct.one_def.symm

theorem lowerRoot_weight_onGL2 :
    AffineGroupHopf.torusConjugationMap (torusToGL2 (R := R))
        (GL2SplitReductive.lowerRoot (R := R)) =
      AffineGroupHopf.rootWeightMap lowerWeight
        (GL2SplitReductive.lowerRoot (R := R)) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  calc
    AffineGroupHopf.torusConjugationMap torusToGL2
        (GL2SplitReductive.lowerRoot (R := R))
        (GeneralLinearCoordinate.entry (Fin 2) R i j) =
      ∑ a, ∑ b,
        (torusToGL2 (GeneralLinearCoordinate.entry (Fin 2) R i a) *
          AffineGroupHopf.inverseSchemeHom torusToGL2
            (GeneralLinearCoordinate.entry (Fin 2) R b j)) ⊗ₜ[R]
          GL2SplitReductive.lowerRoot
            (GeneralLinearCoordinate.entry (Fin 2) R a b) :=
      torusConjugationMap_entry _ i j
    _ = AffineGroupHopf.rootWeightMap lowerWeight
        (GL2SplitReductive.lowerRoot (R := R))
        (GeneralLinearCoordinate.entry (Fin 2) R i j) := by
      fin_cases i <;> fin_cases j <;> simp only [Fin.sum_univ_two]
      all_goals
        simp only [torusToGL2_entry, inverseTorusToGL2_entry,
          GL2SplitReductive.lowerRoot_entry, torusCharacter_mul_neg]
      all_goals norm_num
      all_goals rw [lowerRootWeightMap_entry]
      all_goals norm_num
      all_goals exact Algebra.TensorProduct.one_def.symm

theorem identitySection_conjugation_C (a : R) :
    AffineGroupHopf.torusConjugationMap (torusToGM (R := R))
        (identitySection (AdditiveGroupCoordinate.affineGroup R) GM)
        (LaurentPolynomial.C a) =
      algebraMap R ((T3).Coord ⊗[R] Polynomial R) a := by
  rw [show LaurentPolynomial.C a =
      algebraMap R (LaurentPolynomial R) a by rfl]
  exact (AffineGroupHopf.torusConjugationMap
    (torusToGM (R := R))
    (identitySection (AdditiveGroupCoordinate.affineGroup R) GM)).commutes a

theorem identitySection_conjugation_T (n : ℤ) :
    AffineGroupHopf.torusConjugationMap (torusToGM (R := R))
        (identitySection (AdditiveGroupCoordinate.affineGroup R) GM)
        (LaurentPolynomial.T n) = 1 := by
  change duplicateTorusFactor R 3
      (AffineGroupHopf.multiplyThreeMaps
        (torusToGM (R := R)).toSchemeHom
        (identitySection (AdditiveGroupCoordinate.affineGroup R) GM).toSchemeHom
        (AffineGroupHopf.inverseSchemeHom (torusToGM (R := R)))
        (LaurentPolynomial.T n)) = _
  rw [AffineGroupHopf.multiplyThreeMaps,
    AffineGroupHopf.multiplyMaps_apply, gm_comul_T,
    Algebra.TensorProduct.map_tmul,
    AffineGroupHopf.multiplyMaps_apply, gm_comul_T,
    Algebra.TensorProduct.map_tmul]
  change duplicateTorusFactor R 3
      (torusToGM (R := R) (LaurentPolynomial.T n) ⊗ₜ[R]
        (identitySection (AdditiveGroupCoordinate.affineGroup R) GM
            (LaurentPolynomial.T n) ⊗ₜ[R]
          AffineGroupHopf.inverseSchemeHom (torusToGM (R := R))
            (LaurentPolynomial.T n))) = 1
  rw [torusToGM_apply, identitySection_T, inverseTorusToGM_T,
    duplicateTorusFactor_tmul]
  rw [Algebra.TensorProduct.tmul_mul_tmul, ← LaurentPolynomial.T_add]
  simp only [add_neg_cancel, LaurentPolynomial.T_zero, one_mul]
  exact Algebra.TensorProduct.one_def.symm

theorem identitySection_rootWeight_C (alpha : Fin 3 → ℤ) (a : R) :
    AffineGroupHopf.rootWeightMap alpha
        (identitySection (AdditiveGroupCoordinate.affineGroup R) GM)
        (LaurentPolynomial.C a) =
      algebraMap R ((T3).Coord ⊗[R] Polynomial R) a := by
  rw [show LaurentPolynomial.C a =
      algebraMap R (LaurentPolynomial R) a by rfl]
  exact (AffineGroupHopf.rootWeightMap alpha
    (identitySection (AdditiveGroupCoordinate.affineGroup R) GM)).commutes a

theorem identitySection_rootWeight_T (alpha : Fin 3 → ℤ) (n : ℤ) :
    AffineGroupHopf.rootWeightMap alpha
        (identitySection (AdditiveGroupCoordinate.affineGroup R) GM)
        (LaurentPolynomial.T n) = 1 := by
  change (Polynomial.aeval
    (torusCharacter R 3 alpha ⊗ₜ[R] Polynomial.X))
      (identitySection (AdditiveGroupCoordinate.affineGroup R) GM
        (LaurentPolynomial.T n)) = _
  rw [identitySection_T, map_one]

theorem identitySection_weight (alpha : Fin 3 → ℤ) :
    AffineGroupHopf.torusConjugationMap (torusToGM (R := R))
        (identitySection (AdditiveGroupCoordinate.affineGroup R) GM) =
      AffineGroupHopf.rootWeightMap alpha
        (identitySection (AdditiveGroupCoordinate.affineGroup R) GM) := by
  apply DFunLike.ext _ _
  intro x
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy => simp only [map_add, hx, hy]
  | C_mul_T n a =>
      rw [map_mul, map_mul]
      rw [identitySection_conjugation_C, identitySection_rootWeight_C,
        identitySection_conjugation_T, identitySection_rootWeight_T]

noncomputable def upperRoot :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup R) P :=
  AffineGroupHopf.pair GL2 GM
    (GL2SplitReductive.upperRoot (R := R))
    (identitySection (AdditiveGroupCoordinate.affineGroup R) GM)

noncomputable def lowerRoot :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup R) P :=
  AffineGroupHopf.pair GL2 GM
    (GL2SplitReductive.lowerRoot (R := R))
    (identitySection (AdditiveGroupCoordinate.affineGroup R) GM)

noncomputable def leftInclusion : AffineGroupHopf.Hom GL2 P :=
  AffineGroupHopf.pair GL2 GM (AffineGroupHopf.Hom.id GL2)
    (identitySection GL2 GM)

noncomputable def rightInclusion : AffineGroupHopf.Hom GM P :=
  AffineGroupHopf.pair GL2 GM (identitySection GM GL2)
    (AffineGroupHopf.Hom.id GM)

@[simp]
theorem leftInclusion_tmul
    (a : GeneralLinearCoordinate.Coordinate (Fin 2) R)
    (b : LaurentPolynomial R) :
    (leftInclusion (R := R)).toSchemeHom (a ⊗ₜ[R] b) =
      a * algebraMap R (GeneralLinearCoordinate.Coordinate (Fin 2) R)
        (Coalgebra.counit (R := R) b) := by
  change leftInclusion (R := R) (a ⊗ₜ[R] b) = _
  rw [leftInclusion, AffineGroupHopf.pair_tmul]
  rfl

@[simp]
theorem rightInclusion_tmul
    (a : GeneralLinearCoordinate.Coordinate (Fin 2) R)
    (b : LaurentPolynomial R) :
    (rightInclusion (R := R)).toSchemeHom (a ⊗ₜ[R] b) =
      algebraMap R (LaurentPolynomial R) (Coalgebra.counit (R := R) a) * b := by
  change rightInclusion (R := R) (a ⊗ₜ[R] b) = _
  rw [rightInclusion, AffineGroupHopf.pair_tmul]
  rfl

noncomputable def tailSection : AffineGroupHopf.Hom T2 T3 :=
  AffineGroupHopf.pair GM T2 (identitySection T2 GM)
    (AffineGroupHopf.Hom.id T2)

noncomputable def headSection : AffineGroupHopf.Hom GM T3 :=
  AffineGroupHopf.pair GM T2 (AffineGroupHopf.Hom.id GM)
    (identitySection GM T2)

theorem left_diagonal_factor :
    AffineGroupHopf.Hom.comp leftInclusion
        (GL2SplitReductive.diagonalTorus (R := R)) =
      AffineGroupHopf.Hom.comp torusEmb tailSection := by
  apply AffineGroupHopf.hom_ext GL2 GM
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, leftInclusion, torusEmb, tailSection, torusToGL2,
      ← AffineGroupHopf.Hom.comp_assoc]
    rw [AffineGroupHopf.Hom.comp_assoc, AffineGroupHopf.snd_comp_pair,
      AffineGroupHopf.Hom.id_comp]
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, leftInclusion, torusEmb, tailSection, torusToGM,
      ← AffineGroupHopf.Hom.comp_assoc]

theorem left_upper_factor :
    AffineGroupHopf.Hom.comp leftInclusion
        (GL2SplitReductive.upperRoot (R := R)) = upperRoot := by
  apply AffineGroupHopf.hom_ext GL2 GM
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, leftInclusion, upperRoot, ← AffineGroupHopf.Hom.comp_assoc]
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, leftInclusion, upperRoot, ← AffineGroupHopf.Hom.comp_assoc]

theorem left_lower_factor :
    AffineGroupHopf.Hom.comp leftInclusion
        (GL2SplitReductive.lowerRoot (R := R)) = lowerRoot := by
  apply AffineGroupHopf.hom_ext GL2 GM
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, leftInclusion, lowerRoot, ← AffineGroupHopf.Hom.comp_assoc]
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, leftInclusion, lowerRoot, ← AffineGroupHopf.Hom.comp_assoc]

theorem right_torus_factor :
    rightInclusion (R := R) =
      AffineGroupHopf.Hom.comp torusEmb headSection := by
  apply AffineGroupHopf.hom_ext GL2 GM
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, rightInclusion, torusEmb, headSection, torusToGL2,
      ← AffineGroupHopf.Hom.comp_assoc]
    rw [AffineGroupHopf.Hom.comp_assoc, AffineGroupHopf.snd_comp_pair,
      comp_identitySection]
  · simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, rightInclusion, torusEmb, headSection, torusToGM,
      ← AffineGroupHopf.Hom.comp_assoc]

@[simp]
theorem fst_comp_torusEmb :
    AffineGroupHopf.Hom.comp (AffineGroupHopf.fst GL2 GM) torusEmb =
      torusToGL2 := by
  exact AffineGroupHopf.fst_comp_pair _ _ _ _

@[simp]
theorem snd_comp_torusEmb :
    AffineGroupHopf.Hom.comp (AffineGroupHopf.snd GL2 GM) torusEmb =
      torusToGM := by
  exact AffineGroupHopf.snd_comp_pair _ _ _ _

@[simp]
theorem fst_comp_upperRoot :
    AffineGroupHopf.Hom.comp (AffineGroupHopf.fst GL2 GM) upperRoot =
      GL2SplitReductive.upperRoot := by
  exact AffineGroupHopf.fst_comp_pair _ _ _ _

@[simp]
theorem snd_comp_upperRoot :
    AffineGroupHopf.Hom.comp (AffineGroupHopf.snd GL2 GM) upperRoot =
      identitySection (AdditiveGroupCoordinate.affineGroup R) GM := by
  exact AffineGroupHopf.snd_comp_pair _ _ _ _

@[simp]
theorem fst_comp_lowerRoot :
    AffineGroupHopf.Hom.comp (AffineGroupHopf.fst GL2 GM) lowerRoot =
      GL2SplitReductive.lowerRoot := by
  exact AffineGroupHopf.fst_comp_pair _ _ _ _

@[simp]
theorem snd_comp_lowerRoot :
    AffineGroupHopf.Hom.comp (AffineGroupHopf.snd GL2 GM) lowerRoot =
      identitySection (AdditiveGroupCoordinate.affineGroup R) GM := by
  exact AffineGroupHopf.snd_comp_pair _ _ _ _

theorem upperRoot_weight_fst
    (a : GeneralLinearCoordinate.Coordinate (Fin 2) R) :
    AffineGroupHopf.torusConjugationMap torusEmb upperRoot
        (AffineGroupHopf.fst GL2 GM a) =
      AffineGroupHopf.rootWeightMap upperWeight upperRoot
        (AffineGroupHopf.fst GL2 GM a) := by
  have hconj := DFunLike.congr_fun
    (AffineGroupHopf.torusConjugationMap_comp
      (AffineGroupHopf.fst GL2 GM) torusEmb upperRoot) a
  have hweight := DFunLike.congr_fun
    (AffineGroupHopf.rootWeightMap_comp upperWeight
      (AffineGroupHopf.fst GL2 GM) upperRoot) a
  rw [fst_comp_torusEmb, fst_comp_upperRoot] at hconj
  rw [fst_comp_upperRoot] at hweight
  calc
    _ = AffineGroupHopf.torusConjugationMap torusToGL2
        (GL2SplitReductive.upperRoot (R := R)) a := hconj.symm
    _ = AffineGroupHopf.rootWeightMap upperWeight
        (GL2SplitReductive.upperRoot (R := R)) a :=
      DFunLike.congr_fun (upperRoot_weight_onGL2 (R := R)) a
    _ = _ := hweight

theorem upperRoot_weight_snd (b : LaurentPolynomial R) :
    AffineGroupHopf.torusConjugationMap torusEmb upperRoot
        (AffineGroupHopf.snd GL2 GM b) =
      AffineGroupHopf.rootWeightMap upperWeight upperRoot
        (AffineGroupHopf.snd GL2 GM b) := by
  have hconj := DFunLike.congr_fun
    (AffineGroupHopf.torusConjugationMap_comp
      (AffineGroupHopf.snd GL2 GM) torusEmb upperRoot) b
  have hweight := DFunLike.congr_fun
    (AffineGroupHopf.rootWeightMap_comp upperWeight
      (AffineGroupHopf.snd GL2 GM) upperRoot) b
  rw [snd_comp_torusEmb, snd_comp_upperRoot] at hconj
  rw [snd_comp_upperRoot] at hweight
  calc
    _ = AffineGroupHopf.torusConjugationMap torusToGM
        (identitySection (AdditiveGroupCoordinate.affineGroup R) GM) b :=
      hconj.symm
    _ = AffineGroupHopf.rootWeightMap upperWeight
        (identitySection (AdditiveGroupCoordinate.affineGroup R) GM) b :=
      DFunLike.congr_fun (identitySection_weight upperWeight) b
    _ = _ := hweight

theorem lowerRoot_weight_fst
    (a : GeneralLinearCoordinate.Coordinate (Fin 2) R) :
    AffineGroupHopf.torusConjugationMap torusEmb lowerRoot
        (AffineGroupHopf.fst GL2 GM a) =
      AffineGroupHopf.rootWeightMap lowerWeight lowerRoot
        (AffineGroupHopf.fst GL2 GM a) := by
  have hconj := DFunLike.congr_fun
    (AffineGroupHopf.torusConjugationMap_comp
      (AffineGroupHopf.fst GL2 GM) torusEmb lowerRoot) a
  have hweight := DFunLike.congr_fun
    (AffineGroupHopf.rootWeightMap_comp lowerWeight
      (AffineGroupHopf.fst GL2 GM) lowerRoot) a
  rw [fst_comp_torusEmb, fst_comp_lowerRoot] at hconj
  rw [fst_comp_lowerRoot] at hweight
  calc
    _ = AffineGroupHopf.torusConjugationMap torusToGL2
        (GL2SplitReductive.lowerRoot (R := R)) a := hconj.symm
    _ = AffineGroupHopf.rootWeightMap lowerWeight
        (GL2SplitReductive.lowerRoot (R := R)) a :=
      DFunLike.congr_fun (lowerRoot_weight_onGL2 (R := R)) a
    _ = _ := hweight

theorem lowerRoot_weight_snd (b : LaurentPolynomial R) :
    AffineGroupHopf.torusConjugationMap torusEmb lowerRoot
        (AffineGroupHopf.snd GL2 GM b) =
      AffineGroupHopf.rootWeightMap lowerWeight lowerRoot
        (AffineGroupHopf.snd GL2 GM b) := by
  have hconj := DFunLike.congr_fun
    (AffineGroupHopf.torusConjugationMap_comp
      (AffineGroupHopf.snd GL2 GM) torusEmb lowerRoot) b
  have hweight := DFunLike.congr_fun
    (AffineGroupHopf.rootWeightMap_comp lowerWeight
      (AffineGroupHopf.snd GL2 GM) lowerRoot) b
  rw [snd_comp_torusEmb, snd_comp_lowerRoot] at hconj
  rw [snd_comp_lowerRoot] at hweight
  calc
    _ = AffineGroupHopf.torusConjugationMap torusToGM
        (identitySection (AdditiveGroupCoordinate.affineGroup R) GM) b :=
      hconj.symm
    _ = AffineGroupHopf.rootWeightMap lowerWeight
        (identitySection (AdditiveGroupCoordinate.affineGroup R) GM) b :=
      DFunLike.congr_fun (identitySection_weight lowerWeight) b
    _ = _ := hweight

theorem upperRoot_weight :
    AffineGroupHopf.torusConjugationMap (torusEmb (R := R)) upperRoot =
      AffineGroupHopf.rootWeightMap upperWeight upperRoot := by
  apply Algebra.TensorProduct.ext'
  intro a b
  have hab : (a ⊗ₜ[R] b :
      GeneralLinearCoordinate.Coordinate (Fin 2) R ⊗[R] LaurentPolynomial R) =
      AffineGroupHopf.fst GL2 GM a * AffineGroupHopf.snd GL2 GM b := by
    rw [AffineGroupHopf.fst_apply, AffineGroupHopf.snd_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hab, map_mul, map_mul]
  -- Mathlib v4.34: rewrite the two factors instead of elaborating `congrArg₂`.
  erw [upperRoot_weight_fst (R := R) a, upperRoot_weight_snd (R := R) b]
  rfl

theorem lowerRoot_weight :
    AffineGroupHopf.torusConjugationMap (torusEmb (R := R)) lowerRoot =
      AffineGroupHopf.rootWeightMap lowerWeight lowerRoot := by
  apply Algebra.TensorProduct.ext'
  intro a b
  have hab : (a ⊗ₜ[R] b :
      GeneralLinearCoordinate.Coordinate (Fin 2) R ⊗[R] LaurentPolynomial R) =
      AffineGroupHopf.fst GL2 GM a * AffineGroupHopf.snd GL2 GM b := by
    rw [AffineGroupHopf.fst_apply, AffineGroupHopf.snd_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hab, map_mul, map_mul]
  -- Mathlib v4.34: rewrite the two factors instead of elaborating `congrArg₂`.
  erw [lowerRoot_weight_fst (R := R) a, lowerRoot_weight_snd (R := R) b]
  rfl

theorem sum_smul_counit
    {A : Type u} [CommRing A] [Algebra R A] [Coalgebra R A]
    {ι : Type*} {a : A} (repr : Coalgebra.Repr R a ι) :
    ∑ i ∈ repr.index, repr.left i *
        algebraMap R A (Coalgebra.counit (R := R) (repr.right i)) = a := by
  have h := Coalgebra.sum_tmul_counit_eq repr
  have h' := congrArg (TensorProduct.rid R A) h
  simpa only [map_sum, TensorProduct.rid_tmul, Algebra.smul_def, mul_comm,
    map_one, one_mul, mul_one]
    using h'

theorem scalar_swap_tmul
    {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]
    (a : A) (b : B) (r s : R) :
    (a * algebraMap R A s) ⊗ₜ[R] (algebraMap R B r * b) =
      (a * algebraMap R A r) ⊗ₜ[R] (algebraMap R B s * b) := by
  rw [mul_comm a (algebraMap R A s), mul_comm a (algebraMap R A r)]
  simp only [← Algebra.smul_def]
  rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul]
  simp only [smul_smul, mul_comm]

theorem multiplyFactorInclusions :
    AffineGroupHopf.multiplyMaps
        (leftInclusion (R := R)).toSchemeHom
        (rightInclusion (R := R)).toSchemeHom =
      AlgHom.id R (GeneralLinearCoordinate.Coordinate (Fin 2) R ⊗[R]
        LaurentPolynomial R) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  change Algebra.TensorProduct.map
      (leftInclusion (R := R)).toSchemeHom
      (rightInclusion (R := R)).toSchemeHom
      (Bialgebra.comulAlgHom R
        (GeneralLinearCoordinate.Coordinate (Fin 2) R ⊗[R]
          LaurentPolynomial R) (a ⊗ₜ[R] b)) = a ⊗ₜ[R] b
  rw [Bialgebra.TensorProduct.comulAlgHom_def]
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul]
  let ra := Coalgebra.Repr.arbitrary R a
  let rb := Coalgebra.Repr.arbitrary R b
  change Algebra.TensorProduct.map
      (leftInclusion (R := R)).toSchemeHom
      (rightInclusion (R := R)).toSchemeHom
      ((Algebra.TensorProduct.tensorTensorTensorComm R R R R
        (GeneralLinearCoordinate.Coordinate (Fin 2) R)
        (GeneralLinearCoordinate.Coordinate (Fin 2) R)
        (LaurentPolynomial R) (LaurentPolynomial R))
          (Coalgebra.comul (R := R) a ⊗ₜ[R]
            Coalgebra.comul (R := R) b)) = a ⊗ₜ[R] b
  have hra : Coalgebra.comul (R := R) a =
      ∑ i ∈ ra.index, ra.left i ⊗ₜ[R] ra.right i := ra.eq.symm
  have hrb : Coalgebra.comul (R := R) b =
      ∑ i ∈ rb.index, rb.left i ⊗ₜ[R] rb.right i := rb.eq.symm
  have hcomul : Coalgebra.comul (R := R) a ⊗ₜ[R]
        Coalgebra.comul (R := R) b =
      (∑ i ∈ ra.index, ra.left i ⊗ₜ[R] ra.right i) ⊗ₜ[R]
        (∑ i ∈ rb.index, rb.left i ⊗ₜ[R] rb.right i) :=
    congrArg₂ (fun x y => x ⊗ₜ[R] y) hra hrb
  calc
    _ = Algebra.TensorProduct.map
        (leftInclusion (R := R)).toSchemeHom
        (rightInclusion (R := R)).toSchemeHom
        ((Algebra.TensorProduct.tensorTensorTensorComm R R R R
          (GeneralLinearCoordinate.Coordinate (Fin 2) R)
          (GeneralLinearCoordinate.Coordinate (Fin 2) R)
          (LaurentPolynomial R) (LaurentPolynomial R))
            ((∑ i ∈ ra.index, ra.left i ⊗ₜ[R] ra.right i) ⊗ₜ[R]
              (∑ i ∈ rb.index, rb.left i ⊗ₜ[R] rb.right i))) :=
      congrArg (Algebra.TensorProduct.map
        (leftInclusion (R := R)).toSchemeHom
        (rightInclusion (R := R)).toSchemeHom)
        (congrArg (Algebra.TensorProduct.tensorTensorTensorComm R R R R
          (GeneralLinearCoordinate.Coordinate (Fin 2) R)
          (GeneralLinearCoordinate.Coordinate (Fin 2) R)
          (LaurentPolynomial R) (LaurentPolynomial R)) hcomul)
    _ = _ := by
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
        Algebra.TensorProduct.tensorTensorTensorComm_tmul,
        Algebra.TensorProduct.map_tmul]
      simp_rw [leftInclusion_tmul (R := R), rightInclusion_tmul (R := R)]
      calc
        _ = ∑ j ∈ rb.index, ∑ i ∈ ra.index,
            (ra.left i * algebraMap R (GL2).Coord
                (Coalgebra.counit (R := R) (ra.right i))) ⊗ₜ[R]
              (algebraMap R (GM).Coord
                  (Coalgebra.counit (R := R) (rb.left j)) * rb.right j) := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          exact scalar_swap_tmul (R := R) (ra.left i) (rb.right j)
            (Coalgebra.counit (R := R) (ra.right i))
            (Coalgebra.counit (R := R) (rb.left j))
        _ = _ := by
          have ha : ∑ i ∈ ra.index, ra.left i *
              algebraMap R (GL2).Coord
                (Coalgebra.counit (R := R) (ra.right i)) = a :=
            sum_smul_counit ra
          have hb : ∑ i ∈ rb.index,
              algebraMap R (GM).Coord
                  (Coalgebra.counit (R := R) (rb.left i)) * rb.right i = b := by
            simpa only [Algebra.smul_def] using! Coalgebra.sum_counit_smul rb
          simp_rw [← TensorProduct.sum_tmul]
          rw [ha]
          simp_rw [← TensorProduct.tmul_sum]
          rw [hb]

theorem tensorMap_eq_zero_of_mem_idealTensorSum
    {A X Y : Type u} [CommRing A] [Algebra R A]
    [CommRing X] [Algebra R X] [CommRing Y] [Algebra R Y]
    {I : Ideal A} (f : A →ₐ[R] X) (g : A →ₐ[R] Y)
    (hf : ∀ a ∈ I, f a = 0) (hg : ∀ a ∈ I, g a = 0)
    {x : A ⊗[R] A} (hx : x ∈ idealTensorSum R I) :
    TensorProduct.map f.toLinearMap g.toLinearMap x = 0 := by
  have hsubf : f.toLinearMap ∘ₗ ((I.restrictScalars R).subtype) = 0 := by
    ext a
    exact hf a.1 a.2
  have hsubg : g.toLinearMap ∘ₗ ((I.restrictScalars R).subtype) = 0 := by
    ext a
    exact hg a.1 a.2
  have hle : idealTensorSum R I ≤ LinearMap.ker
      (TensorProduct.map f.toLinearMap g.toLinearMap) := by
    refine sup_le (LinearMap.range_le_ker_iff.mpr ?_)
      (LinearMap.range_le_ker_iff.mpr ?_)
    · rw [← TensorProduct.map_comp, hsubf, LinearMap.comp_id,
        TensorProduct.map_zero_left]
    · rw [← TensorProduct.map_comp, hsubg, LinearMap.comp_id,
        TensorProduct.map_zero_right]
  exact hle hx

theorem multiplyMaps_annihilates
    {G X Y : AffineGroupHopf.{u, u} R}
    (H : G.ClosedSubgroup)
    (f : AffineGroupHopf.SchemeHom X G)
    (g : AffineGroupHopf.SchemeHom Y G)
    (hf : ∀ a ∈ H.ideal.toIdeal, f a = 0)
    (hg : ∀ a ∈ H.ideal.toIdeal, g a = 0) :
    ∀ a ∈ H.ideal.toIdeal, AffineGroupHopf.multiplyMaps f g a = 0 := by
  intro a ha
  exact tensorMap_eq_zero_of_mem_idealTensorSum f g hf hg
    (H.ideal.comul_mem a ha)

theorem generated_by_torus_and_roots
    (H : AffineGroupHopf.ClosedSubgroup (AffineGroupHopf.prod GL2 GM))
    (hTorus : ∀ a ∈ H.ideal.toIdeal, torusEmb a = 0)
    (hUpper : ∀ a ∈ H.ideal.toIdeal, upperRoot a = 0)
    (hLower : ∀ a ∈ H.ideal.toIdeal, lowerRoot a = 0) :
    H.ideal.toIdeal = ⊥ := by
  let HL : AffineGroupHopf.ClosedSubgroup GL2 :=
    ⟨HopfIdeal.map (leftInclusion (R := R)) H.ideal⟩
  have hLeftIdeal : HL.ideal.toIdeal = ⊥ := by
    apply GL2SplitReductive.generated_by_diagonal_and_roots HL
    · intro b hb
      let f : (GL2).Coord →ₐ[R] (T2).Coord :=
        GL2SplitReductive.diagonalTorus (R := R)
      show f b = 0
      have hle : HL.ideal.toIdeal ≤ RingHom.ker f.toRingHom := by
        show Ideal.map _ _ ≤ _
        refine Ideal.map_le_iff_le_comap.2 (fun x hx => ?_)
        simp only [Ideal.mem_comap, RingHom.mem_ker]
        change GL2SplitReductive.diagonalTorus (R := R)
            (leftInclusion (R := R) x) = 0
        calc
          _ = tailSection (R := R) (torusEmb (R := R) x) :=
            BialgHom.congr_fun (left_diagonal_factor (R := R)) x
          _ = 0 := by rw [hTorus x hx, map_zero]
      exact RingHom.mem_ker.1 (hle hb)
    · intro b hb
      let f : (GL2).Coord →ₐ[R] Polynomial R :=
        (GL2SplitReductive.upperRoot (R := R)).toSchemeHom
      show f b = 0
      have hle : HL.ideal.toIdeal ≤ RingHom.ker f.toRingHom := by
        show Ideal.map _ _ ≤ _
        refine Ideal.map_le_iff_le_comap.2 (fun x hx => ?_)
        simp only [Ideal.mem_comap, RingHom.mem_ker]
        change GL2SplitReductive.upperRoot (R := R)
            (leftInclusion (R := R) x) = 0
        calc
          _ = upperRoot (R := R) x :=
            BialgHom.congr_fun (left_upper_factor (R := R)) x
          _ = 0 := hUpper x hx
      exact RingHom.mem_ker.1 (hle hb)
    · intro b hb
      let f : (GL2).Coord →ₐ[R] Polynomial R :=
        (GL2SplitReductive.lowerRoot (R := R)).toSchemeHom
      show f b = 0
      have hle : HL.ideal.toIdeal ≤ RingHom.ker f.toRingHom := by
        show Ideal.map _ _ ≤ _
        refine Ideal.map_le_iff_le_comap.2 (fun x hx => ?_)
        simp only [Ideal.mem_comap, RingHom.mem_ker]
        change GL2SplitReductive.lowerRoot (R := R)
            (leftInclusion (R := R) x) = 0
        calc
          _ = lowerRoot (R := R) x :=
            BialgHom.congr_fun (left_lower_factor (R := R)) x
          _ = 0 := hLower x hx
      exact RingHom.mem_ker.1 (hle hb)
  have hLeft : ∀ a ∈ H.ideal.toIdeal, leftInclusion (R := R) a = 0 := by
    intro a ha
    have hmem : leftInclusion (R := R) a ∈ HL.ideal.toIdeal :=
      Ideal.mem_map_of_mem _ ha
    rw [hLeftIdeal] at hmem
    simpa only [Ideal.mem_bot] using! hmem
  have hRight : ∀ a ∈ H.ideal.toIdeal, rightInclusion (R := R) a = 0 := by
    intro a ha
    calc
      rightInclusion (R := R) a =
          headSection (R := R) (torusEmb (R := R) a) :=
        BialgHom.congr_fun (right_torus_factor (R := R)) a
      _ = 0 := by rw [hTorus a ha, map_zero]
  apply bot_unique
  intro a ha
  have hmul := multiplyMaps_annihilates H
    (leftInclusion (R := R)).toSchemeHom
    (rightInclusion (R := R)).toSchemeHom hLeft hRight a ha
  rw [multiplyFactorInclusions (R := R)] at hmul
  simpa only [AlgHom.id_apply, Ideal.mem_bot] using! hmul

theorem upperRoot_surjective : Function.Surjective (upperRoot (R := R)) := by
  intro q
  obtain ⟨a, ha⟩ := GL2SplitReductive.upperRoot_surjective (R := R) q
  refine ⟨a ⊗ₜ[R] (1 : LaurentPolynomial R), ?_⟩
  rw [upperRoot, AffineGroupHopf.pair_tmul, ha]
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord]

theorem lowerRoot_surjective : Function.Surjective (lowerRoot (R := R)) := by
  intro q
  obtain ⟨a, ha⟩ := GL2SplitReductive.lowerRoot_surjective (R := R) q
  refine ⟨a ⊗ₜ[R] (1 : LaurentPolynomial R), ?_⟩
  rw [lowerRoot, AffineGroupHopf.pair_tmul, ha]
  simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord]

noncomputable def roots : Finset (Fin 3 → ℤ) :=
  {upperWeight, lowerWeight}

theorem roots_ne_zero (alpha : Fin 3 → ℤ) (halpha : alpha ∈ roots) :
    alpha ≠ 0 := by
  simp only [roots, Finset.mem_insert, Finset.mem_singleton] at halpha
  rcases halpha with rfl | rfl
  · exact upperWeight_ne_zero
  · exact lowerWeight_ne_zero

theorem roots_neg (alpha : Fin 3 → ℤ) (halpha : alpha ∈ roots) :
    -alpha ∈ roots := by
  simp only [roots, Finset.mem_insert, Finset.mem_singleton] at halpha ⊢
  rcases halpha with rfl | rfl
  · exact Or.inr lowerWeight_eq_neg_upperWeight.symm
  · exact Or.inl (by rw [lowerWeight_eq_neg_upperWeight, neg_neg])

noncomputable def rootEmbedding
    (alpha : Fin 3 → ℤ) (_ : alpha ∈ roots) :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup R) P :=
  if alpha = upperWeight then upperRoot else lowerRoot

theorem rootEmbedding_surjective
    (alpha : Fin 3 → ℤ) (halpha : alpha ∈ roots) :
    Function.Surjective (rootEmbedding (R := R) alpha halpha) := by
  by_cases h : alpha = upperWeight
  · simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, rootEmbedding, h] using! upperRoot_surjective (R := R)
  · have halower : alpha = lowerWeight := by
      simpa only [roots, Finset.mem_insert, Finset.mem_singleton, h,
        false_or] using halpha
    simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, rootEmbedding, h, halower] using! lowerRoot_surjective (R := R)

theorem rootEmbedding_weight
    (alpha : Fin 3 → ℤ) (halpha : alpha ∈ roots) :
    AffineGroupHopf.torusConjugationMap (torusEmb (R := R))
        (rootEmbedding (R := R) alpha halpha) =
      AffineGroupHopf.rootWeightMap alpha
        (rootEmbedding (R := R) alpha halpha) := by
  by_cases h : alpha = upperWeight
  · subst alpha
    simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, rootEmbedding] using! upperRoot_weight (R := R)
  · have halower : alpha = lowerWeight := by
      simpa only [roots, Finset.mem_insert, Finset.mem_singleton, h,
        false_or] using halpha
    subst alpha
    simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, rootEmbedding, lowerWeight_ne_upperWeight] using!
      lowerRoot_weight (R := R)

noncomputable def splitReductiveDatum :
    AffineGroupHopf.SplitReductiveDatum P where
  flat := by
    haveI : Module.Flat R
        (GeneralLinearCoordinate.Coordinate (Fin 2) R) :=
      (GL2SplitReductive.splitReductiveDatum (R := R)).flat
    haveI : Module.Flat R (LaurentPolynomial R) :=
      (multiplicativeGroupDatum R).flat
    change Module.Flat R
      (GeneralLinearCoordinate.Coordinate (Fin 2) R ⊗[R] LaurentPolynomial R)
    haveI : Module.Flat (GeneralLinearCoordinate.Coordinate (Fin 2) R)
        (GeneralLinearCoordinate.Coordinate (Fin 2) R ⊗[R]
          LaurentPolynomial R) :=
      Module.Flat.baseChange R
        (GeneralLinearCoordinate.Coordinate (Fin 2) R) (LaurentPolynomial R)
    exact Module.Flat.trans R
      (GeneralLinearCoordinate.Coordinate (Fin 2) R)
      (GeneralLinearCoordinate.Coordinate (Fin 2) R ⊗[R]
        LaurentPolynomial R)
  rank := 3
  torusEmb := torusEmb
  torusEmb_surjective := torusEmb_surjective
  roots := roots
  roots_ne_zero := roots_ne_zero
  roots_neg := roots_neg
  rootEmb := rootEmbedding
  rootEmb_surjective := rootEmbedding_surjective
  root_weight := rootEmbedding_weight
  generated := by
    intro H hTorus hRoots
    apply generated_by_torus_and_roots H hTorus
    · intro a ha
      have h := hRoots upperWeight (by simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, roots]) a ha
      simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, rootEmbedding] using! h
    · intro a ha
      have h := hRoots lowerWeight (by simp [-splitTorus_succ_Coord, -splitTorus_zero_Coord, roots]) a ha
      simpa [-splitTorus_succ_Coord, -splitTorus_zero_Coord, rootEmbedding, lowerWeight_ne_upperWeight] using! h

/-- `GL₂ × 𝔾ₘ` is weakly (root-generation) reductive (`IsReductive`).  The
strong statement over `ℤ_(p)` is `GL2TimesGmSGA3.isSplitReductiveSGA3`
(`RequestProject/Vasiu/GL2TimesGmSplitReductiveSGA3.lean`). -/
theorem isReductive : AffineGroupHopf.IsReductive P :=
  ⟨splitReductiveDatum⟩

end GL2TimesGmSplitReductive
end VasiuICM
