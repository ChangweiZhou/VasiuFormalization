/-
Adapted from anthropics/fermats-last-theorem, Apache-2.0.
Pinned commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
Upstream path: Definitions/Def_WeierstrassCurve_EDSEngine.lean
Upstream lines: 483-713
Modified 2026-10-08: Split into bounded modules; replace compatibility import with Mathlib 4.28 aliases.
Copyright/attribution notices: LICENSE, NOTICE, ATTRIBUTION.md in this directory.
-/
import RequestProject.External.FLT.DivisionPolynomialTorsion.EDSRelations

section PortEllSequenceCore

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (W : ℤ → R)
variable {F} [FunLike F R S] [RingHomClass F R S] (f : F)

open scoped nonZeroDivisors

open EllSequenceFLT

variable {W}

lemma IsEllSequence'.map (h : IsEllSequence' W) : IsEllSequence' (f ∘ W) :=
  fun m n r => by simpa using! congr_arg f (h m n r)

lemma IsDivSequence'.map (h : IsDivSequence' W) : IsDivSequence' (f ∘ W) :=
  (map_dvd f <| h · · ·)

lemma IsEllDivSequence'.map (h : IsEllDivSequence' W) : IsEllDivSequence' (f ∘ W) :=
  ⟨IsEllSequence'.map f h.1, IsDivSequence'.map f h.2⟩

namespace IsEllSequence'

open EllSequenceFLT

variable (ell : IsEllSequence' W)

include ell in
lemma oddRec (m : ℤ) : OddRec W m := (rel₃_iff_oddRec W m).mp (ell _ _ _)
include ell in
lemma evenRec (m : ℤ) : EvenRec W m := (rel₃_iff_evenRec W m).mp (ell _ _ _)

include ell in
lemma zero' [IsReduced R] : W 0 = 0 := by
  have := ell 0 0 0
  simp_rw [add_zero, sub_self, mul_assoc, ← pow_succ'] at this
  exact IsReduced.eq_zero _ ⟨_, this⟩
include ell in

lemma zero (m : ℤ) (mem : W (2 * m) ∈ R⁰) : W 0 = 0 := by
  have := ell m m (2 * m)
  rw [add_comm, sub_self, sub_self, ← two_mul, mul_comm (W _)] at this
  exact (mem_nonZeroDivisors_iff.mp mem).2 _
    ((mem_nonZeroDivisors_iff.mp (pow_mem mem 2)).2 _ this)
include ell in
lemma sub_add_neg_sub_mul_eq_zero (m n r : ℤ) :
    (W (m - n) + W (-(m - n))) * W (m + n) * W r ^ 2 = 0 := by
  have := congr($(ell m n r) + $(ell n m r))
  rw [add_comm n, ← right_distrib, ← left_distrib, mul_comm (W _)] at this
  convert this using 4 <;> ring_nf

variable (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)

include ell one two in

lemma neg (m : ℤ) : W (-m) = - W m := by
  rw [eq_neg_iff_add_eq_zero]
  obtain ⟨m, rfl|rfl⟩ := m.even_or_odd'
  on_goal 1 => apply (mem_nonZeroDivisors_iff.mp two).2
  on_goal 2 => apply (mem_nonZeroDivisors_iff.mp one).2
  all_goals apply (mem_nonZeroDivisors_iff.mp (pow_mem one 2)).2
  · convert sub_add_neg_sub_mul_eq_zero ell (1 - m) (m + 1) 1 using 2; ring_nf
  · convert sub_add_neg_sub_mul_eq_zero ell (-m) (m + 1) 1 using 2; ring_nf
include ell one two in
protected lemma rel₄ {a b c d : ℤ} (same : HaveSameParity₄ a b c d) : rel₄ W a b c d = 0 :=
  rel₄_of_oddRec_evenRec (ell.neg one two) (ell.zero 1 two) one two
    (fun _ _ ↦ ell.oddRec _) (fun _ _ ↦ ell.evenRec _) same
include ell one two in
protected lemma net (p q r s : ℤ) : net W p q r s = 0 := by
  rw [net_eq_rel₄]
  refine ell.rel₄ one two ?_
  simp_rw [HaveSameParity₄, Int.negOnePow_add, Int.negOnePow_two_mul, one_mul, true_and]
include ell in
include one two in
lemma invarFLT (s m n : ℤ) : invarNum W s m * invarDenom W s n = invarNum W s n * invarDenom W s m :=
  invar_of_net _ (ell.net one two) _ _ _
end IsEllSequence'

variable (b c d : R)

lemma invarNum_normEDS_FLT (n : ℤ) : letI W := normEDS b c d
    invarNum W 1 n = W (n + 2) * W (n - 1) ^ 2 + W (n + 1) ^ 2 * W (n - 2) + W n ^ 3 * b ^ 2 := by
  simp [invarNum]
lemma invarNum_normEDS_two_FLT : invarNum (normEDS b c d) 1 2 = (d + b ^ 4) * b := by
  simp [invarNum, right_distrib, ← pow_succ, ← pow_add]
lemma invarDenom_normEDS_two_FLT : invarDenom (normEDS b c d) 1 2 = c * b := by simp [invarDenom]

section Complement

variable (b c d : R) (m : ℤ)

def compl₂EDSAux_FLT : R :=
  preNormEDS (b ^ 4) c d (m - 2) * preNormEDS (b ^ 4) c d (m + 1) ^ 2 * if Even m then 1 else b

@[simp] lemma compl₂EDSAux_zero_FLT : compl₂EDSAux_FLT b c d 0 = -1 := by simp [compl₂EDSAux_FLT]
@[simp] lemma compl₂EDSAux_one_FLT : compl₂EDSAux_FLT b c d 1 = -b := by simp [compl₂EDSAux_FLT]
@[simp] lemma compl₂EDSAux_neg_one_FLT : compl₂EDSAux_FLT b c d (-1) = 0 := by simp [compl₂EDSAux_FLT]
@[simp] lemma compl₂EDSAux_two_FLT : compl₂EDSAux_FLT b c d 2 = 0 := by simp [compl₂EDSAux_FLT]
@[simp] lemma compl₂EDSAux_neg_two_FLT : compl₂EDSAux_FLT b c d (-2) = -d := by simp [compl₂EDSAux_FLT]

lemma compl₂EDSAux_mul_b_FLT :
    compl₂EDSAux_FLT b c d m * b = normEDS b c d (m - 2) * normEDS b c d (m + 1) ^ 2 := by
  simp_rw [compl₂EDSAux_FLT, normEDS, Int.even_add, Int.even_sub, Int.not_even_one, even_two,
    iff_false, iff_true]; split_ifs <;> ring

def compl₂EDS_FLT : R :=
  letI p := preNormEDS (b ^ 4) c d
  (p (m - 1) ^ 2 * p (m + 2) - p (m - 2) * p (m + 1) ^ 2) * if Even m then 1 else b

lemma compl₂EDSAux_neg_FLT : compl₂EDSAux_FLT b c d (-m) = -compl₂EDS_FLT b c d m - compl₂EDSAux_FLT b c d m := by
  simp_rw [compl₂EDSAux_FLT, compl₂EDS_FLT, neg_sub_left, neg_add_eq_sub, ← neg_sub m,
    preNormEDS_neg, even_neg]; ring_nf

@[simp] lemma compl₂EDS_zero_FLT : compl₂EDS_FLT b c d 0 = 2 := by simp [compl₂EDS_FLT, one_add_one_eq_two]
@[simp] lemma compl₂EDS_one_FLT : compl₂EDS_FLT b c d 1 = b := by simp [compl₂EDS_FLT]
@[simp] lemma compl₂EDS_two_FLT : compl₂EDS_FLT b c d 2 = d := by simp [compl₂EDS_FLT]

@[simp] lemma compl₂EDS_neg_FLT : compl₂EDS_FLT b c d (-m) = compl₂EDS_FLT b c d m := by
  simp_rw [compl₂EDS_FLT, neg_sub_left, neg_add_eq_sub, ← neg_sub m, preNormEDS_neg, even_neg]; ring_nf

lemma normEDS_mul_compl₂EDS_FLT :
    normEDS b c d m * compl₂EDS_FLT b c d m = normEDS b c d (2 * m) := by
  rw [show compl₂EDS_FLT b c d m = complEDS₂ b c d m from rfl]
  exact normEDS_mul_complEDS₂ b c d m

lemma normEDS_dvd_two_mul_FLT : normEDS b c d m ∣ normEDS b c d (2 * m) :=
  ⟨_, (normEDS_mul_compl₂EDS_FLT b c d m).symm⟩

lemma compl₂EDS_mul_b_FLT : letI W := normEDS b c d
    compl₂EDS_FLT b c d m * b = W (m - 1) ^ 2 * W (m + 2) - W (m - 2) * W (m + 1) ^ 2 := by
  rw [show compl₂EDS_FLT b c d m = complEDS₂ b c d m from rfl]
  exact complEDS₂_mul_b b c d m

lemma normEDS_six_eq_mul_FLT : normEDS b c d 6 = (normEDS b c d 5 - d ^ 2) * b * c := by
  rw [show (6 : ℤ) = 2 * 3 by rfl, ← normEDS_mul_compl₂EDS_FLT, compl₂EDS_FLT, if_neg (by decide)]
  simp_rw [Int.reduceAdd, Int.reduceSub, normEDS_three, normEDS]
  rw [preNormEDS_one, preNormEDS_two, preNormEDS_four, if_neg (by decide)]
  ring

namespace EllSequenceFLT

variable (W₁ compl₂ : ℤ → R) (m : ℤ)

def compl' : ℕ → R
  | 0 => 0
  | 1 => 1
  | (n + 2) => letI k := n / 2 + 1
    have : k < n + 2 := by omega
    if hn : Even n
      then compl₂ ((k : ℤ) * m) * compl' k
      else
        have : k + 1 < n + 2 := by
          obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hn; omega
        W₁ (((k : ℤ) + 1) * m + 1) * W₁ (((k : ℤ) + 1) * m - 1) * compl' k ^ 2
      - W₁ ((k : ℤ) * m + 1) * W₁ ((k : ℤ) * m - 1) * compl' (k + 1) ^ 2

def compl (n : ℤ) : R := (n.sign : ℤ) * compl' W₁ compl₂ m n.natAbs

lemma compl_ofNat (n : ℕ) : compl W₁ compl₂ m n = compl' W₁ compl₂ m n := by
  by_cases hn : n = 0
  · simp [hn, compl, compl']
  · simp [compl, Int.sign_natCast_of_ne_zero hn]

lemma compl_neg (n : ℤ) : compl W₁ compl₂ m (-n) = -compl W₁ compl₂ m n := by
  simp [compl]

def complEDS := compl (normEDS b c d) (compl₂EDS_FLT b c d) m

end EllSequenceFLT

end Complement

section Map

variable {b c d}

lemma map_compl₂EDS_FLT (n : ℤ) : f (compl₂EDS_FLT b c d n) = compl₂EDS_FLT (f b) (f c) (f d) n :=
  map_complEDS₂ (RingHomClass.toRingHom f) b c d n

lemma EllSequenceFLT.map_compl' (W₁ compl₂ : ℤ → R) (m : ℤ) (n : ℕ) :
    f (compl' W₁ compl₂ m n) = compl' (f ∘ W₁) (f ∘ compl₂) m n := by
  refine n.strong_induction_on fun n ih ↦ ?_
  obtain _|_|n := n
  iterate 2 simp [compl']
  rw [compl']; conv_rhs => rw [compl']
  split_ifs with hn
  · rw [map_mul, ih _ (by omega)]; rfl
  simp_rw [map_sub, map_mul, map_pow]
  rw [ih _ (by omega), ih]; · rfl
  have := (Nat.not_even_iff_odd.mp hn).pos
  omega

lemma EllSequenceFLT.map_compl (W₁ compl₂ : ℤ → R) (m n : ℤ) :
    f (compl W₁ compl₂ m n) = compl (f ∘ W₁) (f ∘ compl₂) m n := by
  simp [compl, map_compl']

private lemma map_normEDS_fl (n : ℤ) : f (normEDS b c d n) = normEDS (f b) (f c) (f d) n :=
  map_normEDS (RingHomClass.toRingHom f) b c d n

lemma EllSequenceFLT.map_complEDS (m n : ℤ) :
    f (EllSequenceFLT.complEDS b c d m n) = EllSequenceFLT.complEDS (f b) (f c) (f d) m n := by
  simp_rw [EllSequenceFLT.complEDS, EllSequenceFLT.map_compl, Function.comp_def, map_normEDS_fl,
    map_compl₂EDS_FLT]

lemma map_addMulSub_FLT (m n : ℤ) : f (addMulSub W m n) = addMulSub (f ∘ W) m n := by
  simp_rw [addMulSub, map_mul, Function.comp]

lemma map_rel₄_FLT (p q r s : ℤ) : f (rel₄ W p q r s) = rel₄ (f ∘ W) p q r s := by
  simp_rw [rel₄, map_add, map_sub, map_mul, map_addMulSub_FLT]

lemma map_net_FLT (p q r s : ℤ) : f (net W p q r s) = net (f ∘ W) p q r s := by
  simp_rw [net_eq_rel₄, map_rel₄_FLT]

lemma map_invarNum_FLT (s m : ℤ) : f (invarNum W s m) = invarNum (f ∘ W) s m := by
  simp only [invarNum, map_add, map_mul, map_pow, Function.comp]

lemma map_invarDenom_FLT (s m : ℤ) : f (invarDenom W s m) = invarDenom (f ∘ W) s m := by
  simp only [invarDenom, map_mul, Function.comp_apply]

inductive ParamFLT : Type | B : ParamFLT | C : ParamFLT | D : ParamFLT

open ParamFLT MvPolynomial

noncomputable def universalNormEDS_FLT : ℤ → MvPolynomial ParamFLT ℤ := normEDS (X B) (X C) (X D)

lemma normEDS_eq_aeval_FLT : normEDS b c d = (aeval (ParamFLT.rec b c d) <| universalNormEDS_FLT ·) := by
  simp_rw [universalNormEDS_FLT, map_normEDS_fl, aeval_X]

lemma compl₂EDS_eq_aeval_FLT :
    compl₂EDS_FLT b c d =
      (aeval (ParamFLT.rec b c d) <| compl₂EDS_FLT (X (R := ℤ) B) (X C) (X D) ·) := by
  simp_rw [map_compl₂EDS_FLT, aeval_X]

lemma complEDS_eq_aeval_FLT :
    EllSequenceFLT.complEDS b c d =
      (aeval (ParamFLT.rec b c d) <| EllSequenceFLT.complEDS (X (R := ℤ) B) (X C) (X D) · ·) := by
  simp_rw [EllSequenceFLT.map_complEDS, aeval_X]

end Map

end PortEllSequenceCore
