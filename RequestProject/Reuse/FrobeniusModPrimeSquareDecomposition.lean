import Mathlib.Algebra.CharP.Quotient
import Mathlib.Algebra.CharP.Lemmas

namespace VasiuICM

theorem frobenius_mod_prime_of_square_decomposition (p : ℕ) [Fact p.Prime]
    (B : Type*) [CommRing B] (σ : B →+* B) (a b : B)
    (ha : σ a-a^p ∈ Ideal.span {(p:B)})
    (hb : σ b ∈ Ideal.span {(p:B)}) (hb2 : b^2 ∈ Ideal.span {(p:B)}) :
    σ (a+b)-(a+b)^p ∈ Ideal.span {(p:B)} := by
  let J : Ideal B := Ideal.span {(p:B)}
  by_cases hp : IsUnit (p:B)
  · have ht : J=⊤ := Ideal.span_singleton_eq_top.mpr hp
    change _ ∈ J
    rw [ht]
    trivial
  let q := Ideal.Quotient.mk J
  letI : CharP (B ⧸ J) p := CharP.quotient B p hp
  have hqa : q (σ a) = (q a)^p := by
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    change q (σ a-a^p)=0 at he
    rwa [map_sub,map_pow,sub_eq_zero] at he
  have hqb : q (σ b)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
  have hqb2 : (q b)^2=0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hb2
  have hqbp : (q b)^p=0 := by
    have he : p=2+(p-2) := by have := (Fact.out : p.Prime).two_le; omega
    calc (q b)^p = (q b)^(2+(p-2)) := congrArg (fun n : ℕ => (q b)^n) he
         _ = 0 := by rw [pow_add,hqb2,zero_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (σ (a+b)-(a+b)^p)=0
  rw [map_sub,map_add,map_add,map_pow,map_add,add_pow_char,hqa,hqb,hqbp]
  ring

end VasiuICM
