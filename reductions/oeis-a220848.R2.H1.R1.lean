import OMAReductions.R_oeis_a220848_R2
import Mathlib.Tactic

namespace OMA.R_oeis_a220848_R2_H1_R1

open OMA.S_oeis_a220848

-- The cases up to seven divisors reduce to primes, prime powers, and
-- products of two distinct primes.
def H1 : Prop :=
  ∀ m : ℕ, 1024 < m → m.divisors.card ≤ 7 →
    let A := a m
    let p := Nat.nthRoot 3 A
    m < p ^ 2 → p.Prime → A ≠ 1 + p + p ^ 3

-- The remaining cases have at least eight divisors. A collision with
-- an odd prime cube root also fixes the value modulo 32.
def H2 : Prop :=
  ∀ m : ℕ, 1024 < m → 8 ≤ m.divisors.card →
    let A := a m
    let p := Nat.nthRoot 3 A
    m < p ^ 2 → p.Prime → (A % 32 = 3 ∨ A % 32 = 31) → A ≠ 1 + p + p ^ 3

lemma oddCubicResidue (p : ℕ) (hp : p % 2 = 1) :
    (1 + p + p ^ 3) % 32 = 3 ∨ (1 + p + p ^ 3) % 32 = 31 := by
  have hmod : p ≡ p % 32 [MOD 32] := (Nat.mod_modEq p 32).symm
  have hparity : p % 2 = (p % 32) % 2 :=
    Nat.ModEq.of_dvd (by decide : 2 ∣ 32) hmod
  have hone : 1 ≡ 1 [MOD 32] := rfl
  have hformula : (1 + p + p ^ 3) % 32 =
      (1 + p % 32 + (p % 32) ^ 3) % 32 :=
    (hone.add hmod).add (Nat.ModEq.pow 3 hmod)
  have table : ∀ r : Fin 32, r.val % 2 = 1 →
      (1 + r.val + r.val ^ 3) % 32 = 3 ∨
      (1 + r.val + r.val ^ 3) % 32 = 31 := by
    decide
  rw [hformula]
  exact table ⟨p % 32, Nat.mod_lt p (by decide)⟩ (hparity.symm.trans hp)

theorem main : H1 → H2 → OMA.R_oeis_a220848_R2.H1 := by
  intro fewDivisors manyDivisors m hm
  by_cases hcard : m.divisors.card ≤ 7
  · exact fewDivisors m hm hcard
  · have hcard' : 8 ≤ m.divisors.card := by omega
    let A := a m
    let p := Nat.nthRoot 3 A
    change m < p ^ 2 → p.Prime → A ≠ 1 + p + p ^ 3
    intro hSize hPrime hEquation
    have hNotTwo : p ≠ 2 := by
      intro hTwo
      norm_num [hTwo] at hSize
      omega
    have hOdd := hPrime.eq_two_or_odd.resolve_left hNotTwo
    have hResidue := oddCubicResidue p hOdd
    rw [← hEquation] at hResidue
    exact manyDivisors m hm hcard' hSize hPrime hResidue hEquation

end OMA.R_oeis_a220848_R2_H1_R1
