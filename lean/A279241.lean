import Lean

/-!
# The prime run in OEIS A279241

Source: https://lefttosolve.com/p/oeis-a279241
OEIS entry by Charles Kusniec: https://oeis.org/A279241
Checked with Lean 4.8.0, using its bundled libraries.
The polynomial has prime absolute value on the forty consecutive integers
from -20 through 19. The two adjacent values have explicit factorizations.
-/

namespace A279241

def f (n : Int) : Int := 4 * n ^ 2 + 2 * n + 41

/-- A natural number is prime if it is at least two and its only
    natural divisor strictly below itself is one. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d < p → d ∣ p → d = 1

/-- Substituting `m = 2n` gives Euler's polynomial. -/
theorem euler_substitution (n m : Int) (h : 2 * n = m) :
    f n = m ^ 2 + m + 41 := by
  subst m
  have square (x : Int) : x ^ 2 = x * x := by
    change (1 * x) * x = x * x
    rw [Int.one_mul]
  simp only [f, square, show (4 : Int) = 2 * 2 from rfl]
  ac_rfl

/-- For a number below 41², any nontrivial factorization has a factor below 41. -/
private theorem prime_of_trial_division {p : Nat} (lower : 2 ≤ p) (upper : p < 41 * 41)
    (trial : ∀ d : Fin 41, 2 ≤ d.val → p % d.val ≠ 0) : IsPrime p := by
  have large (d : Nat) (hd : 2 ≤ d) (divides : d ∣ p) : 41 ≤ d := by
    by_cases small : d < 41
    · exact False.elim (trial ⟨d, small⟩ hd ((Nat.dvd_iff_mod_eq_zero d p).mp divides))
    · omega
  refine ⟨lower, ?_⟩
  intro d hlt divides
  obtain ⟨k, hk⟩ := divides
  have dpos : d ≠ 0 := by
    intro hz
    simp [hz] at hk
    omega
  have kbig : 2 ≤ k := by
    cases k with
    | zero => simp at hk; omega
    | succ k => cases k with
      | zero => simp at hk; omega
      | succ k => omega
  by_cases hd : 2 ≤ d
  · have hd' := large d hd ⟨k, hk⟩
    have hk' := large k kbig ⟨d, hk.trans (Nat.mul_comm d k)⟩
    have limit := Nat.mul_le_mul hd' hk'
    omega
  · omega

/-- The index 0 represents -20 and the index 39 represents 19. -/
private def value (i : Fin 40) : Nat := (f ((i.val : Int) - 20)).natAbs

private theorem trial_table : ∀ i : Fin 40, 2 ≤ value i ∧ value i < 41 * 41 ∧
    ∀ d : Fin 41, 2 ≤ d.val → value i % d.val ≠ 0 := by
  decide

theorem prime_on_interval (n : Int) (lo : -20 ≤ n) (hi : n ≤ 19) :
    IsPrime (f n).natAbs := by
  have cast_eq := Int.toNat_of_nonneg (show 0 ≤ n + 20 by omega)
  let i : Fin 40 := ⟨(n + 20).toNat, by omega⟩
  have index_eq : (i.val : Int) - 20 = n := by dsimp [i]; omega
  obtain ⟨lower, upper, trial⟩ := trial_table i
  have hp : IsPrime (value i) := prime_of_trial_division lower upper trial
  simpa only [value, index_eq] using hp

theorem boundary_factors :
    f (-21) = 41 * 43 ∧ f 20 = 41 * 41 := by
  decide

/-- The prime run cannot be extended by one integer in either direction. -/
theorem composite_neighbors :
    ¬ IsPrime (f (-21)).natAbs ∧ ¬ IsPrime (f 20).natAbs := by
  constructor <;> intro h
  · exact (by decide : (41 : Nat) ≠ 1) (h.2 41 (by decide) (by decide))
  · exact (by decide : (41 : Nat) ≠ 1) (h.2 41 (by decide) (by decide))

end A279241
