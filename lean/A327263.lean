import Lean

/-!
# Even entries in David Lovler's array A327263

Formal proof contributed by @sakura-s191 with Codex assistance.
Problem and conjectures: https://oeis.org/A327263
Third-row target: https://lefttosolve.com/p/oeis-a327263
-/
namespace A327263

def offset (a b : Nat) : Nat :=
  if a % 2 = 0 then (if b % 2 = 0 then 0 else a)
  else if b % 2 = 0 then b else a + b - 1

def U (i a b : Nat) : Nat := 2*i*(a/2)*(b/2) + offset a b

def Row (i x : Nat) : Prop :=
  1 < x ∧ ¬ ∃ a b, 1 < a ∧ 1 < b ∧ U i a b = x

/-- This is the divisor characterization used by Mathlib's Nat.prime_def. -/
def Prime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

private theorem scale (i a b : Nat) :
    2*i*a*b = 2*(i*(a*b)) := by ac_rfl

private theorem mixed (i a b : Nat) :
    2*i*a*b + 2*a = 2*(a*(i*b+1)) := by
  simp only [Nat.mul_add, Nat.mul_one]
  ac_rfl

private theorem even_even (i a b : Nat) :
    U i (2*a) (2*b) = 2*(i*(a*b)) := by
  simp only [U, offset, show (2*a)%2 = 0 by omega,
    show (2*b)%2 = 0 by omega, if_pos rfl, Nat.add_zero,
    show 2*a/2 = a by omega, show 2*b/2 = b by omega]
  exact scale i a b

private theorem even_odd (i a b : Nat) :
    U i (2*a) (2*b+1) = 2*(a*(i*b+1)) := by
  simp only [U, offset, show (2*a)%2 = 0 by omega,
    show (2*b+1)%2 ≠ 0 by omega, if_pos rfl, if_false,
    show 2*a/2 = a by omega, show (2*b+1)/2 = b by omega]
  exact mixed i a b

private theorem commute (i a b : Nat) : U i a b = U i b a := by
  have o : offset a b = offset b a := by
    unfold offset
    by_cases ha : a%2 = 0 <;> by_cases hb : b%2 = 0 <;>
      simp [ha, hb, Nat.add_comm]
  unfold U
  rw [o]
  ac_rfl

/-- The even values of the table arise from an even-even or an even-odd pair. -/
theorem even_row_iff {i m : Nat} (_hi : 1 ≤ i) (hm : 0 < m) :
    Row i (2*m) ↔ ¬ i ∣ m ∧ ∀ b, 0 < b → ¬ (i*b+1) ∣ m := by
  constructor
  · intro h
    constructor
    · rintro ⟨t, ht⟩
      have pos : 0 < t := by cases t <;> simp_all
      apply h.2
      exact ⟨2, 2*t, by decide, by omega, by simpa [ht] using even_even i 1 t⟩
    · intro b hb
      rintro ⟨a, ha⟩
      have pos : 0 < a := by cases a <;> simp_all
      apply h.2
      exact ⟨2*a, 2*b+1, by omega, by omega, by simpa [ha, Nat.mul_comm] using even_odd i a b⟩
  · rintro ⟨hn, hd⟩
    refine ⟨by omega, ?_⟩
    rintro ⟨a, b, ha, hb, h⟩
    let u := a/2
    let v := b/2
    have hu : 0 < u := by dsimp [u]; omega
    have hv : 0 < v := by dsimp [v]; omega
    have pa : a = 2*u ∨ a = 2*u+1 := by dsimp [u]; omega
    have pb : b = 2*v ∨ b = 2*v+1 := by dsimp [v]; omega
    rcases pa with ea|ea <;> rcases pb with eb|eb <;> rw [ea, eb] at h
    · rw [even_even] at h
      exact hn ⟨u*v, by omega⟩
    · rw [even_odd] at h
      exact hd v hv ⟨u, by rw [Nat.mul_comm]; omega⟩
    · rw [commute, even_odd] at h
      exact hd u hu ⟨v, by rw [Nat.mul_comm]; omega⟩
    · simp only [U, offset, show (2*u+1)%2 ≠ 0 by omega,
        show (2*v+1)%2 ≠ 0 by omega, if_false, scale] at h
      omega

private theorem three_residue {m : Nat} (hm : 1 < m) (h : Row 3 (2*m)) :
    m % 3 = 2 := by
  obtain ⟨hn, hd⟩ := (even_row_iff (by decide) (by omega)).mp h
  have _nz : m % 3 ≠ 0 := fun e => hn ((Nat.dvd_iff_mod_eq_zero 3 m).mpr e)
  by_cases e : m % 3 = 1
  · have em : 3*(m/3)+1 = m := by omega
    exact False.elim (hd (m/3) (by omega) (by rw [em]; exact Nat.dvd_refl m))
  · omega

theorem row_three {m : Nat} (hm : 1 < m) :
    Row 3 (2*m) ↔ Prime m ∧ m%3 = 2 := by
  constructor
  · intro h
    have rem := three_residue hm h
    have avoid := ((even_row_iff (by decide) (by omega)).mp h).2
    have noOne (d : Nat) (hd : 1 < d) (dv : d ∣ m) : d%3 ≠ 1 := by
      intro e
      have eq : 3*(d/3)+1 = d := by omega
      apply avoid (d/3) (by omega)
      rwa [eq]
    refine ⟨⟨hm, ?_⟩, rem⟩
    intro d dv
    obtain ⟨k, hk⟩ := dv
    by_cases d1 : d = 1
    · exact Or.inl d1
    by_cases k1 : k = 1
    · exact Or.inr (by simpa [k1] using hk.symm)
    have dp : 1 < d := by cases d <;> simp_all <;> omega
    have kp : 1 < k := by cases k <;> simp_all <;> omega
    have rd := noOne d dp ⟨k, hk⟩
    have rk := noOne k kp ⟨d, hk.trans (Nat.mul_comm _ _)⟩
    have prod := rem
    rw [hk, Nat.mul_mod] at prod
    have ed : d%3 = 0 ∨ d%3 = 2 := by omega
    have ek : k%3 = 0 ∨ k%3 = 2 := by omega
    rcases ed with ed|ed <;> rcases ek with ek|ek <;> simp [ed, ek] at prod
  · rintro ⟨hp, rem⟩
    apply (even_row_iff (by decide) (by omega)).mpr
    constructor
    · intro h
      have := (Nat.dvd_iff_mod_eq_zero 3 m).mp h
      omega
    · intro b hb hd
      rcases hp.2 _ hd with h|h <;> omega

private theorem primeTwo : Prime 2 := by
  refine ⟨by decide, fun d dvd => ?_⟩
  have le := Nat.le_of_dvd (by decide : 0 < 2) dvd
  have nz : d ≠ 0 := by intro e; simp [e] at dvd
  omega

private theorem even_prime {p : Nat} (h : Prime p) (e : p%2 = 0) : p = 2 := by
  rcases h.2 2 ((Nat.dvd_iff_mod_eq_zero 2 p).mpr e) with t|t <;> omega

/-- The exact arithmetic conclusion asked for in the site's third-row problem. -/
theorem row_three_semiprimes (x : Nat) (hx : 2 < x) (he : x%2 = 0) :
    Row 3 x ↔ x%6 = 4 ∧ ∃ p q, Prime p ∧ Prime q ∧ x = p*q := by
  let m := x/2
  have ex : x = 2*m := by dsimp [m]; omega
  have hm : 1 < m := by omega
  rw [ex, row_three hm]
  constructor
  · rintro ⟨hp, rem⟩
    exact ⟨by omega, 2, m, primeTwo, hp, rfl⟩
  · rintro ⟨rem, p, q, hp, hq, prod⟩
    refine ⟨?_, by omega⟩
    have par : p%2 = 0 ∨ q%2 = 0 := by
      have e : (p*q)%2 = 0 := by rw [← prod]; omega
      rw [Nat.mul_mod] at e
      by_cases h : p%2 = 0
      · exact Or.inl h
      · have hp' : p%2 = 1 := by omega
        simp [hp'] at e
        exact Or.inr e
    rcases par with ep|eq
    · rw [even_prime hp ep] at prod
      exact (show m = q by omega) ▸ hq
    · rw [even_prime hq eq, Nat.mul_comm] at prod
      exact (show m = p by omega) ▸ hp

/-- Any product with residue different from one has a prime factor with that property. -/
private theorem exceptional_factor {i : Nat} (hi : 2 ≤ i) (n : Nat)
    (hn : 1 < n) (hr : n%i ≠ 1) : ∃ p, Prime p ∧ p ∣ n ∧ p%i ≠ 1 := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases hp : Prime n
    · exact ⟨n, hp, Nat.dvd_refl _, hr⟩
    have split : ¬ ∀ d, d ∣ n → d = 1 ∨ d = n := fun h => hp ⟨hn, h⟩
    obtain ⟨d, bad⟩ := Classical.not_forall.mp split
    have dvd : d ∣ n := Classical.byContradiction (fun h => bad (fun h' => False.elim (h h')))
    have d1 : d ≠ 1 := fun e => bad (fun _ => Or.inl e)
    have dn : d ≠ n := fun e => bad (fun _ => Or.inr e)
    have dn' := Nat.le_of_dvd (by omega : 0 < n) dvd
    obtain ⟨k, e⟩ := dvd
    have dp : 1 < d := by cases d <;> simp_all <;> omega
    have kp : 1 < k := by
      cases k with
      | zero => simp at e; omega
      | succ k => cases k with
        | zero => simp at e; omega
        | succ k => omega
    have kd : k ∣ n := ⟨d, e.trans (Nat.mul_comm _ _)⟩
    by_cases rd : d%i = 1
    · have rk : k%i ≠ 1 := by
        intro h
        apply hr
        rw [e, Nat.mul_mod, rd, h, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
      have lt : k < d*k := by
        simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right dp (by omega : 0 < k)
      obtain ⟨p, pp, pd, rp⟩ := ih k (by omega) kp rk
      exact ⟨p, pp, Nat.dvd_trans pd kd, rp⟩
    · obtain ⟨p, pp, pd, rp⟩ := ih d (by omega) dp rd
      exact ⟨p, pp, Nat.dvd_trans pd ⟨k, e⟩, rp⟩

private def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

private theorem fact_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

private theorem dvd_fact {d : Nat} (hd : 0 < d) (n : Nat) (hle : d ≤ n) :
    d ∣ factorial n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : d = n+1
    · rw [h]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

/-- For every bound B, find a larger even entry in every row i ≥ 3. -/
theorem unbounded_even_entries (i B : Nat) (hi : 3 ≤ i) :
    ∃ p, B < p ∧ Prime p ∧ Row i (2*p) := by
  let F := factorial (B+i)
  let n := i*F-1
  have fpos : 0 < F := fact_pos _
  have big : i ≤ i*F := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left i (show 1 ≤ F by omega)
  have en : n+1 = i*F := by dsimp [n]; omega
  have rn : n%i ≠ 1 := by
    intro er
    have z : (n+1)%i = 0 := by rw [en, Nat.mul_mod_right]
    rw [Nat.add_mod, er, Nat.mod_eq_of_lt (by omega : 1 < i)] at z
    have two : (1+1)%i = 2 := Nat.mod_eq_of_lt (by omega)
    omega
  obtain ⟨p, pp, pd, rp⟩ := exceptional_factor (by omega : 2 ≤ i) n (by omega) rn
  have pLarge : B+i < p := by
    apply Classical.byContradiction
    intro h
    have pf := dvd_fact (d := p) (by have := pp.1; omega) (B+i) (by omega)
    have pall : p ∣ n+1 := en ▸ Nat.dvd_trans pf (Nat.dvd_mul_left F i)
    have one := Nat.dvd_one.mp ((Nat.dvd_add_iff_right pd).mpr pall)
    have := pp.1
    omega
  refine ⟨p, by omega, pp, (even_row_iff (by omega) (by omega)).mpr ⟨?_, ?_⟩⟩
  · intro div
    rcases pp.2 _ div with h|h <;> omega
  · intro b hb div
    rcases pp.2 _ div with h|h
    · have ge : i ≤ i*b := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left i (show 1 ≤ b by omega)
      omega
    · apply rp
      rw [← h, Nat.add_mod, Nat.mul_mod_right]
      simp [Nat.mod_eq_of_lt (show 1 < i by omega)]

end A327263
