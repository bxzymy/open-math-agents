import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7

/-!
For the repeated odd part 19^k · 181^h, an odd prime outside the core occurs
at most once on the right of the unitary divisor sum equation. Each such prime
forced onto the right contributes its successor on the left.

For each of k and h, either 256 divides the exponent, or it is 2 modulo 4
with no odd prime factor below 23. Combined with the parent exclusion of
(2, 2), this rules out the whole square 2 ≤ k,h ≤ 45 for unitary perfect numbers.
The two hypotheses retain the finiteness question for the remaining families.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1

open Finset

private theorem odd_multiple_factor {z d h : ℕ} (residue : h % (2 * d) = d) :
    z ^ d + 1 ∣ z ^ h + 1 := by
  have exponent : d * (2 * (h / (2 * d)) + 1) = h := calc
    _ = d + (2 * d) * (h / (2 * d)) := by ring
    _ = h := by simpa only [residue] using Nat.mod_add_div h (2 * d)
  have odd : Odd (2 * (h / (2 * d)) + 1) := ⟨_, rfl⟩
  simpa only [one_pow, ← pow_mul, exponent] using
    odd.nat_add_dvd_pow_add_pow (z ^ d) 1

private theorem component_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p ≠ q)
    (a j e : ℕ) (he : 0 < e) :
    let b := 2^a * (q^j * p^e)
    p^e + 1 ∣ ∏ r ∈ b.primeFactors, (1 + r^b.factorization r) := by
  let b := 2^a * (q^j * p^e)
  have bn : b ≠ 0 := by dsimp [b]; positivity [hp.pos, hq.pos]
  have mem : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, ((dvd_pow_self p he.ne').mul_left (q^j)).mul_left (2^a), bn⟩
  have val : b.factorization p = e := by
    dsimp only [b]
    rw [Nat.factorization_mul (by positivity) (by positivity [hp.pos, hq.pos]),
      Nat.factorization_mul (by positivity [hq.pos]) (by positivity [hp.pos]),
      Nat.prime_two.factorization_pow, hq.factorization_pow, hp.factorization_pow]
    simp [hp2, hpq]
  simpa only [val, Nat.add_comm 1 (p ^ e)] using
    Finset.dvd_prod_of_mem (fun r : ℕ => 1 + r ^ b.factorization r) mem

/-- The product of distinct simple primes has only one copy of any prime
coprime to the fixed coefficient. -/
private theorem simple_multiplicity {S : Finset ℕ} {u v r : ℕ}
    (primes : ∀ p ∈ S, Nat.Prime p) (hr : r.Prime) (cop : r.Coprime v)
    (balance : u * (∏ p ∈ S, (1 + p)) = v * ∏ p ∈ S, p) :
    (r ∣ u * (∏ p ∈ S, (1 + p)) → r ∈ S) ∧
    ¬ r * r ∣ u * (∏ p ∈ S, (1 + p)) := by
  rw [balance]
  constructor
  · intro hd
    obtain ⟨p, hp, hdiv⟩ := (hr.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp
      (cop.dvd_of_dvd_mul_left hd)
    rwa [(Nat.prime_dvd_prime_iff_eq hr (primes p hp)).mp hdiv]
  · intro hd
    have squarefree : Squarefree (∏ p ∈ S, p) :=
      Finset.squarefree_prod_of_pairwise_isCoprime
        (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.mp
          ((Nat.coprime_primes (primes p hp) (primes q hq)).mpr ne))
        (fun p hp => (primes p hp).squarefree)
    exact (Nat.squarefree_iff_prime_squarefree.mp squarefree r hr)
      (by simpa only [pow_two] using (cop.mul_left cop).dvd_of_dvd_mul_left hd)


private theorem capacity {a k h u : ℕ} {S : Finset ℕ}
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : u * (∏ p ∈ S, (1 + p)) = (2 * (2^a * (19^k * 181^h))) * ∏ p ∈ S, p)
    (r : ℕ) (hr : r.Prime) (hc : r.Coprime (2 * (19 * 181))) :
    (r ∣ u * (∏ p ∈ S, (1 + p)) → r ∈ S) ∧ ¬ r * r ∣ u * (∏ p ∈ S, (1 + p)) := by
  obtain ⟨h2, hrest⟩ := Nat.coprime_mul_iff_right.mp hc
  obtain ⟨h19, h181⟩ := Nat.coprime_mul_iff_right.mp hrest
  exact simple_multiplicity primes hr
    (h2.mul_right ((h2.pow_right a).mul_right ((h19.pow_right k).mul_right (h181.pow_right h))))
    balance

private theorem two_shifts {S : Finset ℕ} {p q r : ℕ} (hp : p ∈ S) (hq : q ∈ S)
    (hne : p ≠ q) (hdp : r ∣ 1 + p) (hdq : r ∣ 1 + q) :
    r * r ∣ ∏ s ∈ S, (1 + s) := by
  have sub : ({p, q} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rwa [Finset.mem_singleton.mp hx]
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun s : ℕ => 1 + s) sub
  rw [Finset.prod_pair hne] at both
  exact (mul_dvd_mul hdp hdq).trans both

private theorem prime_two_mod_three (n : ℕ) (hn : n % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => omega
  | one => omega
  | prime_mul p m hp ih =>
    by_cases h2 : p % 3 = 2
    · exact ⟨p, hp, dvd_mul_right p m, h2⟩
    · rw [Nat.mul_mod] at hn
      have hm : m % 3 = 2 := by
        rcases (show p % 3 = 0 ∨ p % 3 = 1 by omega) with h | h <;> rw [h] at hn <;> omega
      obtain ⟨q, hq, hd, hr⟩ := ih hm
      exact ⟨q, hq, hd.mul_left p, hr⟩

/-- An odd prime congruent to 2 modulo 3 cannot divide the unitary sum of the
odd core. The binary component would force a second copy of that prime or of 3. -/
private theorem odd_core_avoids_two_mod_three {a k h D : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : ((2^a + 1) * D) * (∏ p ∈ S, (1 + p)) =
      (2 * (2^a * (19^k * 181^h))) * ∏ p ∈ S, p)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q % 3 = 2) : ¬ q ∣ D := by
  let B := 2^a + 1
  let shifts := ∏ p ∈ S, (1 + p)
  have cap := capacity primes balance
  have outside {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p % 3 = 2) :
      p.Coprime (2 * (19 * 181)) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨(Nat.coprime_primes hp Nat.prime_two).mpr h2,
      (Nat.coprime_primes hp (by norm_num : Nat.Prime 19)).mpr (by omega),
      (Nat.coprime_primes hp (by norm_num : Nat.Prime 181)).mpr (by omega)⟩
  intro hd
  have cq := cap q hq (outside hq hq2 hq3)
  have memq : q ∈ S := cq.1 ((hd.mul_left B).mul_right shifts)
  have fromq : 3 ∣ 1 + q := by omega
  have no9 := (cap 3 Nat.prime_three (by decide)).2
  by_cases hB : 3 ∣ B
  · exact no9 (mul_dvd_mul (hB.mul_right D)
      (fromq.trans (Finset.dvd_prod_of_mem (fun s : ℕ => 1+s) memq)))
  have rem : B % 3 = 2 := by
    have h := Nat.prime_three.coprime_iff_not_dvd.mp ((by decide : Nat.Coprime 3 2).pow_right a)
    dsimp [B] at hB ⊢
    omega
  obtain ⟨p, hp, hpB, hp3⟩ := prime_two_mod_three B rem
  have hn2 : ¬ 2 ∣ B := by
    have := dvd_pow_self 2 ha.ne'
    dsimp [B]
    omega
  have pn2 : p ≠ 2 := fun he => hn2 (he ▸ hpB)
  by_cases eq : p = q
  · subst p
    exact cq.2 ((mul_dvd_mul hpB hd).mul_right shifts)
  · have memp : p ∈ S := (cap p hp (outside hp pn2 hp3)).1 ((hpB.mul_right D).mul_right shifts)
    exact no9 ((two_shifts memp memq eq (by omega : 3 ∣ 1+p) fromq).mul_left (B * D))

/-- With the repeated odd primes 19 and 181, the exponent of 19 must be even. -/
theorem even_exponent_nineteen {a k h : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hk : 0 < k) (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
                 (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) : Even k := by
  let c := 19^k * 181^h
  let D := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hc : Odd c := ((by decide : Odd 19).pow).mul ((by decide : Odd 181).pow)
  have eqn : ((2^a+1)*D)*(∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p := by
    rw [← Core19181.sigma_power_two_times ha hc (by dsimp [c]; positivity)]
    exact balance
  have no5 := odd_core_avoids_two_mod_three ha primes eqn (q := 5) (by norm_num) (by decide) (by decide)
  by_contra he
  have odd := Nat.not_even_iff_odd.mp he
  have five : 5 ∣ 19^k+1 := (show 5 ∣ 19+1 by decide).trans
    (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 19 1)
  have p19 : Nat.Prime 19 := by norm_num
  have p181 : Nat.Prime 181 := by norm_num
  have mem : 19 ∈ c.primeFactors := Nat.mem_primeFactors.mpr
    ⟨p19, (dvd_pow_self 19 hk.ne').mul_right _, by dsimp [c]; positivity⟩
  have val : c.factorization 19 = k := by
    dsimp [c]
    rw [Nat.factorization_mul (by positivity) (by positivity), p19.factorization_pow, p181.factorization_pow]
    simp
  have from19 := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^c.factorization p) mem
  rw [val, Nat.add_comm 1] at from19
  exact no5 (five.trans from19)

/-- Repeated squaring lets the kernel check the modular powers in a Lucas certificate. -/
private theorem binary_pow {M : Type*} [Monoid M] (n : ℕ) (a : M) : npowBinRec n a = a ^ n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem lucas_factors (p g : ℕ) (F : List (ℕ × ℕ))
    (primes : ∀ x ∈ F, Nat.Prime x.1)
    (certificate : (F.map (fun x => x.1 ^ x.2)).prod = p - 1 ∧
      npowBinRec (p - 1) (g : ZMod p) = 1 ∧
      ∀ x ∈ F, npowBinRec ((p - 1) / x.1) (g : ZMod p) ≠ 1) : p.Prime := by
  simp only [binary_pow] at certificate
  obtain ⟨factors, full, smaller⟩ := certificate
  apply lucas_primality p (g : ZMod p) full
  intro q hq hdiv
  rw [← factors] at hdiv
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  rw [(Nat.prime_dvd_prime_iff_eq hq (primes x hx)).mp (hq.dvd_of_dvd_pow hqy)]
  exact smaller x hx

set_option maxRecDepth 16000 in
private theorem prime_nineteen_ten : Nat.Prime 16936647121 := by
  apply lucas_factors _ 29
    [(2, 4), (3, 2), (5, 1), (17, 1), (19, 2), (3833, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_ten : Nat.Prime 1151901497068423921 := by
  apply lucas_factors _ 22
    [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (181, 2), (1777, 1), (301993, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_4320863 : Nat.Prime 4320863 := by
  apply lucas_factors _ 5
    [(2, 1), (7, 1), (13, 1), (23741, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_fourteen : Nat.Prime 241968329 := by
  apply lucas_factors _ 3
    [(2, 3), (7, 1), (4320863, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime_4320863, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_3224731 : Nat.Prime 3224731 := by
  apply lucas_factors _ 3
    [(2, 1), (3, 1), (5, 1), (17, 1), (6323, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_19622651 : Nat.Prime 19622651 := by
  apply lucas_factors _ 2
    [(2, 1), (5, 2), (601, 1), (653, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_twenty_two : Nat.Prime 1424158220830849771382034107343816085949323801 := by
  apply lucas_factors _ 34
    [(2, 3), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (181, 2), (331, 1), (3224731, 1),
     (19622651, 1), (1151901497068423921, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, prime_3224731, prime_19622651, prime_ten, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_762597588331 : Nat.Prime 762597588331 := by
  apply lucas_factors _ 2
    [(2, 1), (3, 2), (5, 1), (9479, 1), (893903, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_7625975883311 : Nat.Prime 7625975883311 := by
  apply lucas_factors _ 7
    [(2, 1), (5, 1), (762597588331, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime_762597588331, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_244031228265953 : Nat.Prime 244031228265953 := by
  apply lucas_factors _ 3
    [(2, 5), (7625975883311, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_7625975883311, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_171319649 : Nat.Prime 171319649 := by
  apply lucas_factors _ 3
    [(2, 5), (41, 1), (130579, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_342639299 : Nat.Prime 342639299 := by
  apply lucas_factors _ 2
    [(2, 1), (171319649, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_171319649, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_444761719529931169 : Nat.Prime 444761719529931169 := by
  apply lucas_factors _ 13
    [(2, 5), (3, 1), (37, 1), (365441, 1), (342639299, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_342639299, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_thirty_two : Nat.Prime 880408851326393660961478282810001260853002699219905164898770393898598081 := by
  apply lucas_factors _ 29
    [(2, 6), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (1777, 1), (2801, 1), (4289, 1),
     (6113, 1), (16381, 1), (22817, 1), (123601, 1), (301993, 1), (244031228265953, 1),
     (444761719529931169, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, prime_244031228265953, prime_444761719529931169, by simp⟩
  · decide +kernel

private theorem lift_two {h d : ℕ} (div : d ∣ h) (avoid : h % (2*d) ≠ d) : 2*d ∣ h := by
  obtain ⟨t, rfl⟩ := div
  rw [Nat.mul_comm 2 d, Nat.mul_mod_mul_left] at avoid
  have even : t % 2 = 0 := by
    by_contra hn
    have one : t % 2 = 1 := by omega
    simp [one] at avoid
  obtain ⟨s, hs⟩ := Nat.dvd_of_mod_eq_zero even
  exact ⟨s, by rw [hs]; ring⟩

private theorem twice_odd_residue {h p : ℕ} (low : h % 4 = 2) (odd : Odd p) (div : p ∣ h) :
    h % (4*p) = 2*p := by
  obtain ⟨t, rfl⟩ := div
  have r : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨v, hv⟩ := odd; omega
  rw [Nat.mul_mod] at low
  have ht : t % 4 = 2 := by rcases r with r | r <;> rw [r] at low <;> omega
  rw [Nat.mul_comm 4 p, Nat.mul_mod_mul_left, ht, Nat.mul_comm]

/-- The two odd core primes have the same surviving exponent classes. In each
case the explicit prime divisors and their successors give the obstruction. -/
private theorem component_classes {a k h z e u : ℕ} {S : Finset ℕ}
    (base : z = 19 ∨ z = 181) (even : 2 ∣ e) (source : z^e + 1 ∣ u)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : u * (∏ p ∈ S, (1+p)) = (2*(2^a*(19^k*181^h))) * ∏ p ∈ S, p) :
    (e % 4 = 2 ∧ Nat.Coprime 4849845 e) ∨ 256 ∣ e := by
  let shifts := ∏ p ∈ S, (1 + p)
  have seed {p d : ℕ} (residue : e % (2*d) = d) (hp : p ∣ z ^ d + 1) : p ∣ u :=
    hp.trans ((odd_multiple_factor residue).trans source)
  have cap := capacity primes balance
  have shift {p : ℕ} (hp : p ∈ S) : 1 + p ∣ shifts :=
    Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q) hp
  have force {p : ℕ} (hp : p.Prime) (hc : p.Coprime (2 * (19 * 181))) (hd : p ∣ u) : p ∈ S :=
    (cap p hp hc).1 (hd.mul_right shifts)
  have follow {p q : ℕ} (hp : p.Prime) (hc : p.Coprime (2 * (19 * 181)))
      (hq : q ∈ S) (hd : p ∣ 1 + q) : p ∈ S :=
    (cap p hp hc).1 ((hd.trans (shift hq)).mul_left u)
  have no_square {r p : ℕ} (hr : r.Prime) (hc : r.Coprime (2 * (19 * 181)))
      (hp : p ∈ S) (hd : r * r ∣ 1 + p) : False :=
    (cap r hr hc).2 ((hd.trans (shift hp)).mul_left u)
  have no_pair {r p q : ℕ} (hr : r.Prime) (hc : r.Coprime (2 * (19 * 181)))
      (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) (hdp : r ∣ 1+p) (hdq : r ∣ 1+q) : False :=
    (cap r hr hc).2 ((two_shifts hp hq hne hdp hdq).mul_left u)

  by_cases low : e % 4 = 2
  · left
    refine ⟨low, ?_⟩
    have avoid (p : ℕ) (hp : p.Prime) (odd : Odd p) (ban : e % (4*p) ≠ 2*p) : p.Coprime e :=
      hp.coprime_iff_not_dvd.mpr (fun div => ban (twice_odd_residue low odd div))
    have excl3 : e % 12 ≠ 6 := by
      intro res
      rcases base with rfl | rfl
      · have twice : 13*13 ∣ u := seed (d := 6) res (by decide)
        exact (cap 13 (by norm_num) (by decide)).2 (twice.mul_right shifts)
      · have p : 241 ∈ S := force (by norm_num) (by decide) (seed (d := 6) res (by decide))
        exact no_square (r := 11) (by norm_num) (by decide) p (by decide)
    have excl5 : e % 20 ≠ 10 := by
      intro res
      rcases base with rfl | rfl
      · have p := force prime_nineteen_ten (by decide) (seed (d := 10) res (by decide))
        have q : 1096507 ∈ S := follow (by norm_num) (by decide) p (by decide)
        have s : 39161 ∈ S := follow (by norm_num) (by decide) q (by decide)
        have t : 107 ∈ S := follow (by norm_num) (by decide) s (by decide)
        exact no_square (r := 3) (by norm_num) (by decide) t (by decide)
      · have p := force prime_ten (by decide) (seed (d := 10) res (by decide))
        have p271 : 271 ∈ S := follow (by norm_num) (by decide) p (by decide)
        have p17 : 17 ∈ S := follow (by norm_num) (by decide) p271 (by decide)
        exact no_square (r := 3) (by norm_num) (by decide) p17 (by decide)
    have excl7 : e % 28 ≠ 14 := by
      intro res
      rcases base with rfl | rfl
      · have p : 5237 ∈ S := force (by norm_num) (by decide) (seed (d := 14) res (by decide))
        exact no_square (r := 3) (by norm_num) (by decide) p (by decide)
      · have p := force prime_fourteen (by decide) (seed (d := 14) res (by decide))
        exact no_square (r := 3) (by norm_num) (by decide) p (by decide)
    have excl11 : e % 44 ≠ 22 := by
      intro res
      rcases base with rfl | rfl
      · have p : 774797 ∈ S := force (by norm_num) (by decide) (seed (d := 22) res (by decide))
        have q : 263 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_pair (r := 3) (by norm_num) (by decide) p q (by decide) (by decide) (by decide)
      · have p := force prime_twenty_two (by decide) (seed (d := 22) res (by decide))
        have q : 4337 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_square (r := 3) (by norm_num) (by decide) q (by decide)
    have excl13 : e % 52 ≠ 26 := by
      intro res
      have p : 53 ∈ S := force (by norm_num) (by decide) (seed (d := 26) res (by rcases base with rfl | rfl <;> decide))
      exact no_square (r := 3) (by norm_num) (by decide) p (by decide)
    have excl17 : e % 68 ≠ 34 := by
      intro res
      rcases base with rfl | rfl
      · have twice : 137*137 ∣ u := seed (d := 34) res (by decide)
        exact (cap 137 (by norm_num) (by decide)).2 (twice.mul_right shifts)
      · have p : 137 ∈ S := force (by norm_num) (by decide) (seed (d := 34) res (by decide))
        have q : 23 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_pair (r := 3) (by norm_num) (by decide) p q (by decide) (by decide) (by decide)
    have excl19 : e % 76 ≠ 38 := by
      intro res
      rcases base with rfl | rfl
      · have p : 1217 ∈ S := force (by norm_num) (by decide) (seed (d := 38) res (by decide))
        have q : 29 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_pair (r := 3) (by norm_num) (by decide) p q (by decide) (by decide) (by decide)
      · have p : 509429 ∈ S := force (by norm_num) (by decide) (seed (d := 38) res (by decide))
        have q : 5 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_pair (r := 3) (by norm_num) (by decide) p q (by decide) (by decide) (by decide)
    change (3*5*7*11*13*17*19).Coprime e
    exact ((((((avoid 3 (by norm_num) (by decide) excl3).mul_left
      (avoid 5 (by norm_num) (by decide) excl5)).mul_left
      (avoid 7 (by norm_num) (by decide) excl7)).mul_left
      (avoid 11 (by norm_num) (by decide) excl11)).mul_left
      (avoid 13 (by norm_num) (by decide) excl13)).mul_left
      (avoid 17 (by norm_num) (by decide) excl17)).mul_left
      (avoid 19 (by norm_num) (by decide) excl19)
  · right
    have d4 : 4 ∣ e := lift_two even low
    have d8 : 8 ∣ e := lift_two d4 (by
      intro res
      rcases base with rfl | rfl
      · have p : 17 ∈ S := force (by norm_num) (by decide) (seed (d := 4) res (by decide))
        exact no_square (r := 3) (by norm_num) (by decide) p (by decide)
      · have p : 1777 ∈ S := force (by norm_num) (by decide) (seed (d := 4) res (by decide))
        have q : 301993 ∈ S := force (by norm_num) (by decide) (seed (d := 4) res (by decide))
        exact no_pair (r := 7) (by norm_num) (by decide) p q (by decide) (by decide) (by decide))
    have d16 : 16 ∣ e := lift_two d8 (by
      intro res
      rcases base with rfl | rfl
      · have p : 563377 ∈ S := force (by norm_num) (by decide) (seed (d := 8) res (by decide))
        have q : 2789 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_square (r := 3) (by norm_num) (by decide) q (by decide)
      · have p : 17 ∈ S := force (by norm_num) (by decide) (seed (d := 8) res (by decide))
        exact no_square (r := 3) (by norm_num) (by decide) p (by decide))
    have d32 : 32 ∣ e := lift_two d16 (by
      intro res
      rcases base with rfl | rfl
      · have p : 97 ∈ S := force (by norm_num) (by decide) (seed (d := 16) res (by decide))
        exact no_square (r := 7) (by norm_num) (by decide) p (by decide)
      · have p : 6113 ∈ S := force (by norm_num) (by decide) (seed (d := 16) res (by decide))
        have q : 1019 ∈ S := follow (by norm_num) (by decide) p (by decide)
        have s : 17 ∈ S := follow (by norm_num) (by decide) q (by decide)
        exact no_square (r := 3) (by norm_num) (by decide) s (by decide))
    have d64 : 64 ∣ e := lift_two d32 (by
      intro res
      rcases base with rfl | rfl
      · have p : 151681 ∈ S := force (by norm_num) (by decide) (seed (d := 32) res (by decide))
        have q : 149 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_square (r := 5) (by norm_num) (by decide) q (by decide)
      · have p := force prime_thirty_two (by decide) (seed (d := 32) res (by decide))
        have q : 937 ∈ S := follow (by norm_num) (by decide) p (by decide)
        have s : 67 ∈ S := follow (by norm_num) (by decide) q (by decide)
        have t : 17 ∈ S := follow (by norm_num) (by decide) s (by decide)
        exact no_square (r := 3) (by norm_num) (by decide) t (by decide))
    have d128 : 128 ∣ e := lift_two d64 (by
      intro res
      rcases base with rfl | rfl
      · have p : 36097 ∈ S := force (by norm_num) (by decide) (seed (d := 64) res (by decide))
        have q : 18049 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_square (r := 5) (by norm_num) (by decide) q (by decide)
      · have p : 769 ∈ S := force (by norm_num) (by decide) (seed (d := 64) res (by decide))
        have q : 5 ∈ S := follow (by norm_num) (by decide) p (by decide)
        have s : 11 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_pair (r := 3) (by norm_num) (by decide) q s (by decide) (by decide) (by decide))
    exact lift_two d128 (by
      intro res
      have p : 257 ∈ S := force (by norm_num) (by decide) (seed (d := 128) res (by rcases base with rfl | rfl <;> decide))
      have q : 43 ∈ S := follow (by norm_num) (by decide) p (by decide)
      have s : 11 ∈ S := follow (by norm_num) (by decide) q (by decide)
      exact no_pair (r := 3) (by norm_num) (by decide) p s (by decide) (by decide) (by decide))


/-- Necessary exponents for the component 181, including exponents for which
one of the other two components is absent. -/
theorem allowed_h {a k h : ℕ} {S : Finset ℕ} (hh : 0 < h)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    (h % 4 = 2 ∧ Nat.Coprime 4849845 h) ∨ 256 ∣ h := by
  let b := 2^a * (19^k * 181^h)
  let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
  let shifts := ∏ p ∈ S, (1+p)
  have source : 181^h + 1 ∣ u := component_dvd (by norm_num) (by norm_num) (by decide) (by decide) a k h hh
  apply component_classes (Or.inr rfl) _ source primes balance
  by_contra hn
  have res : h % 2 = 1 := by omega
  have both : 181^1 + 1 ∣ u := (odd_multiple_factor (d := 1) res).trans source
  have d7 : 7 ∣ u := (by decide : 7 ∣ 181^1+1).trans both
  have d13 : 13 ∣ u := (by decide : 13 ∣ 181^1+1).trans both
  have cap := capacity primes balance
  have p13 := (cap 13 (by norm_num) (by decide)).1 (d13.mul_right shifts)
  have again : 7 ∣ shifts := (by decide : 7 ∣ 1+13).trans
    (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) p13)
  exact (cap 7 (by norm_num) (by decide)).2 (mul_dvd_mul d7 again)

/-- Necessary exponents for the component 19. The binary component is present. -/
theorem allowed_k {a k h : ℕ} {S : Finset ℕ} (ha : 0 < a) (hk : 0 < k)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    (k % 4 = 2 ∧ Nat.Coprime 4849845 k) ∨ 256 ∣ k := by
  let b := 2^a * (19^k * 181^h)
  have source : 19^k + 1 ∣ ∏ q ∈ b.primeFactors, (1+q^b.factorization q) := by
    simpa only [Nat.mul_comm (181^h) (19^k), b] using
      component_dvd (p := 19) (q := 181) (by norm_num) (by norm_num) (by decide) (by decide) a h k hk
  exact component_classes (Or.inl rfl) (even_iff_two_dvd.mp (even_exponent_nineteen ha hk primes balance))
    source primes balance

private theorem small_allowed_eq_two {e : ℕ} (lo : 2 ≤ e) (hi : e < 46)
    (allowed : (e % 4 = 2 ∧ Nat.Coprime 4849845 e) ∨ 256 ∣ e) : e = 2 := by
  rcases allowed with ⟨low, cop⟩ | high
  · have possibilities : e = 2 ∨ e = 6 ∨ e = 10 ∨ e = 14 ∨ e = 18 ∨ e = 22 ∨
        e = 26 ∨ e = 30 ∨ e = 34 ∨ e = 38 ∨ e = 42 := by omega
    rcases possibilities with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    all_goals exact ((by decide : ¬ Nat.Coprime 4849845 _) cop).elim
  · omega

/-- The restrictions applied directly to the repeated odd part of a unitary perfect number. -/
theorem unitary_core_exponents {n k h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hk : 2 ≤ k) (hh : 2 ≤ h)
    (core : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = 19^k * 181^h) :
    ((k % 4 = 2 ∧ Nat.Coprime 4849845 k) ∨ 256 ∣ k) ∧
    ((h % 4 = 2 ∧ Nat.Coprime 4849845 h) ∨ 256 ∣ h) := by
  have split := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at split
  rw [core] at split
  obtain ⟨_, _, S, _, hp, eqn, repr, _⟩ := split
  have ha : 0 < n.factorization 2 := by
    by_contra! hz
    have d19 : 19 ∣ n := by
      rw [repr]
      exact (((dvd_pow_self 19 (by omega : k ≠ 0)).mul_right (181^h)).mul_left (2^n.factorization 2)).mul_right _
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with he | he | he <;>
      rw [he] at d19 <;> norm_num at d19
  exact ⟨allowed_k ha (by omega) (fun p hs => (hp p hs).1) eqn,
    allowed_h (by omega) (fun p hs => (hp p hs).1) eqn⟩

/-- No unitary perfect number has repeated odd part 19^k · 181^h with both
exponents between 2 and 45 inclusive. The parent theorem covers (2, 2). -/
theorem no_small_core {n k h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : 2 ≤ k) (hku : k < 46) (hh : 2 ≤ h) (hhu : h < 46) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) ≠ 19^k * 181^h := by
  intro core
  obtain ⟨ck, ch⟩ := unitary_core_exponents hn hk hh core
  rw [small_allowed_eq_two hk hku ck, small_allowed_eq_two hh hhu ch] at core
  exact Core19181Packed.excluded_unitary_core hn core

/-- The interval from 3 through 45 has no admissible exponent of 181. -/
theorem no_small_exponent {a k h : ℕ} {S : Finset ℕ} (hlo : 3 ≤ h) (hhi : h < 46)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2 ^ a * (19 ^ k * 181 ^ h)
               (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) *
                 (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p) : False := by
  have eq := small_allowed_eq_two (by omega : 2 ≤ h) hhi (allowed_h (by omega) primes balance)
  omega

/-- The coarser residue condition follows directly from the stronger restriction. -/
theorem exponent_classes {a k h : ℕ} {S : Finset ℕ} (hh : 0 < h)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2 ^ a * (19 ^ k * 181 ^ h)
               (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) *
                 (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p) :
    (h % 12 = 2 ∨ h % 12 = 10) ∨ 32 ∣ h := by
  rcases allowed_h hh primes balance with ⟨low, cop⟩ | high
  · have cop3 : Nat.Coprime 3 h := cop.coprime_dvd_left (by decide)
    have hn := Nat.prime_three.coprime_iff_not_dvd.mp cop3
    left
    have m4 := Nat.mod_mod_of_dvd h (by decide : 4 ∣ 12)
    have m3 := Nat.mod_mod_of_dvd h (by decide : 3 ∣ 12)
    omega
  · exact Or.inr ((by decide : 32 ∣ 256).trans high)

/-- One factor of 2 in h, and no odd prime factor of h below 23. -/
def H1 : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h → ¬ (k = 2 ∧ h = 2) →
    ((k % 4 = 2 ∧ Nat.Coprime 4849845 k) ∨ 256 ∣ k) → h % 4 = 2 → Nat.Coprime 4849845 h →
    let c := 19 ^ k * 181 ^ h
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- At least eight factors of 2 in h. -/
def H2 : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h →
    ((k % 4 = 2 ∧ Nat.Coprime 4849845 k) ∨ 256 ∣ k) → 256 ∣ h →
    let c := 19 ^ k * 181 ^ h
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7.H2 := by
  intro low_family high_family k h hk hh nonsquare
  by_cases ck : (k % 4 = 2 ∧ Nat.Coprime 4849845 k) ∨ 256 ∣ k
  · by_cases low : h % 4 = 2 ∧ Nat.Coprime 4849845 h
    · exact low_family k h hk hh nonsquare ck low.1 low.2
    by_cases high : 256 ∣ h
    · exact high_family k h hk hh ck high
    apply (Set.finite_empty : (∅ : Set ℕ).Finite).subset
    rintro a ⟨_, S, _, _, hp, eqn⟩
    exact ((allowed_h (by omega : 0 < h) (fun p hm => (hp p hm).1) eqn).elim low high).elim
  · apply (Set.finite_empty : (∅ : Set ℕ).Finite).subset
    rintro a ⟨ha, S, _, _, hp, eqn⟩
    exact (ck (allowed_k (by omega : 0 < a) (by omega : 0 < k)
      (fun p hm => (hp p hm).1) eqn)).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1
