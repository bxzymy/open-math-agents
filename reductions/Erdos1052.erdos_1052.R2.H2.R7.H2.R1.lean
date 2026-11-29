import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7

/-!
For the repeated odd part 19^k · 181^h, an odd prime outside the core occurs
at most once on the right of the unitary divisor sum equation. Each such prime
forced onto the right contributes its successor on the left.

For each of k and h, either 256 divides the exponent, or it is 2 modulo 4
and has no odd prime factor below 41. This rules out all 2 ≤ k,h ≤ 81,
using the parent exclusion at (2,2). In particular, the entire set of
completions is empty for any odd multiple of 46 in either exponent.

The binary exponent of any such unitary perfect number is even. An odd
exponent at least 3 contradicts quadratic reciprocity modulo 8. If 4
divides the exponent, the prime-chain estimate and a uniform geometric
series bound give abundancy strictly below 2. The exponent is therefore
twice an odd number whose divisors are all 1 or 3 modulo 8. The two
remaining hypotheses concern only this family.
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

private theorem outside_core_of_two_mod_three {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p % 3 = 2) :
    p.Coprime (2 * (19 * 181)) := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨(Nat.coprime_primes hp Nat.prime_two).mpr h2,
    (Nat.coprime_primes hp (by norm_num : Nat.Prime 19)).mpr (by omega),
    (Nat.coprime_primes hp (by norm_num : Nat.Prime 181)).mpr (by omega)⟩

/-- Two odd factors congruent to 2 modulo 3 yield either a repeated prime in the
balance itself or two distinct successors supplying 3. They may be composite. -/
theorem forbidden_odd_divisors {a k h u x y : ℕ} {S : Finset ℕ}
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : u * (∏ p ∈ S, (1+p)) = (2*(2^a*(19^k*181^h))) * ∏ p ∈ S, p)
    (ox : Odd x) (oy : Odd y) (rx : x % 3 = 2) (ry : y % 3 = 2) :
    ¬ x*y ∣ u * (∏ p ∈ S, (1+p)) := by
  intro div
  obtain ⟨p, hp, px, pr⟩ := prime_two_mod_three x rx
  obtain ⟨q, hq, qy, qr⟩ := prime_two_mod_three y ry
  have odd_prime {n r : ℕ} (hn : Odd n) (hd : r ∣ n) : r ≠ 2 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hn
    omega
  have cp := capacity primes balance p hp (outside_core_of_two_mod_three hp (odd_prime ox px) pr)
  have cq := capacity primes balance q hq (outside_core_of_two_mod_three hq (odd_prime oy qy) qr)
  have pq := (mul_dvd_mul px qy).trans div
  by_cases eq : p = q
  · subst q
    exact cp.2 pq
  · have pm := cp.1 ((dvd_mul_right p q).trans pq)
    have qm := cq.1 ((dvd_mul_left q p).trans pq)
    exact (capacity primes balance 3 Nat.prime_three (by decide)).2
      ((two_shifts pm qm eq (by omega : 3 ∣ 1+p) (by omega : 3 ∣ 1+q)).mul_left u)

private theorem successor_rules {a k h u : ℕ} {S : Finset ℕ} (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : u * (∏ p ∈ S, (1+p)) = (2*(2^a*(19^k*181^h))) * ∏ p ∈ S, p) :
    (∀ {p : ℕ}, p.Prime → p.Coprime (2*(19*181)) → p ∣ u → p ∈ S) ∧
    (∀ {p q : ℕ}, p.Prime → p.Coprime (2*(19*181)) → q ∈ S → p ∣ 1+q → p ∈ S) ∧
    (∀ {r p : ℕ}, r.Prime → r.Coprime (2*(19*181)) → p ∈ S → r*r ∣ 1+p → False) ∧
    (∀ {r p q : ℕ}, r.Prime → r.Coprime (2*(19*181)) → p ∈ S → q ∈ S → p ≠ q →
      r ∣ 1+p → r ∣ 1+q → False) := by
  have cap := capacity primes balance
  have shift {p : ℕ} (hp : p ∈ S) : 1+p ∣ ∏ s ∈ S, (1+s) := Finset.dvd_prod_of_mem _ hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p pp cop fromU
    exact (cap p pp cop).1 (fromU.mul_right _)
  · intro p q pp cop hq hd
    exact (cap p pp cop).1 ((hd.trans (shift hq)).mul_left u)
  · intro r p pr cop hp hd
    exact (cap r pr cop).2 ((hd.trans (shift hp)).mul_left u)
  · intro r p q pr cop hp hq ne dp dq
    exact (cap r pr cop).2 ((two_shifts hp hq ne dp dq).mul_left u)

private theorem binary_component_dvd {a k h : ℕ} (ha : 0 < a) :
    let b := 2^a*(19^k*181^h)
    2^a+1 ∣ ∏ p ∈ b.primeFactors, (1+p^b.factorization p) := by
  have ho : Odd (19^k*181^h : ℕ) := ((by decide : Odd 19).pow).mul ((by decide : Odd 181).pow)
  dsimp only
  rw [Core19181.sigma_power_two_times ha ho (by positivity)]
  exact dvd_mul_right _ _

/-- For an odd binary exponent a, every divisor of a is congruent to 1 modulo 3.
An odd divisor congruent to 3 modulo 6 supplies 9. One congruent to 5 modulo 6
supplies 3 and an odd prime whose successor supplies another 3. -/
theorem binary_divisors_mod_three {a k h : ℕ} {S : Finset ℕ} (ha : Odd a)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    ∀ d : ℕ, d ∣ a → d % 3 = 1 := by
  let b := 2^a*(19^k*181^h)
  let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
  let shifts := ∏ p ∈ S, (1+p)
  have ha0 : 0 < a := by obtain ⟨t, ht⟩ := ha; omega
  have seed : 2^a+1 ∣ u := binary_component_dvd ha0
  have cap := capacity primes balance
  intro d hd
  obtain ⟨t, ht⟩ := hd
  have parity := Nat.odd_mul.mp (ht ▸ ha : Odd (d*t))
  have sub : 2^d+1 ∣ u := by
    apply dvd_trans _ seed
    rw [ht, pow_mul]
    simpa only [one_pow] using parity.2.nat_add_dvd_pow_add_pow (2^d) 1
  have dodd := Nat.odd_iff.mp parity.1
  have step : 2 ^ d ≡ 2 ^ (d % 6) [MOD 9] := by
    calc
      2^d = (2^6)^(d/6) * 2^(d%6) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≡ 1^(d/6) * 2^(d%6) [MOD 9] := ((by decide : 2^6 ≡ 1 [MOD 9]).pow _).mul_right _
      _ = 2^(d%6) := by simp
  by_contra hn
  have cases : d%6=3 ∨ d%6=5 := by omega
  rcases cases with r | r
  · rw [r] at step
    have nine : 9 ∣ 2^d+1 := by change 2^d % 9 = 8 at step; omega
    exact (cap 3 Nat.prime_three (by decide)).2 ((nine.trans sub).mul_right shifts)
  · rw [r] at step
    change 2^d % 9 = 5 at step
    let m := (2^d+1)/3
    have modm : m%3=2 := by dsimp [m]; omega
    have decomp : 3*m=2^d+1 := by dsimp [m]; omega
    obtain ⟨p, hp, hdpm, hp3⟩ := prime_two_mod_three m modm
    have pin : p ∣ u := hdpm.trans ((dvd_mul_left m 3).trans (decomp ▸ sub))
    have p2 : p ≠ 2 := by
      rintro rfl
      have evenpow := dvd_pow_self 2 (show d ≠ 0 by omega)
      omega
    have pm := (cap p hp (outside_core_of_two_mod_three hp p2 hp3)).1 (pin.mul_right shifts)
    have three : 3 ∣ u := (dvd_mul_right 3 m).trans (decomp ▸ sub)
    have again : 3 ∣ shifts := (show 3 ∣ 1+p by omega).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) pm)
    exact (cap 3 Nat.prime_three (by decide)).2 (mul_dvd_mul three again)

private theorem all_prime_divisors_one_eight (m : ℕ) (hm : m ≠ 0)
    (good : ∀ p : ℕ, p.Prime → p ∣ m → p % 8 = 1) : m % 8 = 1 := by
  induction m using induction_on_primes with
  | zero => contradiction
  | one => decide
  | prime_mul p n hp ih =>
    have h1 := good p hp (dvd_mul_right p n)
    have h2 := ih (fun he => hm (by simp [he])) (fun q hq hd => good q hq (hd.mul_left p))
    rw [Nat.mul_mod, h1, h2]

private theorem odd_binary_prime_mod_eight {p a : ℕ} (hp : p.Prime) (pn2 : p ≠ 2)
    (odd : Odd a) (div : p ∣ 2^a+1) : p%8=1 ∨ p%8=3 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := odd
  have zero : (2 : ZMod p)^a + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (2^a+1) p).2 div
  have powneg : (2 : ZMod p)^a = -1 := by linear_combination zero
  apply (ZMod.exists_sq_eq_neg_two_iff pn2).mp
  refine ⟨(2 : ZMod p)^(t+1), ?_⟩
  calc
    (-2 : ZMod p) = 2^a*2 := by rw [powneg]; ring
    _ = 2^(t+1)*2^(t+1) := by rw [← pow_succ, ← pow_add]; congr 1; omega

private theorem nineteen_avoids_odd_binary {a : ℕ} (odd : Odd a) (res : a%3=1) :
    ¬ 19 ∣ 2^a+1 := by
  have step : 2^a ≡ 2^(a%18) [MOD 19] := by
    calc
      2^a = (2^18)^(a/18) * 2^(a%18) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≡ 1^(a/18) * 2^(a%18) [MOD 19] := ((by decide : 2^18 ≡ 1 [MOD 19]).pow _).mul_right _
      _ = 2^(a%18) := by simp
  have parity := Nat.odd_iff.mp odd
  have cases : a%18=1 ∨ a%18=7 ∨ a%18=13 := by omega
  change 2^a % 19 = 2^(a%18) % 19 at step
  rcases cases with r | r | r <;> rw [r] at step <;> norm_num at step <;> omega

/-- An odd binary exponent a ≥ 3 is impossible. Every prime dividing
(2^a+1)/3 must be 1 modulo 8, whereas this quotient is 3 modulo 8. -/
theorem no_odd_binary {a k h : ℕ} {S : Finset ℕ} (ha : 3 ≤ a) (odd : Odd a)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) : False := by
  let b := 2^a*(19^k*181^h)
  let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
  let shifts := ∏ p ∈ S, (1+p)
  have seed : 2^a+1 ∣ u := binary_component_dvd (by omega)
  have three : 3 ∣ 2^a+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨m, hm⟩ := three
  have mul3 : 3 ∣ u := (show 3 ∣ 2^a+1 from ⟨m, hm⟩).trans seed
  have cap := capacity primes balance
  have no9 := (cap 3 Nat.prime_three (by decide)).2
  have only_one {q : ℕ} (inS : q ∈ S) : q%3 ≠ 2 := by
    intro eq
    have again : 3 ∣ shifts := (show 3 ∣ 1+q by omega).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) inS)
    exact no9 (mul_dvd_mul mul3 again)
  have eight : 8 ∣ 2^a := pow_dvd_pow 2 ha
  have m8 : m%8=3 := by omega
  have m1 := all_prime_divisors_one_eight m (by omega) (by
    intro p hp pm
    have psource : p ∣ 2^a+1 := pm.trans (hm ▸ dvd_mul_left m 3)
    have pn2 : p ≠ 2 := by rintro rfl; omega
    rcases odd_binary_prime_mod_eight hp pn2 odd psource with first | bad
    · exact first
    exfalso
    have pn19 : p ≠ 19 := by
      rintro rfl
      exact nineteen_avoids_odd_binary odd (binary_divisors_mod_three odd primes balance a (dvd_refl a)) psource
    have pcop : p.Coprime (2*(19*181)) := by
      rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
      exact ⟨(Nat.coprime_primes hp Nat.prime_two).mpr pn2,
        (Nat.coprime_primes hp (by norm_num : Nat.Prime 19)).mpr pn19,
        (Nat.coprime_primes hp (by norm_num : Nat.Prime 181)).mpr (by omega)⟩
    have ps := (cap p hp pcop).1 ((psource.trans seed).mul_right shifts)
    have pn3 : ¬ 3 ∣ p := by
      intro hd
      have dm := hd.trans pm
      have d9 : 9 ∣ 2^a+1 := hm ▸ mul_dvd_mul_left 3 dm
      exact no9 ((d9.trans seed).mul_right shifts)
    have p3 := only_one ps
    let w := (1+p)/4
    have w3 : w%3=2 := by dsimp [w]; omega
    have w2 : w%2=1 := by dsimp [w]; omega
    have pw : 1+p=4*w := by dsimp [w]; omega
    obtain ⟨q, hq, qw, q3⟩ := prime_two_mod_three w w3
    have q2 : q ≠ 2 := by rintro rfl; omega
    have qs : q ∣ shifts := (qw.trans (pw ▸ dvd_mul_left w 4)).trans
      (Finset.dvd_prod_of_mem (fun s : ℕ => 1+s) ps)
    exact only_one ((cap q hq (outside_core_of_two_mod_three hq q2 q3)).1 (qs.mul_left u)) q3)
  omega

/-- If a is twice an odd number, each divisor of its odd half is 1 or 3
modulo 8. For the other two residues, the two Aurifeuillean factors of
2^(2*d)+1 place 5 and another odd factor congruent to 2 modulo 3 on opposite sides. -/
theorem binary_half_divisors {a k h : ℕ} {S : Finset ℕ} (low : a % 4 = 2)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    ∀ d : ℕ, d ∣ a/2 → d%8=1 ∨ d%8=3 := by
  let b := 2^a*(19^k*181^h)
  let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
  let shifts := ∏ p ∈ S, (1+p)
  have binary : 2^a+1 ∣ u := binary_component_dvd (by omega)
  have halfOdd : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  intro d hd
  obtain ⟨s, hs⟩ := hd
  have odds := Nat.odd_mul.mp (hs ▸ halfOdd : Odd (d*s))
  have part : 2^(2*d)+1 ∣ u := by
    apply dvd_trans _ binary
    have aeq : a=2*d*s := calc
      a = 2*(a/2) := by omega
      _ = 2*d*s := by rw [hs]; ring
    rw [aeq, pow_mul 2 (2*d) s]
    simpa only [one_pow] using odds.2.nat_add_dvd_pow_add_pow (2^(2*d)) 1
  obtain ⟨t, ht⟩ := odds.1
  have positive : 0 < (2:ℕ)^t := by positivity
  obtain ⟨y, hy⟩ : ∃ y : ℕ, 2^t=y+1 := ⟨2^t-1, by omega⟩
  let L := 2*(y+1)*y+1
  let U := 2*(y+1)*(y+2)+1
  have split : L*U=2^(2*d)+1 := by
    rw [show 2*d=t*4+2 by omega, pow_add, pow_mul, hy]
    dsimp [L,U]
    ring
  have oddL : Odd L := ⟨(y+1)*y, by dsimp [L]; ring⟩
  have oddU : Odd U := ⟨(y+1)*(y+2), by dsimp [U]; ring⟩
  have pow15 : 2^t ≡ 2^(t%4) [MOD 15] := by
    calc
      2^t = (2^4)^(t/4)*2^(t%4) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≡ 1^(t/4)*2^(t%4) [MOD 15] := ((by decide : 2^4 ≡ 1 [MOD 15]).pow _).mul_right _
      _ = 2^(t%4) := by simp
  have residues {r : ℕ} (yr : y ≡ r [MOD 15]) :
      L ≡ 2*(r+1)*r+1 [MOD 15] ∧ U ≡ 2*(r+1)*(r+2)+1 [MOD 15] :=
    ⟨((((yr.add_right 1).mul_left 2).mul yr).add_right 1),
     ((((yr.add_right 1).mul_left 2).mul (yr.add_right 2)).add_right 1)⟩
  have whole : L*U ∣ u*shifts := (split ▸ part).mul_right shifts
  by_contra neither
  have bad : t%4=2 ∨ t%4=3 := by omega
  change 2^t%15=2^(t%4)%15 at pow15
  rcases bad with r | r
  · rw [r] at pow15
    have yr : y ≡ 3 [MOD 15] := by change y%15=3; omega
    obtain ⟨l, v⟩ := residues yr
    change L%15=10 at l
    change U%15=11 at v
    have div5 : 5 ∣ L := by omega
    exact forbidden_odd_divisors primes balance (x := 5) (y := U) (by decide) oddU
      (by decide) (by omega) ((mul_dvd_mul div5 (dvd_refl U)).trans whole)
  · rw [r] at pow15
    have yr : y ≡ 7 [MOD 15] := by change y%15=7; omega
    obtain ⟨l, v⟩ := residues yr
    change L%15=8 at l
    change U%15=10 at v
    have div5 : 5 ∣ U := by omega
    exact forbidden_odd_divisors primes balance (x := L) (y := 5) oddL (by decide)
      (by omega) (by decide) ((mul_dvd_mul (dvd_refl L) div5).trans whole)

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
  intro hd
  have cq := cap q hq (outside_core_of_two_mod_three hq hq2 hq3)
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
  · have memp : p ∈ S := (cap p hp (outside_core_of_two_mod_three hp pn2 hp3)).1 ((hpB.mul_right D).mul_right shifts)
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

set_option maxRecDepth 16000 in
private theorem prime_62060021 : Nat.Prime 62060021 := by
  apply lucas_factors _ 2
    [(2, 2), (5, 1), (11, 1), (282091, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_253239693257 : Nat.Prime 253239693257 := by
  apply lucas_factors _ 3
    [(2, 3), (11, 1), (43, 1), (547, 1), (122347, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_109172561 : Nat.Prime 109172561 := by
  apply lucas_factors _ 3
    [(2, 4), (5, 1), (7, 1), (137, 1), (1423, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_218345123 : Nat.Prime 218345123 := by
  apply lucas_factors _ 2
    [(2, 1), (109172561, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_109172561, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_5443343916391 : Nat.Prime 5443343916391 := by
  apply lucas_factors _ 3
    [(2, 1), (3, 2), (5, 1), (277, 1), (218345123, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_218345123, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_157084018739211479 : Nat.Prime 157084018739211479 := by
  apply lucas_factors _ 11
    [(2, 1), (47, 1), (307, 1), (5443343916391, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_5443343916391, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_48381877771677135533 : Nat.Prime 48381877771677135533 := by
  apply lucas_factors _ 2
    [(2, 2), (7, 1), (11, 1), (157084018739211479, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_157084018739211479, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_nineteen_forty_six : Nat.Prime 183635682448662451179177971992641803019682323350468485561 := by
  apply lucas_factors _ 33
    [(2, 3), (3, 2), (5, 1), (19, 2), (23, 1), (104281, 1), (774797, 1), (62060021, 1),
     (253239693257, 1), (48381877771677135533, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, prime_62060021, prime_253239693257, prime_48381877771677135533, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_256177099 : Nat.Prime 256177099 := by
  apply lucas_factors _ 2
    [(2, 1), (3, 2), (14232061, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_35352439663 : Nat.Prime 35352439663 := by
  apply lucas_factors _ 5
    [(2, 1), (3, 1), (23, 1), (256177099, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_256177099, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_1812660991280663 : Nat.Prime 1812660991280663 := by
  apply lucas_factors _ 5
    [(2, 1), (31, 1), (827, 1), (35352439663, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_35352439663, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_58005151720981217 : Nat.Prime 58005151720981217 := by
  apply lucas_factors _ 3
    [(2, 5), (1812660991280663, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_1812660991280663, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_6262252885280827829910497 : Nat.Prime 6262252885280827829910497 := by
  apply lucas_factors _ 3
    [(2, 5), (241, 1), (13999, 1), (58005151720981217, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_58005151720981217, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_shift_forty_six : Nat.Prime 37573517311684966979462983 := by
  apply lucas_factors _ 21
    [(2, 1), (3, 1), (6262252885280827829910497, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime_6262252885280827829910497, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas_factors _ 6
    [(2, 1), (3, 3), (181, 1), (1896229, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas_factors _ 2
    [(2, 1), (7, 1), (449, 1), (18533742247, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_18533742247, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_binary_128 : Nat.Prime 59649589127497217 := by
  apply lucas_factors _ 3
    [(2, 9), (116503103764643, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, prime_116503103764643, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_3853149761 : Nat.Prime 3853149761 := by
  apply lucas_factors _ 6
    [(2, 6), (5, 1), (719, 1), (16747, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_binary_256 : Nat.Prime 1238926361552897 := by
  apply lucas_factors _ 3
    [(2, 11), (157, 1), (3853149761, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, prime_3853149761, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_611065913 : Nat.Prime 611065913 := by
  apply lucas_factors _ 3
    [(2, 3), (1013, 1), (75403, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_binary_256_shift : Nat.Prime 206487726925483 := by
  apply lucas_factors _ 2
    [(2, 1), (3, 2), (18773, 1), (611065913, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by norm_num, prime_611065913, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_binary_1024 : Nat.Prime 45592577 := by
  apply lucas_factors _ 3
    [(2, 12), (11131, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by simp⟩
  · decide +kernel

set_option maxRecDepth 16000 in
private theorem prime_binary_4096 : Nat.Prime 26017793 := by
  apply lucas_factors _ 3
    [(2, 16), (397, 1)]
  · simp only [List.forall_mem_cons]
    exact ⟨by norm_num, by norm_num, by simp⟩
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

set_option maxRecDepth 12000 in
/-- The binary exponent skips every 2-adic valuation from 2 through 12. Each
line uses an explicit factor of the corresponding Fermat number. -/
theorem binary_high {a k h : ℕ} {S : Finset ℕ} (ha : 0 < a) (four : 4 ∣ a)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) : 8192 ∣ a := by
  let b := 2^a*(19^k*181^h)
  let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
  have source : 2^a+1 ∣ u := binary_component_dvd ha
  obtain ⟨force, follow, no_square, no_pair⟩ := successor_rules primes balance
  have seed {p d : ℕ} (res : a%(2*d)=d) (hp : p ∣ 2^d+1) : p ∣ u :=
    hp.trans ((odd_multiple_factor res).trans source)
  have d8 : 8 ∣ a := lift_two four (by
    intro r
    have p : 17 ∈ S := force (by norm_num) (by decide) (seed (d := 4) r (by decide))
    exact no_square (r := 3) (by norm_num) (by decide) p (by decide))
  have d16 : 16 ∣ a := lift_two d8 (by
    intro r
    have p : 257 ∈ S := force (by norm_num) (by decide) (seed (d := 8) r (by decide))
    have q : 43 ∈ S := follow (by norm_num) (by decide) p (by decide)
    have t : 11 ∈ S := follow (by norm_num) (by decide) q (by decide)
    exact no_pair (r := 3) (by norm_num) (by decide) p t (by decide) (by decide) (by decide))
  have d32 : 32 ∣ a := lift_two d16 (by
    intro r
    have p : 65537 ∈ S := force (by norm_num) (by decide) (seed (d := 16) r (by decide))
    exact no_square (r := 3) (by norm_num) (by decide) p (by decide))
  have d64 : 64 ∣ a := lift_two d32 (by
    intro r
    have p : 641 ∈ S := force (by norm_num) (by decide) (seed (d := 32) r (by decide))
    have q : 107 ∈ S := follow (by norm_num) (by decide) p (by decide)
    exact no_square (r := 3) (by norm_num) (by decide) q (by decide))
  have d128 : 128 ∣ a := lift_two d64 (by
    intro r
    have p : 274177 ∈ S := force (by norm_num) (by decide) (seed (d := 64) r (by decide))
    have q : 137089 ∈ S := follow (by norm_num) (by decide) p (by decide)
    have t : 13709 ∈ S := follow (by norm_num) (by decide) q (by decide)
    exact no_pair (r := 5) (by norm_num) (by decide) q t (by decide) (by decide) (by decide))
  have d256 : 256 ∣ a := lift_two d128 (by
    intro r
    have p := force prime_binary_128 (by decide) (seed (d := 128) r (by decide))
    have q : 733 ∈ S := follow (by norm_num) (by decide) p (by decide)
    have t : 367 ∈ S := follow (by norm_num) (by decide) q (by decide)
    have s : 23 ∈ S := follow (by norm_num) (by decide) t (by decide)
    exact no_pair (r := 3) (by norm_num) (by decide) p s (by decide) (by decide) (by decide))
  have d512 : 512 ∣ a := lift_two d256 (by
    intro r
    have p := force prime_binary_256 (by decide) (seed (d := 256) r (by decide))
    have q := follow prime_binary_256_shift (by decide) p (by decide)
    have t : 11621 ∈ S := follow (by norm_num) (by decide) q (by decide)
    exact no_pair (r := 3) (by norm_num) (by decide) p t (by decide) (by decide) (by decide))
  have d1024 : 1024 ∣ a := lift_two d512 (by
    intro r
    have p : 2424833 ∈ S := force (by norm_num) (by decide) (seed (d := 512) r (by decide +kernel))
    exact no_square (r := 3) (by norm_num) (by decide) p (by decide))
  have d2048 : 2048 ∣ a := lift_two d1024 (by
    intro r
    have p := force prime_binary_1024 (by decide) (seed (d := 1024) r (by decide +kernel))
    exact no_square (r := 3) (by norm_num) (by decide) p (by decide))
  have d4096 : 4096 ∣ a := lift_two d2048 (by
    intro r
    have p : 974849 ∈ S := force (by norm_num) (by decide) (seed (d := 2048) r (by decide +kernel))
    exact no_square (r := 5) (by norm_num) (by decide) p (by decide))
  exact lift_two d4096 (by
    intro r
    have p := force prime_binary_4096 (by decide) (seed (d := 4096) r (by decide +kernel))
    exact no_square (r := 3) (by norm_num) (by decide) p (by decide))

/-- If a binary component has a divisor p other than 2, every power of two
dividing its exponent forces the next power of two to divide p-1. -/
theorem binary_prime_order {p a : ℕ} (hp : p.Prime) (pn2 : p ≠ 2) (div : p ∣ 2^a+1) :
    ∀ j : ℕ, 2^j ∣ a → 2^(j+1) ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have zero : (2 : ZMod p)^a + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (2^a+1) p).2 div
  have neg : (2 : ZMod p)^a = -1 := by linear_combination zero
  have nz : (2 : ZMod p) ≠ 0 := by
    intro h
    have dvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact pn2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dvd)
  have twice {d : ℕ} (hq : d ∣ p-1) (ha : d ∣ a) : 2*d ∣ p-1 := by
    obtain ⟨t, ht⟩ := hq
    obtain ⟨u, hu⟩ := ha
    rcases Nat.even_or_odd t with even | odd
    · obtain ⟨v, hv⟩ := even
      exact ⟨v, by rw [ht,hv]; ring⟩
    · have f := ZMod.pow_card_sub_one_eq_one nz
      have both : (2 : ZMod p)^(a*t) = 1 := by
        rw [show a*t=(p-1)*u by rw [hu, ht]; ring, pow_mul, f, one_pow]
      rw [pow_mul, neg, odd.neg_one_pow] at both
      exact (nz (by linear_combination -both)).elim
  intro j
  induction j with
  | zero =>
    intro _
    have odd := hp.odd_of_ne_two pn2
    have pos := hp.pos
    change 2 ∣ p-1
    obtain ⟨v, hv⟩ := odd
    omega
  | succ j ih =>
    intro da
    have prev := ih ((pow_dvd_pow 2 (Nat.le_succ j)).trans da)
    simpa only [pow_succ 2 (j+1), Nat.mul_comm (2^(j+1)) 2] using twice prev da

/-- When 4 divides a, a unique simple prime is 2 modulo 3. The binary sum
supplies it, it is 1 modulo 16384, and its successor supplies the sole 3. -/
theorem high_binary_supplier {a k h : ℕ} {S : Finset ℕ} (ha : 0 < a) (four : 4 ∣ a)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    ∃ q ∈ S, q.Prime ∧ q % 3 = 2 ∧ q ∣ 2^a+1 ∧ 16384 ∣ q-1 ∧ 3 ∈ S ∧
      (∀ p ∈ S, p % 3 = 2 → p = q) ∧ (∀ p ∈ S, ¬ q ∣ 1+p) ∧
      (∀ p ∈ S, p ≠ q → ¬ 3 ∣ 1+p) := by
  let b := 2^a*(19^k*181^h)
  let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
  let shifts := ∏ p ∈ S, (1+p)
  have cap := capacity primes balance
  have seed : 2^a+1 ∣ u := binary_component_dvd ha
  have even : 2 ∣ a := (by decide : 2 ∣ 4).trans four
  obtain ⟨t, ht⟩ := even
  have modB : (2^a+1) % 3 = 2 := by
    have hw : 2^a ≡ 1 [MOD 3] := by rw [ht, pow_mul]; simpa using (by decide : 2^2 ≡ 1 [MOD 3]).pow t
    change 2^a%3=1 at hw
    omega
  obtain ⟨q, hq, hb, q3⟩ := prime_two_mod_three _ modB
  have q2 : q ≠ 2 := by
    rintro rfl
    have := dvd_pow_self 2 ha.ne'
    omega
  have cq := cap q hq (outside_core_of_two_mod_three hq q2 q3)
  have qu := hb.trans seed
  have qs : q ∈ S := cq.1 (qu.mul_right shifts)
  have sh {p : ℕ} (mem : p ∈ S) : 1+p ∣ shifts := Finset.dvd_prod_of_mem _ mem
  have three : 3 ∣ 1+q := by omega
  have c3 := cap 3 Nat.prime_three (by decide)
  have no_next {p : ℕ} (pm : p ∈ S) (ne : p ≠ q) (dp : 3 ∣ 1+p) : False :=
    c3.2 ((two_shifts pm qs ne dp three).mul_left u)
  exact ⟨q, qs, hq, q3, hb, binary_prime_order hq q2 hb 13 (binary_high ha four primes balance),
    c3.1 ((three.trans (sh qs)).mul_left u),
    fun p pm pr => by_contra (fun ne => no_next pm ne (by omega)),
    fun p pm hd => cq.2 (mul_dvd_mul qu (hd.trans (sh pm))), fun _ pm ne => no_next pm ne⟩

/-- The possible binary exponents after the odd and even exclusions. -/
theorem binary_classes {a k h : ℕ} {S : Finset ℕ} (ha : 3 ≤ a) (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    (a % 4 = 2 ∧ ∀ d : ℕ, d ∣ a/2 → d%8=1 ∨ d%8=3) ∨ 8192 ∣ a := by
  rcases Nat.even_or_odd a with even | odd
  · by_cases four : 4 ∣ a
    · exact Or.inr (binary_high (by omega) four primes balance)
    · obtain ⟨t, ht⟩ := even
      have low : a%4=2 := by omega
      exact Or.inl ⟨low, binary_half_divisors low primes balance⟩
  · exact (no_odd_binary ha odd primes balance).elim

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
    (e % 4 = 2 ∧ Nat.Coprime 3710369067405 e) ∨ 256 ∣ e := by
  let shifts := ∏ p ∈ S, (1 + p)
  have seed {p d : ℕ} (residue : e % (2*d) = d) (hp : p ∣ z ^ d + 1) : p ∣ u :=
    hp.trans ((odd_multiple_factor residue).trans source)
  have cap := capacity primes balance
  obtain ⟨force, follow, no_square, no_pair⟩ := successor_rules primes balance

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
    have excl23 : e % 92 ≠ 46 := by
      intro res
      rcases base with rfl | rfl
      · have p := force prime_nineteen_forty_six (by decide) (seed (d := 46) res (by decide))
        have q := follow prime_shift_forty_six (by decide) p (by decide)
        have t : 149 ∈ S := follow (by norm_num) (by decide) q (by decide)
        exact no_square (r := 5) (by norm_num) (by decide) t (by decide)
      · have pair := seed (p := 16263573923945297 * 91309837062557189) (d := 46) res (by decide)
        exact forbidden_odd_divisors primes balance (x := 16263573923945297) (y := 91309837062557189)
          (by decide) (by decide) (by decide) (by decide) (pair.mul_right shifts)
    have excl29 : e % 116 ≠ 58 := by
      intro res
      rcases base with rfl | rfl
      · have p : 4409 ∈ S := force (by norm_num) (by decide) (seed (d := 58) res (by decide))
        exact no_square (r := 3) (by norm_num) (by decide) p (by decide)
      · have p : 233 ∈ S := force (by norm_num) (by decide) (seed (d := 58) res (by decide))
        exact no_square (r := 3) (by norm_num) (by decide) p (by decide)
    have excl31 : e % 124 ≠ 62 := by
      intro res
      rcases base with rfl | rfl
      · have p : 373 ∈ S := force (by norm_num) (by decide) (seed (d := 62) res (by decide))
        have q : 17 ∈ S := follow (by norm_num) (by decide) p (by decide)
        exact no_square (r := 3) (by norm_num) (by decide) q (by decide)
      · have p : 1861 ∈ S := force (by norm_num) (by decide) (seed (d := 62) res (by decide))
        exact no_square (r := 7) (by norm_num) (by decide) p (by decide)
    have excl37 : e % 148 ≠ 74 := by
      intro res
      rcases base with rfl | rfl
      · have p : 593 ∈ S := force (by norm_num) (by decide) (seed (d := 74) res (by decide))
        exact no_square (r := 3) (by norm_num) (by decide) p (by decide)
      · have p : 149 ∈ S := force (by norm_num) (by decide) (seed (d := 74) res (by decide))
        exact no_square (r := 5) (by norm_num) (by decide) p (by decide)
    change (3*5*7*11*13*17*19*23*29*31*37).Coprime e
    exact ((((((((((avoid 3 (by norm_num) (by decide) excl3).mul_left
      (avoid 5 (by norm_num) (by decide) excl5)).mul_left
      (avoid 7 (by norm_num) (by decide) excl7)).mul_left
      (avoid 11 (by norm_num) (by decide) excl11)).mul_left
      (avoid 13 (by norm_num) (by decide) excl13)).mul_left
      (avoid 17 (by norm_num) (by decide) excl17)).mul_left
      (avoid 19 (by norm_num) (by decide) excl19)).mul_left
      (avoid 23 (by norm_num) (by decide) excl23)).mul_left
      (avoid 29 (by norm_num) (by decide) excl29)).mul_left
      (avoid 31 (by norm_num) (by decide) excl31)).mul_left
      (avoid 37 (by norm_num) (by decide) excl37)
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
theorem allowed_h_refined {a k h : ℕ} {S : Finset ℕ} (hh : 0 < h)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    (h % 4 = 2 ∧ Nat.Coprime 3710369067405 h) ∨ 256 ∣ h := by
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
theorem allowed_k_refined {a k h : ℕ} {S : Finset ℕ} (ha : 0 < a) (hk : 0 < k)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    (k % 4 = 2 ∧ Nat.Coprime 3710369067405 k) ∨ 256 ∣ k := by
  let b := 2^a * (19^k * 181^h)
  have source : 19^k + 1 ∣ ∏ q ∈ b.primeFactors, (1+q^b.factorization q) := by
    simpa only [Nat.mul_comm (181^h) (19^k), b] using
      component_dvd (p := 19) (q := 181) (by norm_num) (by norm_num) (by decide) (by decide) a h k hk
  exact component_classes (Or.inl rfl) (even_iff_two_dvd.mp (even_exponent_nineteen ha hk primes balance))
    source primes balance

private theorem coarser_classes {e : ℕ} :
    (e % 4 = 2 ∧ Nat.Coprime 3710369067405 e) ∨ 256 ∣ e →
    (e % 4 = 2 ∧ Nat.Coprime 4849845 e) ∨ 256 ∣ e := by
  rintro (⟨low, cop⟩ | high)
  · exact Or.inl ⟨low, cop.coprime_dvd_left (by decide)⟩
  · exact Or.inr high

theorem allowed_h {a k h : ℕ} {S : Finset ℕ} (hh : 0 < h)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    (h % 4 = 2 ∧ Nat.Coprime 4849845 h) ∨ 256 ∣ h := by
  exact coarser_classes (allowed_h_refined hh primes balance)

theorem allowed_k {a k h : ℕ} {S : Finset ℕ} (ha : 0 < a) (hk : 0 < k)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    (k % 4 = 2 ∧ Nat.Coprime 4849845 k) ∨ 256 ∣ k := by
  exact coarser_classes (allowed_k_refined ha hk primes balance)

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
theorem unitary_core_exponents_refined {n k h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hk : 2 ≤ k) (hh : 2 ≤ h)
    (core : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = 19^k * 181^h) :
    ((k % 4 = 2 ∧ Nat.Coprime 3710369067405 k) ∨ 256 ∣ k) ∧
    ((h % 4 = 2 ∧ Nat.Coprime 3710369067405 h) ∨ 256 ∣ h) ∧
    ((n.factorization 2 % 4 = 2 ∧ ∀ d : ℕ, d ∣ n.factorization 2 / 2 → d%8=1 ∨ d%8=3) ∨
      8192 ∣ n.factorization 2) := by
  have split := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at split
  rw [core] at split
  obtain ⟨_, _, S, _, hp, eqn, repr, _⟩ := split
  have ha : 5 ≤ n.factorization 2 := by
    by_contra! hz
    have d19 : 19 ∣ n := by
      rw [repr]
      exact (((dvd_pow_self 19 (by omega : k ≠ 0)).mul_right (181^h)).mul_left (2^n.factorization 2)).mul_right _
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with he | he | he <;>
      rw [he] at d19 <;> norm_num at d19
  exact ⟨allowed_k_refined (by omega) (by omega) (fun p hs => (hp p hs).1) eqn,
    allowed_h_refined (by omega) (fun p hs => (hp p hs).1) eqn,
    binary_classes (by omega) (fun p hs => (hp p hs).1) eqn⟩

theorem unitary_core_exponents {n k h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hk : 2 ≤ k) (hh : 2 ≤ h)
    (core : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = 19^k * 181^h) :
    ((k % 4 = 2 ∧ Nat.Coprime 4849845 k) ∨ 256 ∣ k) ∧
    ((h % 4 = 2 ∧ Nat.Coprime 4849845 h) ∨ 256 ∣ h) := by
  obtain ⟨ck, ch, _⟩ := unitary_core_exponents_refined hn hk hh core
  exact ⟨coarser_classes ck, coarser_classes ch⟩

private theorem small_refined_eq_two {e : ℕ} (lo : 2 ≤ e) (hi : e < 82)
    (allowed : (e % 4 = 2 ∧ Nat.Coprime 3710369067405 e) ∨ 256 ∣ e) : e = 2 := by
  rcases allowed with ⟨low, cop⟩ | high
  · have test : ∀ i ∈ List.range 82, 2 ≤ i → i % 4 = 2 → Nat.Coprime 3710369067405 i → i = 2 := by
      decide +kernel
    exact test e (List.mem_range.mpr hi) lo low cop
  · omega

/-- No unitary perfect number has this repeated odd part when both exponents
are between 2 and 81 inclusive. The previously proved square case covers (2, 2). -/
theorem no_core_below_82 {n k h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : 2 ≤ k) (hku : k < 82) (hh : 2 ≤ h) (hhu : h < 82) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) ≠ 19^k * 181^h := by
  intro core
  obtain ⟨ck, ch, _⟩ := unitary_core_exponents_refined hn hk hh core
  rw [small_refined_eq_two hk hku ck, small_refined_eq_two hh hhu ch] at core
  exact Core19181Packed.excluded_unitary_core hn core

/-- For an odd multiple of 46 in either exponent, the entire set of binary
completions in the parent assignment is empty. -/
theorem no_completion_at_forty_six {k h : ℕ} (hk : 2 ≤ k) (hh : 2 ≤ h)
    (residue : k % 92 = 46 ∨ h % 92 = 46) :
    let c := 19^k * 181^h
    {a : ℕ | let b := 2^a*c
             let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p} = ∅ := by
  have excluded {e : ℕ} (res : e%92=46) : ¬ ((e%4=2 ∧ Nat.Coprime 3710369067405 e) ∨ 256 ∣ e) := by
    rintro (⟨_, cop⟩ | high)
    · have c23 : Nat.Coprime 23 e := cop.coprime_dvd_left (by decide)
      have div := (by norm_num : Nat.Prime 23).coprime_iff_not_dvd.mp c23
      omega
    · omega
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro a ⟨ha, S, _, _, hp, eqn⟩
  rcases residue with r | r
  · exact excluded r (allowed_k_refined (by omega) (by omega) (fun p hm => (hp p hm).1) eqn)
  · exact excluded r (allowed_h_refined (by omega) (fun p hm => (hp p hm).1) eqn)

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

private theorem geometric_prefix {x : ℚ} (nonneg : 0 ≤ x) (lt : x < 1) (N : ℕ) :
    ∑ i ∈ range N, x^i ≤ 1/(1-x) := by
  apply (le_div_iff₀ (by linarith)).mpr
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg nonneg N]

/-- Reciprocal mass of any finite subfamily of the four-parameter smooth
successors. The estimate is uniform in all three unbounded exponents. -/
theorem smooth_reciprocals (U : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (form : ∀ n ∈ U, ∃ i j k l : ℕ, l < 2 ∧ n = 2^(2*i+1)*19^j*181^k*d^l) :
    ∑ n ∈ U, 1/(n:ℚ) ≤ (2/3)*(19/18)*(181/180)*(1+1/(d:ℚ)) := by
  classical
  choose! i j k l hl eq using form
  let B := U.sup (fun n => max (i n) (max (j n) (k n))) + 1
  let T := (range B ×ˢ range B) ×ˢ (range B ×ˢ range 2)
  let val := fun v : (ℕ × ℕ) × (ℕ × ℕ) => 2^(2*v.1.1+1)*19^v.1.2*181^v.2.1*d^v.2.2
  have sub : U ⊆ T.image val := by
    intro n hn
    have mx := Finset.le_sup (f := fun n => max (i n) (max (j n) (k n))) hn
    refine mem_image.mpr ⟨((i n,j n),(k n,l n)), ?_, (eq n hn).symm⟩
    simp only [T, mem_product, mem_range, B]
    exact ⟨⟨by omega, by omega⟩, by omega, hl n hn⟩
  have rect : ∑ v ∈ T, 1/(val v:ℚ) =
      (1/2)*(∑ i ∈ range B, (1/4:ℚ)^i)*(∑ j ∈ range B, (1/19:ℚ)^j)*
      (∑ k ∈ range B, (1/181:ℚ)^k)*(1+1/(d:ℚ)) := by
    have masses (i j k l : ℕ) :
        1/((2^(2*i+1)*19^j*181^k*d^l : ℕ):ℚ) =
        ((1/2)*(1/4:ℚ)^i*(1/19:ℚ)^j)*((1/181:ℚ)^k*(1/(d:ℚ))^l) := by
      push_cast
      rw [pow_succ, pow_mul]
      norm_num
      simp only [one_div, inv_pow]
      ring
    simp only [T, Finset.sum_product, val, masses]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, pow_zero, pow_one]
    ring
  calc
    ∑ n ∈ U, 1/(n:ℚ) ≤ ∑ n ∈ T.image val, 1/(n:ℚ) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ v ∈ T, 1/(val v:ℚ) := Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = _ := rect
    _ ≤ (1/2)*(1/(1-1/4))*(1/(1-1/19))*(1/(1-1/181))*(1+1/(d:ℚ)) := by
      gcongr <;> apply geometric_prefix <;> norm_num
    _ = _ := by ring

private theorem finite_product_gap (P : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ p ∈ P, 0 ≤ x p) :
    (∏ p ∈ P, (1 + x p)) * (1 - ∑ p ∈ P, x p) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hmem ih =>
    have hx0 := hx p (Finset.mem_insert_self p P)
    have hrest : ∀ q ∈ P, 0 ≤ x q := fun q hq => hx q (Finset.mem_insert_of_mem hq)
    have hs : 0 ≤ ∑ q ∈ P, x q := Finset.sum_nonneg hrest
    have hp : 0 ≤ ∏ q ∈ P, (1 + x q) := Finset.prod_nonneg fun q hq => by linarith [hrest q hq]
    rw [Finset.prod_insert hmem, Finset.sum_insert hmem]
    calc
      (1 + x p) * (∏ q ∈ P, (1+x q)) * (1 - (x p + ∑ q ∈ P, x q)) =
          (∏ q ∈ P, (1+x q)) * ((1+x p)*(1-(x p + ∑ q ∈ P, x q))) := by ring
      _ ≤ (∏ q ∈ P, (1+x q)) * (1 - ∑ q ∈ P, x q) := by
        apply mul_le_mul_of_nonneg_left _ hp
        nlinarith [mul_nonneg hx0 (add_nonneg hx0 hs)]
      _ ≤ 1 := ih hrest


/-- The full forest product, with a geometric reciprocal bound on the tail.
The fixed short prefix contains candidate successor values, not exponents a. -/
private theorem smooth_root_product (T : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (roots : ∀ r ∈ T, r.Prime ∧ 13 < r ∧ ∃ i j k l : ℕ, l < 2 ∧
      r+1 = 2^(2*i+1)*19^j*181^k*d^l) :
    let box := (range 5 ×ˢ range 4) ×ˢ (range 3 ×ˢ range 2)
    let value := fun v : (ℕ × ℕ) × (ℕ × ℕ) => 2^(2*v.1.1+1)*19^v.1.2*181^v.2.1*d^v.2.2
    let P := (box.image value).filter (· ≤ 512)
    let E : Finset ℕ := (P.image (fun n : ℕ => n-1)).filter (fun p => 13 < p ∧ p.Prime)
    let M : ℚ := (2*512/510)*((2/3)*(19/18)*(181/180)*(1+1/(d:ℚ)) - ∑ n ∈ P, 1/(n:ℚ))
    M < 1 →
    (∏ r ∈ T, (1+2/((r:ℚ)-1))) ≤ (∏ r ∈ E, (1+2/((r:ℚ)-1)))/(1-M) := by
  classical
  intro box value P E M hM
  let big := T.filter (fun r => 512 < r+1)
  let A := big.image (·+1)
  let cost := fun r : ℕ => 2/((r:ℚ)-1)
  have memP {n : ℕ} (hn : n ∈ P) : n ≤ 512 ∧ ∃ i j k l : ℕ, l < 2 ∧
      n = 2^(2*i+1)*19^j*181^k*d^l := by
    obtain ⟨inside, small⟩ := mem_filter.mp hn
    obtain ⟨⟨⟨i,j⟩,k,l⟩, hbox, rfl⟩ := mem_image.mp inside
    simp only [box,mem_product,mem_range] at hbox
    exact ⟨small,i,j,k,l,hbox.2.2,rfl⟩
  have total := smooth_reciprocals (P ∪ A) hd (by
    intro n hn
    rcases mem_union.mp hn with hp | hb
    · exact (memP hp).2
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hb
      exact (roots r (mem_filter.mp hr).1).2.2)
  have dis : Disjoint P A := Finset.disjoint_left.mpr (by
    intro n hp hb
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hb
    exact (not_lt_of_ge (memP hp).1) (mem_filter.mp hr).2)
  rw [sum_union dis, show (∑ n ∈ A, 1/(n:ℚ)) = ∑ r ∈ big, 1/((r+1:ℕ):ℚ) from
    sum_image (fun _ _ _ _ he => by omega)] at total
  have estimate : ∑ r ∈ big, cost r ≤ M := by
    calc
      _ ≤ ∑ r ∈ big, (2*512/510 : ℚ)*(1/((r+1:ℕ):ℚ)) := by
        apply sum_le_sum
        intro r hr
        have H : (512:ℚ) < (r:ℚ)+1 := by exact_mod_cast (mem_filter.mp hr).2
        simp only [cost, Nat.cast_add, Nat.cast_one]
        calc
          _ ≤ (2*512/510 : ℚ)/((r:ℚ)+1) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            linarith
          _ = _ := by ring
      _ = (2*512/510 : ℚ)* ∑ r ∈ big, 1/((r+1:ℕ):ℚ) := (Finset.mul_sum ..).symm
      _ ≤ M := by dsimp [M]; linarith
  have c0 {r} (hr : r ∈ big) : 0 ≤ cost r := by
    have large : (13:ℚ) < r := by exact_mod_cast (roots r (mem_filter.mp hr).1).2.1
    exact div_nonneg (by norm_num) (by linarith)
  have bt : (∏ r ∈ big, (1+cost r))*(1-M) ≤ 1 := by
    apply le_trans _ (finite_product_gap big cost (fun _ hr => c0 hr))
    apply mul_le_mul_of_nonneg_left (by linarith)
    exact prod_nonneg (fun r hr => by linarith [c0 hr])
  have pre {r : ℕ} (hr : r ∈ T \ big) : r ∈ E := by
    obtain ⟨rt, outside⟩ := mem_sdiff.mp hr
    have bound : r+1 ≤ 512 := by
      by_contra! larger
      exact outside (mem_filter.mpr ⟨rt,larger⟩)
    obtain ⟨rp,rl,i,j,k,l,hl,eq⟩ := roots r rt
    have lower (v : ℕ) (dv : v ∣ r+1) : v ≤ 512 := (Nat.le_of_dvd (by omega) dv).trans bound
    have hb : 2^(2*i+1) ≤ 512 := lower _ (eq ▸ (((dvd_refl _).mul_right _).mul_right _).mul_right _)
    have hj : 19^j ≤ 512 := lower _ (eq ▸ (((dvd_refl _).mul_left _).mul_right _).mul_right _)
    have hk : 181^k ≤ 512 := lower _ (eq ▸ (((dvd_refl _).mul_left _).mul_right _))
    have ib : i < 5 := by
      by_contra! five
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ 2*i+1)
      omega
    have jb : j < 4 := by
      by_contra! four
      have := Nat.pow_le_pow_right (by decide : 0 < 19) four
      omega
    have kb : k < 3 := by
      by_contra! three
      have := Nat.pow_le_pow_right (by decide : 0 < 181) three
      omega
    have pP : r+1 ∈ P := mem_filter.mpr ⟨mem_image.mpr ⟨((i,j),k,l),
      by simpa [box] using And.intro (And.intro ib jb) (And.intro kb hl), eq.symm⟩,bound⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨r+1,pP,by omega⟩, rl, rp⟩
  have small0 {r : ℕ} (hr : r ∈ E) : 1 ≤ 1+cost r := by
    have h : 13 < r := (mem_filter.mp hr).2.1
    have hn : (13:ℚ)<r := by exact_mod_cast h
    dsimp [cost]
    linarith [div_nonneg (by norm_num : (0:ℚ) ≤ 2) (show 0 ≤ (r:ℚ)-1 by linarith)]
  have prodSmall : (∏ r ∈ T \ big, (1+cost r)) ≤ ∏ r ∈ E, (1+cost r) := by
    exact Finset.prod_le_prod_of_subset_of_one_le (fun _ hr => pre hr)
      (fun _ hr => zero_le_one.trans (small0 (pre hr))) (fun _ he _ => small0 he)
  have nonnegE : 0 ≤ ∏ r ∈ E, (1+cost r) := prod_nonneg (fun _ h => (zero_le_one.trans (small0 h)))
  change (∏ r ∈ T, (1+cost r)) ≤ (∏ r ∈ E, (1+cost r))/(1-M)
  rw [← prod_sdiff (show big ⊆ T from filter_subset _ _)]
  apply (le_div_iff₀ (by linarith)).mpr
  rw [mul_assoc]
  calc
    _ ≤ (∏ r ∈ E, (1+cost r))*((∏ r ∈ big, (1+cost r))*(1-M)) := by
      apply mul_le_mul_of_nonneg_right prodSmall
      apply mul_nonneg (prod_nonneg fun _ hr => by linarith [c0 hr])
      linarith
    _ ≤ (∏ r ∈ E, (1+cost r))*1 := mul_le_mul_of_nonneg_left bt nonnegE
    _ = _ := mul_one _

private theorem smooth_successor_shape {n d : ℕ} (hn : n % 3 = 2) (choice : d = 7 ∨ d = 13)
    (support : n.primeFactors ⊆ {2,19,181,d}) (square : ¬ d*d ∣ n) :
    ∃ i j k l : ℕ, l < 2 ∧ n = 2^(2*i+1)*19^j*181^k*d^l := by
  have nz : n ≠ 0 := by omega
  have dp : d.Prime := by rcases choice with rfl | rfl <;> norm_num
  have dl : n.factorization d < 2 := by
    by_contra! he
    exact square (by simpa only [pow_two] using (dp.pow_dvd_iff_le_factorization nz).mpr he)
  have decomp : n = 2^(n.factorization 2) * 19^(n.factorization 19) *
      181^(n.factorization 181) * d^(n.factorization d) := by
    calc
      n = ∏ r ∈ n.primeFactors, r ^ n.factorization r := Nat.prod_primeFactors_pow_factorization nz
      _ = ∏ r ∈ ({2,19,181,d} : Finset ℕ), r ^ n.factorization r := by
        apply Finset.prod_subset support
        intro r _ outside
        have z : n.factorization r = 0 := by
          by_contra ne
          exact outside (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr ne)
        simp [z]
      _ = _ := by rcases choice with rfl | rfl <;> simp [Finset.prod_insert] <;> ring
  have nineteen := (by decide : 19 ≡ 1 [MOD 3]).pow (n.factorization 19)
  have one81 := (by decide : 181 ≡ 1 [MOD 3]).pow (n.factorization 181)
  have donor := (show d ≡ 1 [MOD 3] by rcases choice with rfl | rfl <;> decide).pow (n.factorization d)
  rcases Nat.even_or_odd (n.factorization 2) with even | ⟨i, hi⟩
  · obtain ⟨i, hi⟩ := even
    have two : 2^(n.factorization 2) ≡ 1 [MOD 3] := by
      rw [show n.factorization 2=2*i by omega, pow_mul]
      simpa using (by decide : 2^2 ≡ 1 [MOD 3]).pow i
    have all := ((two.mul nineteen).mul one81).mul donor
    rw [← decomp] at all
    have h1 : n ≡ 1 [MOD 3] := by simpa only [one_pow, one_mul] using all
    change n%3=1 at h1
    omega
  · exact ⟨i, n.factorization 19, n.factorization 181, n.factorization d, dl, by
      simpa only [hi] using decomp⟩

/-- Removing the primes 3 and q, and the possible 7 and 13, leaves only one
possible small donor in the prime factorization of a root's successor. -/
theorem residual_forest_shape {a k h q u : ℕ} {S : Finset ℕ}
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : u * (∏ p ∈ S, (1+p)) = (2*(2^a*(19^k*181^h))) * ∏ p ∈ S, p)
    (special : ∀ p ∈ S, p%3=2 → p=q)
    (usedq : ∀ p ∈ S, ¬ q ∣ 1+p) (used3 : ∀ p ∈ S, p≠q → ¬ 3 ∣ 1+p) :
    let R := S.filter (fun p => p ≠ 3 ∧ p ≠ q ∧ p ≠ 7 ∧ p ≠ 13)
    let d := if 13 ∈ S then 13 else 7
    ∀ r ∈ R.filter (fun r => ∀ s ∈ R, ¬s ∣ r+1), 13 < r ∧
      ∃ i j k l : ℕ, l < 2 ∧ r+1 = 2^(2*i+1)*19^j*181^k*d^l := by
  classical
  let R := S.filter (fun p => p ≠ 3 ∧ p ≠ q ∧ p ≠ 7 ∧ p ≠ 13)
  let d := if 13 ∈ S then 13 else 7
  change ∀ r ∈ R.filter _, 13 < r ∧ ∃ i j k l : ℕ, l < 2 ∧ r+1 = 2^(2*i+1)*19^j*181^k*d^l
  have dcase : d=7 ∨ d=13 := by dsimp [d]; split <;> simp
  have dp : d.Prime := by rcases dcase with e | e <;> rw [e] <;> norm_num
  have dcop : d.Coprime (2*(19*181)) := by rcases dcase with e | e <;> rw [e] <;> decide
  have cap := capacity primes balance
  intro r hr
  obtain ⟨rR, root⟩ := mem_filter.mp hr
  obtain ⟨rs, r3, rq, r7, r13⟩ := mem_filter.mp rR
  have rp := primes r rs
  have r2 : r≠2 := by intro eq; exact rq (special r rs (by omega))
  have rn3 : ¬3 ∣ r := fun dv => r3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp dv).symm
  have rem : r%3=1 := by
    have h2 : r%3≠2 := fun he => rq (special r rs he)
    omega
  have odd := rp.odd_of_ne_two r2
  have large : 13 < r := by have := rp.two_le; obtain ⟨t, ht⟩ := odd; omega
  have shift : r+1 ∣ ∏ p ∈ S, (1+p) := by
    simpa only [Nat.add_comm r 1] using Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) rs
  refine ⟨large, smooth_successor_shape (by omega) dcase ?_ ?_⟩
  · intro s hs
    have sp := Nat.prime_of_mem_primeFactors hs
    have sd := Nat.dvd_of_mem_primeFactors hs
    by_contra outside
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at outside
    obtain ⟨s2,s19,s181,nd⟩ := outside
    have sc : s.Coprime (2*(19*181)) := by
      rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
      exact ⟨(Nat.coprime_primes sp Nat.prime_two).mpr s2,
        (Nat.coprime_primes sp (by norm_num : Nat.Prime 19)).mpr s19,
        (Nat.coprime_primes sp (by norm_num : Nat.Prime 181)).mpr s181⟩
    have inS := (cap s sp sc).1 ((sd.trans shift).mul_left u)
    have s3 : s≠3 := fun eq => used3 r rs rq (eq ▸ (Nat.add_comm r 1 ▸ sd))
    have sq : s≠q := fun eq => usedq r rs (eq ▸ (Nat.add_comm r 1 ▸ sd))
    by_cases thirteen : 13 ∈ S
    · have s13 : s≠13 := by simpa [d, thirteen] using nd
      have s7 : s≠7 := by
        rintro rfl
        have other : 7 ∣ 1+13 := by decide
        exact (cap 7 (by norm_num) (by decide)).2
          ((two_shifts rs thirteen r13 (Nat.add_comm r 1 ▸ sd) other).mul_left u)
      exact root s (mem_filter.mpr ⟨inS,s3,sq,s7,s13⟩) sd
    · have s7 : s≠7 := by simpa [d, thirteen] using nd
      have s13 : s≠13 := fun e => thirteen (e ▸ inS)
      exact root s (mem_filter.mpr ⟨inS,s3,sq,s7,s13⟩) sd
  · intro square
    exact (cap d dp dcop).2 ((square.trans shift).mul_left u)

/- Rational normalization as in the parent, now with arbitrary odd exponents. -/
private theorem general_balance_ratio {a c U : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hpos : ∀ p ∈ S, 0 < p)
    (hbal : ((2^a+1)*U) * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    (1 + 1/(2 : ℚ)^a) * ((U : ℚ)/c) * (∏ p ∈ S, (1+1/(p : ℚ))) = 2 := by
  have h : ((2 : ℚ)^a+1)*(U : ℚ)*(∏ p ∈ S, (1+(p : ℚ))) =
      2*((2 : ℚ)^a*(c : ℚ))*(∏ p ∈ S, (p : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_prod] using congrArg (Nat.cast : ℕ → ℚ) hbal
  have hp : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hq : (∏ p ∈ S, (1+1/(p : ℚ))) =
      (∏ p ∈ S, (1+(p : ℚ))) / (∏ p ∈ S, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hn : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    field_simp [hn]; ring
  rw [hq]
  have hn : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have ha : (2 : ℚ)^a ≠ 0 := by positivity
  field_simp [hp.ne',hn,ha]; linear_combination h

private theorem core_ratio {a k h : ℕ} {S : Finset ℕ} (ha : 0 < a) (hk : 0 < k) (hh : 0 < h)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    (1+1/(2:ℚ)^a)*(1+1/(19:ℚ)^k)*(1+1/(181:ℚ)^h)*(∏ p ∈ S, (1+1/(p:ℚ))) = 2 := by
  have p19 : Nat.Prime 19 := by norm_num
  have p181 : Nat.Prime 181 := by norm_num
  have n19 : (19:ℕ)^k ≠ 0 := by positivity
  have n181 : (181:ℕ)^h ≠ 0 := by positivity
  have odd : Odd (19^k*181^h : ℕ) := ((by decide : Odd 19).pow).mul ((by decide : Odd 181).pow)
  have core : (∏ q ∈ (19^k*181^h : ℕ).primeFactors, (1+q^(19^k*181^h : ℕ).factorization q)) =
      (1+19^k)*(1+181^h) := by
    rw [Nat.primeFactors_mul n19 n181, Nat.primeFactors_prime_pow hk.ne' p19,
      Nat.primeFactors_prime_pow hh.ne' p181, Finset.singleton_union, Finset.prod_pair (by decide : (19:ℕ)≠181)]
    simp [Nat.factorization_mul n19 n181, p19.factorization_pow, p181.factorization_pow]
  dsimp only at balance
  rw [Core19181.sigma_power_two_times ha odd (by positivity),core] at balance
  have ratio := general_balance_ratio (by positivity : (19^k*181^h : ℕ) ≠ 0)
    (fun p hp => (primes p hp).pos) balance
  push_cast at ratio
  have index : (1+1/(19:ℚ)^k)*(1+1/(181:ℚ)^h) =
      ((1+19^k)*(1+181^h))/(19^k*181^h) := by field_simp; ring
  rw [mul_assoc (1+1/(2:ℚ)^a) (1+1/(19:ℚ)^k), index]
  exact ratio

private theorem core_ratio_upper {a k h : ℕ} (ha : 16 ≤ a) (hk : 2 ≤ k) (hh : 2 ≤ h) :
    (1+1/(2:ℚ)^a)*(1+1/(19:ℚ)^k)*(1+1/(181:ℚ)^h) ≤ 1003/1000 := by
  calc
    _ ≤ (1+1/(2:ℚ)^16)*(1+1/(19:ℚ)^2)*(1+1/(181:ℚ)^2) := by gcongr <;> norm_num
    _ ≤ _ := by norm_num

private theorem small_prime_product (S : Finset ℕ) {q : ℕ} (hq : 16385 ≤ q) :
    let R := S.filter (fun p => p ≠ 3 ∧ p ≠ q ∧ p ≠ 7 ∧ p ≠ 13)
    let d := if 13 ∈ S then 13 else 7
    (∏ p ∈ S \ R, (1+1/(p:ℚ))) ≤ (4/3)*(16386/16385)*(8/7)*(if d=13 then 14/13 else 1) := by
  classical
  intro R d
  let f := fun p : ℕ => (1+1/(p:ℚ))
  have one (p : ℕ) : 1 ≤ f p := by dsimp [f]; linarith [show 0 ≤ 1/(p:ℚ) by positivity]
  have qlarge : (16385:ℚ) ≤ q := by exact_mod_cast hq
  have fq : f q ≤ 16386/16385 := by
    dsimp [f]
    have step : 1/(q:ℚ) ≤ 1/16385 := one_div_le_one_div_of_le (by norm_num) qlarge
    linarith
  have qr3 : q ≠ 3 := by omega
  have qr7 : q ≠ 7 := by omega
  have qr13 : q ≠ 13 := by omega
  by_cases hh : 13 ∈ S
  · have sub : S \ R ⊆ ({3,q,7,13} : Finset ℕ) := by
      intro p hp
      obtain ⟨hm,absent⟩ := mem_sdiff.mp hp
      simp only [R,mem_filter,hm,true_and] at absent
      simp only [mem_insert,mem_singleton]
      tauto
    have step := prod_le_prod_of_subset_of_one_le (f := f) sub (fun p _ => zero_le_one.trans (one p))
      (fun p _ _ => one p)
    simp [Finset.prod_insert,qr7,qr13,Ne.symm qr3] at step
    change (∏ p ∈ S \ R, f p) ≤ _
    apply step.trans
    norm_num [f,d,hh] at fq ⊢
    linarith
  · have sub : S \ R ⊆ ({3,q,7} : Finset ℕ) := by
      intro p hp
      obtain ⟨hm,absent⟩ := mem_sdiff.mp hp
      have ne : p≠13 := fun eq => hh (eq ▸ hm)
      simp only [R,mem_filter,hm,true_and] at absent
      simp only [mem_insert,mem_singleton]
      tauto
    have step := prod_le_prod_of_subset_of_one_le (f := f) sub (fun p _ => zero_le_one.trans (one p))
      (fun p _ _ => one p)
    simp [Finset.prod_insert,qr7,Ne.symm qr3] at step
    change (∏ p ∈ S \ R, f p) ≤ _
    apply step.trans
    norm_num [f,d,hh] at fq ⊢
    linarith

private theorem high_root_deficit (T : Finset ℕ) {d : ℕ} (choice : d=7 ∨ d=13)
    (roots : ∀ r ∈ T, r.Prime ∧ 13 < r ∧ ∃ i j k l : ℕ, l < 2 ∧
      r+1 = 2^(2*i+1)*19^j*181^k*d^l) :
    (4/3:ℚ)*(16386/16385)*(1003/1000)*(8/7)*(if d=13 then 14/13 else 1)*
      (∏ r ∈ T, (1+2/((r:ℚ)-1))) < 2 := by
  rcases choice with rfl | rfl
  · have bound := smooth_root_product T (by decide : 0 < 7) roots (by decide +kernel)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by norm_num)) (by decide +kernel)
  · have bound := smooth_root_product T (by decide : 0 < 13) roots (by decide +kernel)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by norm_num)) (by decide +kernel)

/-- For any two repeated powers of 19 and 181, an admissible binary exponent
cannot be divisible by four. The forest estimate is uniform in k, h and a. -/
theorem no_four_binary {a k h : ℕ} {S : Finset ℕ} (ha : 0 < a) (hk : 2 ≤ k) (hh : 2 ≤ h)
    (four : 4 ∣ a)
    (primes : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*(19^k*181^h))
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) : False := by
  classical
  have hp := fun p hs => (primes p hs).1
  obtain ⟨q,_,qp,_,_,qpow,_,uniq,qused,threeused⟩ := high_binary_supplier ha four hp balance
  have qbound : 16385 ≤ q := by have := qp.two_le; omega
  let R := S.filter (fun p => p ≠ 3 ∧ p ≠ q ∧ p ≠ 7 ∧ p ≠ 13)
  let T := R.filter (fun r => ∀ s ∈ R, ¬s ∣ r+1)
  let d := if 13 ∈ S then 13 else 7
  have dcase : d=7 ∨ d=13 := by dsimp [d]; split <;> simp
  have shape := residual_forest_shape hp balance uniq qused threeused
  have roots := high_root_deficit T dcase (fun r hr =>
    ⟨hp r (mem_filter.mp (mem_filter.mp hr).1).1, shape r hr⟩)
  have rS : R ⊆ S := filter_subset _ _
  have notcore {r : ℕ} (rs : r ∈ S) : r.Coprime (2*(19*181)) := by
    have proper := (primes r rs).2
    rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
    refine ⟨(Nat.coprime_primes (hp r rs) Nat.prime_two).mpr ?_,
      (Nat.coprime_primes (hp r rs) (by norm_num : Nat.Prime 19)).mpr ?_,
      (Nat.coprime_primes (hp r rs) (by norm_num : Nat.Prime 181)).mpr ?_⟩
    · rintro rfl; exact proper ((dvd_pow_self 2 ha.ne').mul_right _)
    · rintro rfl; exact proper (((dvd_pow_self 19 (by omega : k ≠ 0)).mul_right _).mul_left _)
    · rintro rfl; exact proper (((dvd_pow_self 181 (by omega : h ≠ 0)).mul_left _).mul_left _)
  have forest := Core19181Reflection.root_product (R := R)
    (fun r hr => ⟨hp r (rS hr), fun he => by
      subst r; exact (primes 2 (rS hr)).2 ((dvd_pow_self 2 ha.ne').mul_right _)⟩)
    (by
      intro r hr p pm s sm pd sd
      by_contra ne
      have cap := (capacity hp balance r (hp r (rS hr)) (notcore (rS hr))).2
      exact cap ((two_shifts (rS pm) (rS sm) ne (Nat.add_comm p 1 ▸ pd) (Nat.add_comm s 1 ▸ sd)).mul_left _))
  let F := fun p : ℕ => 1+1/(p:ℚ)
  let C := (1+1/(2:ℚ)^a)*(1+1/(19:ℚ)^k)*(1+1/(181:ℚ)^h)
  have exactIndex : C * (∏ p ∈ S, F p) = 2 := core_ratio ha (by omega) (by omega) hp balance
  rw [← prod_sdiff rS, ← mul_assoc] at exactIndex
  have bigIndex : C ≤ 1003/1000 := by
    have high := binary_high ha four hp balance
    exact core_ratio_upper (by omega) hk hh
  have pref := small_prime_product S qbound
  have coeff : C*(∏ p ∈ S \ R, F p) ≤ (4/3:ℚ)*(16386/16385)*(1003/1000)*(8/7)*
      (if d=13 then 14/13 else 1) := by
    calc
      _ ≤ (1003/1000:ℚ)*((4/3)*(16386/16385)*(8/7)*(if d=13 then 14/13 else 1)) := by
        apply mul_le_mul bigIndex pref
        · exact prod_nonneg (fun p _ => by change 0 ≤ 1+1/(p:ℚ); positivity)
        · norm_num
      _ = _ := by ring
  have capIndex : 2 ≤ (4/3:ℚ)*(16386/16385)*(1003/1000)*(8/7)*(if d=13 then 14/13 else 1)*
      (∏ r ∈ T, (1+2/((r:ℚ)-1))) := by
    calc
      2 = (C*(∏ p ∈ S \ R, F p))*(∏ p ∈ R, F p) := exactIndex.symm
      _ ≤ _ := by
        apply mul_le_mul coeff forest
        · exact prod_nonneg (fun p _ => by change 0 ≤ 1+1/(p:ℚ); positivity)
        · split <;> norm_num
  exact (not_lt_of_ge capIndex) roots

/-- The only remaining binary exponents are twice odd numbers whose divisors
are all 1 or 3 modulo 8. This uses the full arithmetic balance. -/
theorem binary_twice_odd {a k h : ℕ} {S : Finset ℕ} (ha : 3 ≤ a) (hk : 2 ≤ k) (hh : 2 ≤ h)
    (primes : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*(19^k*181^h))
    (balance : let b := 2^a * (19^k * 181^h)
               (∏ q ∈ b.primeFactors, (1+q^b.factorization q)) *
               (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) :
    a % 4 = 2 ∧ ∀ d : ℕ, d ∣ a/2 → d%8=1 ∨ d%8=3 := by
  rcases binary_classes ha (fun p hm => (primes p hm).1) balance with low | high
  · exact low
  · exact (no_four_binary (by omega) hk hh ((by decide : 4 ∣ 8192).trans high) primes balance).elim

/-- The exact binary exponent restriction for an actual unitary perfect number
with repeated odd part 19^k · 181^h. -/
theorem unitary_core_twice_odd {n k h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hk : 2 ≤ k) (hh : 2 ≤ h)
    (core : (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p^n.factorization p) = 19^k * 181^h) :
    n.factorization 2 % 4 = 2 ∧ ∀ d : ℕ, d ∣ n.factorization 2 / 2 → d%8=1 ∨ d%8=3 := by
  have split := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at split
  rw [core] at split
  obtain ⟨_, _, S, _, hp, eqn, repr, _⟩ := split
  have ha : 3 ≤ n.factorization 2 := by
    by_contra! hz
    have d19 : 19 ∣ n := by
      rw [repr]
      exact (((dvd_pow_self 19 (by omega : k ≠ 0)).mul_right (181^h)).mul_left (2^n.factorization 2)).mul_right _
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with he | he | he <;>
      rw [he] at d19 <;> norm_num at d19
  exact binary_twice_odd ha hk hh hp eqn

private theorem finite_of_binary_classes (k h : ℕ) (hk : 2 ≤ k) (hh : 2 ≤ h) :
    let c := 19^k*181^h
    let feasible := fun a : ℕ =>
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p
    {a : ℕ | (a % 4 = 2 ∧ ∀ d : ℕ, d ∣ a/2 → d%8=1 ∨ d%8=3) ∧ feasible a}.Finite →
      {a : ℕ | feasible a}.Finite := by
  dsimp only
  intro known
  apply known.subset
  intro a feasible
  refine ⟨?_, feasible⟩
  obtain ⟨ha, S, _, _, hp, eqn⟩ := feasible
  exact binary_twice_odd (by omega : 3 ≤ a) hk hh hp eqn

/-- One factor of 2 in h, and no odd prime factor of h below 41. -/
def H1 : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h → ¬ (k = 2 ∧ h = 2) →
    ((k % 4 = 2 ∧ Nat.Coprime 3710369067405 k) ∨ 256 ∣ k) → h % 4 = 2 → Nat.Coprime 3710369067405 h →
    let c := 19 ^ k * 181 ^ h
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             (a % 4 = 2 ∧ ∀ d : ℕ, d ∣ a/2 → d%8=1 ∨ d%8=3) ∧
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- At least eight factors of 2 in h. -/
def H2 : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h →
    ((k % 4 = 2 ∧ Nat.Coprime 3710369067405 k) ∨ 256 ∣ k) → 256 ∣ h →
    let c := 19 ^ k * 181 ^ h
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             (a % 4 = 2 ∧ ∀ d : ℕ, d ∣ a/2 → d%8=1 ∨ d%8=3) ∧
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7.H2 := by
  intro low_family high_family k h hk hh nonsquare
  by_cases ck : (k % 4 = 2 ∧ Nat.Coprime 3710369067405 k) ∨ 256 ∣ k
  · by_cases low : h % 4 = 2 ∧ Nat.Coprime 3710369067405 h
    · exact finite_of_binary_classes k h hk hh (low_family k h hk hh nonsquare ck low.1 low.2)
    by_cases high : 256 ∣ h
    · exact finite_of_binary_classes k h hk hh (high_family k h hk hh ck high)
    apply (Set.finite_empty : (∅ : Set ℕ).Finite).subset
    rintro a ⟨_, S, _, _, hp, eqn⟩
    exact ((allowed_h_refined (by omega : 0 < h) (fun p hm => (hp p hm).1) eqn).elim low high).elim
  · apply (Set.finite_empty : (∅ : Set ℕ).Finite).subset
    rintro a ⟨ha, S, _, _, hp, eqn⟩
    exact (ck (allowed_k_refined (by omega : 0 < a) (by omega : 0 < k)
      (fun p hm => (hp p hm).1) eqn)).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1
