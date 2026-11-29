import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7

/-!
For the repeated odd part 19^k · 181^h, every prime outside {2, 19, 181}
occurs at most once on the right of the unitary divisor sum equation.
The factor 181^h + 1 and the factors p + 1 of simple primes on the left
must respect that multiplicity. The five contradictions below leave
h ≡ 2 or 10 modulo 12, or 32 ∣ h.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1

open Finset

private theorem odd_multiple_factor {d h : ℕ} (residue : h % (2 * d) = d) :
    (181 : ℕ) ^ d + 1 ∣ 181 ^ h + 1 := by
  have exponent : d * (2 * (h / (2 * d)) + 1) = h := calc
    _ = d + (2 * d) * (h / (2 * d)) := by ring
    _ = h := by simpa only [residue] using Nat.mod_add_div h (2 * d)
  have odd : Odd (2 * (h / (2 * d)) + 1) := ⟨_, rfl⟩
  simpa only [one_pow, ← pow_mul, exponent] using
    odd.nat_add_dvd_pow_add_pow ((181 : ℕ) ^ d) 1

private theorem factor_181_dvd (a k h : ℕ) (hh : 0 < h) :
    let b := 2 ^ a * (19 ^ k * 181 ^ h)
    181 ^ h + 1 ∣ ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q) := by
  let b : ℕ := 2 ^ a * (19 ^ k * 181 ^ h)
  have prime19 : Nat.Prime 19 := by decide
  have prime181 : Nat.Prime 181 := by decide
  have mem : 181 ∈ b.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨prime181, ?_, ?_⟩
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self 181 hh.ne') _) _
    · dsimp [b]
      positivity
  have val : b.factorization 181 = h := by
    dsimp only [b]
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.prime_two.factorization_pow, prime19.factorization_pow, prime181.factorization_pow] <;>
      norm_num [Finsupp.add_apply, Finsupp.single_apply]
  simpa only [val, Nat.add_comm 1 (181 ^ h)] using
    Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ b.factorization q) mem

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

theorem exponent_classes {a k h : ℕ} {S : Finset ℕ} (hh : 0 < h)
    (primes : ∀ p ∈ S, Nat.Prime p)
    (balance : let b := 2 ^ a * (19 ^ k * 181 ^ h)
               (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) *
                 (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p) :
    (h % 12 = 2 ∨ h % 12 = 10) ∨ 32 ∣ h := by
  let b : ℕ := 2 ^ a * (19 ^ k * 181 ^ h)
  let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
  let shifts := ∏ p ∈ S, (1 + p)
  have source : 181 ^ h + 1 ∣ u := factor_181_dvd a k h hh
  have seed {p d : ℕ} (residue : h % (2 * d) = d) (hp : p ∣ 181 ^ d + 1) : p ∣ u :=
    hp.trans ((odd_multiple_factor residue).trans source)
  have capacity (r : ℕ) (hr : r.Prime) (hc : r.Coprime (2 * (19 * 181))) :
      (r ∣ u * shifts → r ∈ S) ∧ ¬ r * r ∣ u * shifts := by
    obtain ⟨h2, hrest⟩ := Nat.coprime_mul_iff_right.mp hc
    obtain ⟨h19, h181⟩ := Nat.coprime_mul_iff_right.mp hrest
    have cop : r.Coprime (2 * b) :=
      h2.mul_right ((h2.pow_right a).mul_right ((h19.pow_right k).mul_right (h181.pow_right h)))
    exact simple_multiplicity primes hr cop balance
  have shift {p : ℕ} (hp : p ∈ S) : 1 + p ∣ shifts :=
    Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q) hp
  have force {p : ℕ} (hp : p.Prime) (hc : p.Coprime (2 * (19 * 181))) (hd : p ∣ u) : p ∈ S :=
    (capacity p hp hc).1 (hd.mul_right shifts)
  have follow {p q : ℕ} (hp : p.Prime) (hc : p.Coprime (2 * (19 * 181)))
      (hq : q ∈ S) (hd : p ∣ 1 + q) : p ∈ S :=
    (capacity p hp hc).1 ((hd.trans (shift hq)).mul_left u)
  have no_square {r p : ℕ} (hr : r.Prime) (hc : r.Coprime (2 * (19 * 181)))
      (hp : p ∈ S) (hd : r * r ∣ 1 + p) : False :=
    (capacity r hr hc).2 ((hd.trans (shift hp)).mul_left u)

  -- 181 + 1 supplies 7 and 13. The simple prime 13 supplies 7 again.
  have odd_excluded : h % 2 ≠ 1 := by
    intro res
    have p13 : 13 ∈ S := force (by decide) (by decide) (seed (d := 1) res (by decide))
    have from181 : 7 ∣ u := seed (d := 1) res (by decide)
    have from13 : 7 ∣ shifts := (show 7 ∣ 1 + (13 : ℕ) by decide).trans (shift p13)
    exact (capacity 7 (by decide) (by decide)).2 (mul_dvd_mul from181 from13)
  -- Each of the two forced primes supplies 7.
  have four_excluded : h % 8 ≠ 4 := by
    intro res
    have p : 1777 ∈ S := force (by decide +kernel) (by decide) (seed (d := 4) res (by decide))
    have q : 301993 ∈ S := force (by decide +kernel) (by decide) (seed (d := 4) res (by decide))
    have sub : ({1777, 301993} : Finset ℕ) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact p
      · rwa [Finset.mem_singleton.mp hx]
    have both := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1 + x) sub
    rw [Finset.prod_pair (by decide : (1777 : ℕ) ≠ 301993)] at both
    have twice : 7 * 7 ∣ shifts :=
      (show 7 * 7 ∣ (1 + 1777) * (1 + 301993 : ℕ) by decide).trans both
    exact (capacity 7 (by decide) (by decide)).2 (twice.mul_left u)
  -- 17 + 1 contains 3 squared. 241 + 1 contains 11 squared.
  have eight_excluded : h % 16 ≠ 8 := by
    intro res
    have p : 17 ∈ S := force (by decide) (by decide) (seed (d := 8) res (by decide))
    exact no_square (r := 3) (by decide) (by decide) p (by decide)
  have six_excluded : h % 12 ≠ 6 := by
    intro res
    have p : 241 ∈ S := force (by decide) (by decide) (seed (d := 6) res (by decide))
    exact no_square (r := 11) (by decide) (by decide) p (by decide)
  -- The forced prime 6113 leads to 1019, then 17.
  have sixteen_excluded : h % 32 ≠ 16 := by
    intro res
    have p6113 : 6113 ∈ S := force (by decide +kernel) (by decide) (seed (d := 16) res (by decide))
    have p1019 : 1019 ∈ S := follow (by decide +kernel) (by decide) p6113 (by decide)
    have p17 : 17 ∈ S := follow (by decide) (by decide) p1019 (by decide)
    exact no_square (r := 3) (by decide) (by decide) p17 (by decide)
  have cover : ∀ i : Fin 96,
      i.val % 2 ≠ 1 → i.val % 8 ≠ 4 → i.val % 16 ≠ 8 → i.val % 12 ≠ 6 → i.val % 32 ≠ 16 →
      (i.val % 12 = 2 ∨ i.val % 12 = 10) ∨ i.val % 32 = 0 := by decide +kernel
  have at_h := cover ⟨h % 96, Nat.mod_lt _ (by decide)⟩
  simp only [Fin.val_mk, Nat.mod_mod_of_dvd h (by decide : 2 ∣ 96),
    Nat.mod_mod_of_dvd h (by decide : 8 ∣ 96), Nat.mod_mod_of_dvd h (by decide : 16 ∣ 96),
    Nat.mod_mod_of_dvd h (by decide : 12 ∣ 96), Nat.mod_mod_of_dvd h (by decide : 32 ∣ 96)] at at_h
  rcases at_h odd_excluded four_excluded eight_excluded six_excluded sixteen_excluded with small | large
  · exact Or.inl small
  · exact Or.inr (Nat.dvd_of_mod_eq_zero large)

/-- The exponents equal to 2 or 10 modulo 12. -/
def H1 : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h → ¬ (k = 2 ∧ h = 2) → (h % 12 = 2 ∨ h % 12 = 10) →
    let c := 19 ^ k * 181 ^ h
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- The exponents divisible by 32. -/
def H2 : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h → 32 ∣ h →
    let c := 19 ^ k * 181 ^ h
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7.H2 := by
  intro low_exponents high_exponents k h hk hh nonsquare
  by_cases small : h % 12 = 2 ∨ h % 12 = 10
  · exact low_exponents k h hk hh nonsquare small
  by_cases large : 32 ∣ h
  · exact high_exponents k h hk hh large
  apply (Set.finite_empty : (∅ : Set ℕ).Finite).subset
  rintro a ⟨_, S, _, _, hp, balance⟩
  rcases exponent_classes (a := a) (k := k) (h := h) (by omega)
      (fun p pm => (hp p pm).1) balance with alt | alt
  · exact (small alt).elim
  · exact (large alt).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1
