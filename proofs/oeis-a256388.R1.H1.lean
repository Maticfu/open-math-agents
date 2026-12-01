import OMAReductions.R_oeis_a256388_R1

/-!
# A256388, the odd case

For odd `n`, a prime `p > n` has both `p - n` and `p + n` semiprime exactly when
`p = n + 4` and `n + 2`, `n + 4` are prime.  Indeed `p` is odd, so `p - n = 2a` and
`p + n = 2b` with `a`, `b` prime; since `b - a = n` is odd, `a = 2`.
-/

namespace ProofA256388

open OMA.S_oeis_a256388

/-- `Ω (2 * a) = 2` forces `a` to be prime. -/
lemma prime_of_two_mul {a : ℕ}
    (h : ArithmeticFunction.cardFactors (2 * a) = 2) : a.Prime := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at h
  have h2 : ArithmeticFunction.cardFactors 2 = 1 :=
    ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr Nat.prime_two
  have hmul := ArithmeticFunction.cardFactors_mul (m := 2) (n := a) (by norm_num) ha0
  rw [hmul, h2] at h
  exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (by omega)

/-- For odd `n`, the only prime in `primesFor n` is `n + 4`, and it is there iff
`n + 2` and `n + 4` are prime. -/
lemma odd_key {n p : ℕ} (hn : Odd n) (hp : p ∈ primesFor n) :
    p = n + 4 ∧ (n + 2).Prime ∧ (n + 4).Prime := by
  simp only [primesFor, Set.mem_ofPred_eq] at hp
  obtain ⟨hpp, hnp, hsub, hadd⟩ := hp
  have hp_ne_two : p ≠ 2 := by
    intro hp2
    have hn1 : n = 1 := by
      rcases hn with ⟨k, hk⟩
      omega
    subst hn1
    rw [hp2] at hsub
    simp at hsub
  have hpo : Odd p := hpp.odd_of_ne_two hp_ne_two
  obtain ⟨ka, hka⟩ := hn
  obtain ⟨kp, hkp⟩ := hpo
  obtain ⟨a, ha⟩ : ∃ a, p - n = 2 * a := by
    refine ⟨kp - ka, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, p + n = 2 * b := by
    refine ⟨kp + ka + 1, by omega⟩
  rw [ha] at hsub
  rw [hb] at hadd
  have ha_prime : a.Prime := prime_of_two_mul hsub
  have hb_prime : b.Prime := prime_of_two_mul hadd
  have ha_two : 2 ≤ a := ha_prime.two_le
  have hb_two : 2 ≤ b := hb_prime.two_le
  have hsum : p = a + b := by omega
  have hdiff : n = b - a := by omega
  have hb_gt_a : a < b := by omega
  have hb_odd : Odd b := by
    rcases hb_prime.eq_two_or_odd' with hb2 | hbo
    · omega
    · exact hbo
  rcases ha_prime.eq_two_or_odd' with ha2 | hao
  · subst ha2
    have hb_eq : b = n + 2 := by omega
    have hp_eq : p = n + 4 := by omega
    refine ⟨hp_eq, ?_, ?_⟩
    · simpa [hb_eq] using hb_prime
    · simpa [hp_eq] using hpp
  · have hn_even : Even n := by
      rw [hdiff]
      exact Nat.Odd.sub_odd hb_odd hao
    rcases hn_even with ⟨l, hl⟩
    omega

end ProofA256388

open OMA.S_oeis_a256388

theorem OMA.solution : OMA.R_oeis_a256388_R1.H1 := by
  intro n hn
  unfold A T
  constructor
  · rintro ⟨-, hc⟩
    obtain ⟨p, hp_eq⟩ := Set.ncard_eq_one.mp hc
    have hp : p ∈ primesFor n := by
      rw [hp_eq]
      exact Set.mem_singleton p
    obtain ⟨-, hp2, hp4⟩ := ProofA256388.odd_key hn hp
    exact ⟨hp2, by simpa [show n + 2 + 2 = n + 4 by omega] using hp4⟩
  · rintro ⟨hp2, hp4⟩
    have hp4' : (n + 4).Prime := by
      simpa [show n + 2 + 2 = n + 4 by omega] using hp4
    have hn1 : 1 ≤ n := by
      rcases hn with ⟨k, hk⟩
      omega
    refine ⟨hn1, ?_⟩
    have hset : primesFor n = {n + 4} := by
      ext p
      constructor
      · intro hp
        have h := ProofA256388.odd_key hn hp
        rw [h.1]
        exact Set.mem_singleton _
      · intro hp
        rw [Set.mem_singleton_iff] at hp
        subst hp
        simp only [primesFor, Set.mem_ofPred_eq]
        refine ⟨hp4', by omega, ?_, ?_⟩
        · have h4 : (n + 4) - n = 4 := by omega
          rw [h4]
          have hpow : (4 : ℕ) = 2 ^ 2 := by norm_num
          rw [hpow]
          exact ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two
        · have h2n : (n + 4) + n = 2 * (n + 2) := by ring
          rw [h2n]
          rw [ArithmeticFunction.cardFactors_mul (by norm_num) (by omega)]
          rw [show ArithmeticFunction.cardFactors 2 = 1 from
            ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr Nat.prime_two]
          rw [show ArithmeticFunction.cardFactors (n + 2) = 1 from
            ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hp2]
    rw [hset]
    simp
