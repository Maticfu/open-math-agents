import OMAReductions.R_oeis_a223732_R2

open OMA.S_oeis_a223732

private def allLt (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => P k && allLt P k

private lemma allLt_spec (P : ℕ → Bool) :
    ∀ n, allLt P n = true → ∀ k, k < n → P k = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    simp only [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact allLt_spec P n h.2 k hlt
    · exact h.1

private def isValidRep (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  Nat.ble 1 t.1 && Nat.ble t.1 t.2.1 && Nat.ble t.2.1 t.2.2 &&
  Nat.beq (t.1 * t.1 + t.2.1 * t.2.1 + t.2.2 * t.2.2) n &&
  Nat.beq (Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)) 1

private lemma mem_reps_of_isValidRep {n : ℕ} {t : ℕ × ℕ × ℕ}
    (h : isValidRep n t = true) : t ∈ reps n := by
  unfold isValidRep at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨Nat.lt_of_succ_le h1, h2, h3, ?_, h5⟩
  simpa only [sq] using h4

private lemma isValidRep_of_mem_reps {n : ℕ} {t : ℕ × ℕ × ℕ}
    (h : t ∈ reps n) : isValidRep n t = true := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  unfold isValidRep
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  refine ⟨⟨⟨⟨Nat.succ_le_of_lt h1, h2⟩, h3⟩, ?_⟩, h5⟩
  simpa only [sq] using h4

private def neTriple (t1 t2 : ℕ × ℕ × ℕ) : Bool :=
  !(Nat.beq t1.1 t2.1 && Nat.beq t1.2.1 t2.2.1 && Nat.beq t1.2.2 t2.2.2)

private lemma ne_of_neTriple {t1 t2 : ℕ × ℕ × ℕ}
    (h : neTriple t1 t2 = true) : t1 ≠ t2 := by
  rintro rfl
  simp [neTriple] at h

private def validTwo (n : ℕ) (p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Bool :=
  isValidRep n p.1 && isValidRep n p.2 && neTriple p.1 p.2

private lemma not_isTerm_of_validTwo {n : ℕ} {p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)}
    (h : validTwo n p = true) : ¬ IsTerm n := by
  unfold validTwo at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨h1, h2⟩, hne⟩
  have hm1 : p.1 ∈ reps n := mem_reps_of_isValidRep h1
  have hm2 : p.2 ∈ reps n := mem_reps_of_isValidRep h2
  have hneq : p.1 ≠ p.2 := ne_of_neTriple hne
  intro ⟨_, hcard⟩
  obtain ⟨t, ht⟩ := Set.encard_eq_one.mp hcard
  have e1 : p.1 = t := Set.mem_singleton_iff.mp (ht ▸ hm1)
  have e2 : p.2 = t := Set.mem_singleton_iff.mp (ht ▸ hm2)
  exact hneq (e1.trans e2.symm)

private lemma even_of_sq_mod_four {a : ℕ} (h : a ^ 2 % 4 = 0) : 2 ∣ a := by
  have hm : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases hm with h0 | h1 | h2 | h3
  · exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  · exfalso
    have hsq : a ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, h1]
    omega
  · exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  · exfalso
    have hsq : a ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, h3]
    omega

private lemma not_isTerm_of_mod_four {n : ℕ} (h4 : n % 4 = 0) : ¬ IsTerm n := by
  intro ⟨_, hcard⟩
  obtain ⟨⟨x, y, z⟩, hset⟩ := Set.encard_eq_one.mp hcard
  have hmem : (x, y, z) ∈ reps n := hset.symm ▸ Set.mem_singleton (x, y, z)
  rcases hmem with ⟨_, _, _, hsum, hgcd⟩
  simp only [Prod.fst, Prod.snd] at hsum hgcd
  have hsq : ∀ a : ℕ, a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
    intro a
    have hm : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases hm with h | h | h | h
    · left; rw [sq, Nat.mul_mod, h]
    · right; rw [sq, Nat.mul_mod, h]
    · left; rw [sq, Nat.mul_mod, h]
    · right; rw [sq, Nat.mul_mod, h]
  have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := by rw [hsum]; exact h4
  rw [Nat.add_mod, Nat.add_mod (x ^ 2) (y ^ 2) 4] at hmod
  have hxyz : x ^ 2 % 4 = 0 ∧ y ^ 2 % 4 = 0 ∧ z ^ 2 % 4 = 0 := by
    rcases hsq x with hx | hx <;> rcases hsq y with hy | hy <;>
      rcases hsq z with hz | hz <;> (rw [hx, hy, hz] at hmod; omega)
  have h2x : 2 ∣ x := even_of_sq_mod_four hxyz.1
  have h2y : 2 ∣ y := even_of_sq_mod_four hxyz.2.1
  have h2z : 2 ∣ z := even_of_sq_mod_four hxyz.2.2
  have h2 : 2 ∣ Nat.gcd x (Nat.gcd y z) := Nat.dvd_gcd h2x (Nat.dvd_gcd h2y h2z)
  have h2' : 2 ∣ 1 := hgcd ▸ h2
  exact absurd (Nat.le_of_dvd (by omega) h2') (by omega)

private lemma not_isTerm_of_mod_eight {n : ℕ} (h8 : n % 8 = 7) : ¬ IsTerm n := by
  intro ⟨_, hcard⟩
  obtain ⟨⟨x, y, z⟩, hset⟩ := Set.encard_eq_one.mp hcard
  have hmem : (x, y, z) ∈ reps n := hset.symm ▸ Set.mem_singleton (x, y, z)
  rcases hmem with ⟨_, _, _, hsum, _⟩
  simp only [Prod.fst, Prod.snd] at hsum
  have hsq : ∀ a : ℕ, a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
    intro a
    have hm : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨
        a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
    rcases hm with h | h | h | h | h | h | h | h
    · left; rw [sq, Nat.mul_mod, h]
    · right; left; rw [sq, Nat.mul_mod, h]
    · right; right; rw [sq, Nat.mul_mod, h]
    · right; left; rw [sq, Nat.mul_mod, h]
    · left; rw [sq, Nat.mul_mod, h]
    · right; left; rw [sq, Nat.mul_mod, h]
    · right; right; rw [sq, Nat.mul_mod, h]
    · right; left; rw [sq, Nat.mul_mod, h]
  have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 7 := by rw [hsum]; exact h8
  rw [Nat.add_mod, Nat.add_mod (x ^ 2) (y ^ 2) 8] at hmod
  rcases hsq x with hx | hx | hx <;> rcases hsq y with hy | hy | hy <;>
    rcases hsq z with hz | hz | hz <;> (rw [hx, hy, hz] at hmod; omega)

private def decZ (rem : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | fuel + 1, z =>
    if Nat.ble (z * z) rem then z
    else decZ rem fuel (z - 1)

private def scanYZ (x rem : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ → ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  | 0, _, _, cnt, t1 => (cnt, t1, (0, 0, 0))
  | fuel + 1, y, z, cnt, t1 =>
    if Nat.ble y z then
      let s := y * y + z * z
      if Nat.ble s rem then
        if Nat.beq s rem then
          if Nat.beq (Nat.gcd x (Nat.gcd y z)) 1 then
            if Nat.beq cnt 1 then (2, t1, (x, y, z))
            else scanYZ x rem fuel (y + 1) (z - 1) 1 (x, y, z)
          else scanYZ x rem fuel (y + 1) (z - 1) cnt t1
        else scanYZ x rem fuel (y + 1) z cnt t1
      else scanYZ x rem fuel y (z - 1) cnt t1
    else (cnt, t1, (0, 0, 0))

private def scanX (n : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  | 0, _, _, _, _ => ((0, 0, 0), (0, 0, 0))
  | fuel + 1, x, z0, cnt, t1 =>
    if Nat.ble (3 * x * x) n then
      let rem := n - x * x
      if Nat.beq (rem % 4) 3 then
        scanX n fuel (x + 1) z0 cnt t1
      else
        let z1 := decZ rem 55 z0
        let res := scanYZ x rem 55 x z1 cnt t1
        if Nat.beq res.1 2 then res.2
        else scanX n fuel (x + 1) z1 res.1 res.2.1
    else ((0, 0, 0), (0, 0, 0))

private def findTwo (n : ℕ) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  scanX n 32 1 54 0 (0, 0, 0)

private def checkN (n : ℕ) : Bool :=
  Nat.beq (n % 4) 0 || Nat.beq (n % 8) 7 || validTwo n (findTwo n)

private lemma not_isTerm_of_checkN {n : ℕ} (h : checkN n = true) : ¬ IsTerm n := by
  unfold checkN at h
  simp only [Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with (h4 | h8) | h2
  · exact not_isTerm_of_mod_four h4
  · exact not_isTerm_of_mod_eight h8
  · exact not_isTerm_of_validTwo h2

private lemma not_isTerm_range {lo len : ℕ}
    (h : allLt (fun k => checkN (lo + k)) len = true)
    {n : ℕ} (hlo : lo ≤ n) (hhi : n < lo + len) : ¬ IsTerm n := by
  have hk : n - lo < len := by omega
  have hchk := allLt_spec (fun k => checkN (lo + k)) len h (n - lo) hk
  have heq : lo + (n - lo) = n := by omega
  rw [heq] at hchk
  exact not_isTerm_of_checkN hchk

private def check793Triple (x y z : ℕ) : Bool :=
  !(isValidRep 793 (x, y, z)) || (Nat.beq x 6 && Nat.beq y 9 && Nat.beq z 26)

private def check793 : Bool :=
  allLt (fun x =>
    if Nat.ble 1 x then
      allLt (fun y =>
        if Nat.ble x y then
          allLt (fun z =>
            if Nat.ble y z then check793Triple x y z else true) 29
        else true) 20
    else true) 17

private lemma check793_true : check793 = true := by
  decide +kernel

private lemma isTerm_793 : IsTerm 793 := by
  refine ⟨by omega, Set.encard_eq_one.mpr ⟨(6, 9, 26), ?_⟩⟩
  ext ⟨x, y, z⟩
  simp only [Set.mem_singleton_iff]
  constructor
  · intro h
    have hval : isValidRep 793 (x, y, z) = true := isValidRep_of_mem_reps h
    rcases h with ⟨hx0, hxy, hyz, hsum, _⟩
    simp only [Prod.fst, Prod.snd] at hx0 hxy hyz hsum
    have hsum' : x * x + y * y + z * z = 793 := by simpa only [sq] using hsum
    have hx17 : x < 17 := by
      by_contra hlt
      have h1 : 17 ≤ x := by omega
      have h2 : 17 * 17 ≤ x * x := Nat.mul_le_mul h1 h1
      have h3 : x * x ≤ y * y := Nat.mul_le_mul hxy hxy
      have h4 : y * y ≤ z * z := Nat.mul_le_mul hyz hyz
      omega
    have hy20 : y < 20 := by
      by_contra hlt
      have h1 : 20 ≤ y := by omega
      have h2 : 20 * 20 ≤ y * y := Nat.mul_le_mul h1 h1
      have h3 : y * y ≤ z * z := Nat.mul_le_mul hyz hyz
      omega
    have hz29 : z < 29 := by
      by_contra hlt
      have h1 : 29 ≤ z := by omega
      have h2 : 29 * 29 ≤ z * z := Nat.mul_le_mul h1 h1
      omega
    have h1 := allLt_spec _ 17 check793_true x hx17
    have hbx : Nat.ble 1 x = true := by simp only [Nat.ble_eq]; omega
    rw [if_pos hbx] at h1
    have h2 := allLt_spec _ 20 h1 y hy20
    have hby : Nat.ble x y = true := by simp only [Nat.ble_eq]; omega
    rw [if_pos hby] at h2
    have h3 := allLt_spec _ 29 h2 z hz29
    have hbz : Nat.ble y z = true := by simp only [Nat.ble_eq]; omega
    rw [if_pos hbz] at h3
    unfold check793Triple at h3
    rw [hval] at h3
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq] at h3
    rcases h3 with ⟨⟨rfl, rfl⟩, rfl⟩
    rfl
  · rintro h6
    rw [h6]
    exact mem_reps_of_isValidRep (by decide +kernel)

private lemma chunk0 : allLt (fun k => checkN (794 + k)) 200 = true := by decide +kernel
private lemma chunk1 : allLt (fun k => checkN (994 + k)) 200 = true := by decide +kernel
private lemma chunk2 : allLt (fun k => checkN (1194 + k)) 200 = true := by decide +kernel
private lemma chunk3 : allLt (fun k => checkN (1394 + k)) 200 = true := by decide +kernel
private lemma chunk4 : allLt (fun k => checkN (1594 + k)) 200 = true := by decide +kernel
private lemma chunk5 : allLt (fun k => checkN (1794 + k)) 200 = true := by decide +kernel
private lemma chunk6 : allLt (fun k => checkN (1994 + k)) 200 = true := by decide +kernel
private lemma chunk7 : allLt (fun k => checkN (2194 + k)) 200 = true := by decide +kernel
private lemma chunk8 : allLt (fun k => checkN (2394 + k)) 200 = true := by decide +kernel
private lemma chunk9 : allLt (fun k => checkN (2594 + k)) 200 = true := by decide +kernel
private lemma chunk10 : allLt (fun k => checkN (2794 + k)) 207 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a223732_R2.H1 := by
  refine ⟨isTerm_793, fun n hlo hhi => ?_⟩
  have hcases :
      (794 ≤ n ∧ n < 994) ∨ (994 ≤ n ∧ n < 1194) ∨ (1194 ≤ n ∧ n < 1394) ∨
      (1394 ≤ n ∧ n < 1594) ∨ (1594 ≤ n ∧ n < 1794) ∨ (1794 ≤ n ∧ n < 1994) ∨
      (1994 ≤ n ∧ n < 2194) ∨ (2194 ≤ n ∧ n < 2394) ∨ (2394 ≤ n ∧ n < 2594) ∨
      (2594 ≤ n ∧ n < 2794) ∨ (2794 ≤ n ∧ n < 3001) := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h
  · exact not_isTerm_range chunk0 h.1 h.2
  · exact not_isTerm_range chunk1 h.1 h.2
  · exact not_isTerm_range chunk2 h.1 h.2
  · exact not_isTerm_range chunk3 h.1 h.2
  · exact not_isTerm_range chunk4 h.1 h.2
  · exact not_isTerm_range chunk5 h.1 h.2
  · exact not_isTerm_range chunk6 h.1 h.2
  · exact not_isTerm_range chunk7 h.1 h.2
  · exact not_isTerm_range chunk8 h.1 h.2
  · exact not_isTerm_range chunk9 h.1 h.2
  · exact not_isTerm_range chunk10 h.1 h.2
