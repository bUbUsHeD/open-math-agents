import OMAStatements.S_mo_217654

open OMA.S_mo_217654

theorem OMA.solution : type_of% @OMA.S_mo_217654.main := by
  intro n hn
  have hN : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
  have h8 : 8 ≤ 2 ^ (n + 2) := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hne : 2 ^ (n + 2) - 1 ≠ 0 := by omega
  have hle := Nat.pow_log_le_self 3 hne
  have hlt := Nat.lt_pow_succ_log_self (b := 3) (by norm_num) (2 ^ (n + 2) - 1)
  have hpos : 0 < Nat.log 3 (2 ^ (n + 2) - 1) := Nat.log_pos (by norm_num) (by omega)
  have hsucc : 3 ^ (Nat.log 3 (2 ^ (n + 2) - 1)).succ = 3 * 3 ^ Nat.log 3 (2 ^ (n + 2) - 1) := by
    rw [pow_succ]; ring
  have hbig : 2 ^ n < 3 ^ Nat.log 3 (2 ^ (n + 2) - 1) := by omega
  refine ⟨hpos, by omega, ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp ⟨_, h1, h2, h3⟩
  rw [Finset.mem_range] at hp
  unfold digit at h1 h2 h3
  have h2p : 0 < 2 ^ n := by positivity
  have hq : p / 2 ^ n < 4 := by
    rw [Nat.div_lt_iff_lt_mul h2p]; omega
  have hdd : p / 2 ^ (n + 1) = p / 2 ^ n / 2 := by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  rw [hdd] at h2
  have hq0 : p / 2 ^ n = 0 := by
    interval_cases (p / 2 ^ n) <;> omega
  have hpl : p < 2 ^ n := by
    rcases Nat.div_eq_zero_iff.mp hq0 with h | h
    · omega
    · exact h
  have h3p : 0 < 3 ^ Nat.log 3 (2 ^ (n + 2) - 1) := by positivity
  have hd : 1 ≤ p / 3 ^ Nat.log 3 (2 ^ (n + 2) - 1) := by
    by_contra hc
    have : p / 3 ^ Nat.log 3 (2 ^ (n + 2) - 1) = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le hc)
    rw [this] at h3
    simp at h3
  have := (Nat.le_div_iff_mul_le h3p).mp hd
  omega
