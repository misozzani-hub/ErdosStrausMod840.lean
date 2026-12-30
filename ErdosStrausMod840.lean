import Mathlib.Tactic

def ErdosStraus (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

theorem erdos_straus_even (k : ℕ) (hk : 0 < k) : ErdosStraus (2 * k) := by
  use k, 2 * k, 2 * k
  refine ⟨hk, by linarith, by linarith, ?_⟩
  have hk_q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  push_cast
  field_simp
  ring

theorem erdos_straus_mod4_eq3 (k : ℕ) (hk : 0 < k) : ErdosStraus (4 * k - 1) := by
  use k, 2 * k * (4 * k - 1), 2 * k * (4 * k - 1)
  have h1 : 1 ≤ 4 * k := by linarith
  have h2 : 0 < 4 * k - 1 := Nat.sub_pos_of_lt (by linarith)
  have h3 : 0 < 2 * k * (4 * k - 1) := Nat.mul_pos (by linarith) h2
  refine ⟨hk, h3, h3, ?_⟩
  have hk_q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have h4k_q : ((4 * k - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  field_simp
  norm_cast
  zify [h1]
  ring
theorem erdos_straus_mod8_eq5 (k : ℕ) (hk : 0 < k) : ErdosStraus (8 * k - 3) := by
  use 2 * k, k * (8 * k - 3), 2 * k * (8 * k - 3)
  have h1 : 3 ≤ 8 * k := by linarith
  have h2 : 0 < 8 * k - 3 := Nat.sub_pos_of_lt (by linarith)
  have h3 : 0 < k * (8 * k - 3) := Nat.mul_pos hk h2
  have h4 : 0 < 2 * k * (8 * k - 3) := Nat.mul_pos (by linarith) h2
  refine ⟨by linarith, h3, h4, ?_⟩
  have hk_q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have h8k_q : ((8 * k - 3 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  field_simp
  norm_cast
  zify [h1]
  ring
theorem erdos_straus_sieve_mod8 (n : ℕ) (hn : 2 ≤ n) (hmod : n % 8 ≠ 1) : ErdosStraus n := by
  have hdiv : n = 8 * (n / 8) + n % 8 := (Nat.div_add_mod n 8).symm
  have hlt : n % 8 < 8 := Nat.mod_lt n (by linarith)
  interval_cases h : n % 8
  · -- Caso 0: n = 8q = 2 * (4q)
    have h_eq : n = 2 * (4 * (n / 8)) := by linarith
    rw [h_eq]
    exact erdos_straus_even (4 * (n / 8)) (by linarith)
  · -- Caso 1: excluido por hipótesis hmod
    contradiction
  · -- Caso 2: n = 8q + 2 = 2 * (4q + 1)
    have h_eq : n = 2 * (4 * (n / 8) + 1) := by linarith
    rw [h_eq]
    exact erdos_straus_even (4 * (n / 8) + 1) (by linarith)
  · -- Caso 3: n = 8q + 3 = 4 * (2q + 1) - 1
    have h_eq : n = 4 * (2 * (n / 8) + 1) - 1 := by
      have : 1 ≤ 4 * (2 * (n / 8) + 1) := by linarith
      zify [this]
      linarith
    rw [h_eq]
    exact erdos_straus_mod4_eq3 (2 * (n / 8) + 1) (by linarith)
  · -- Caso 4: n = 8q + 4 = 2 * (4q + 2)
    have h_eq : n = 2 * (4 * (n / 8) + 2) := by linarith
    rw [h_eq]
    exact erdos_straus_even (4 * (n / 8) + 2) (by linarith)
  · -- Caso 5: n = 8q + 5 = 8 * (q + 1) - 3
    have h_eq : n = 8 * (n / 8 + 1) - 3 := by
      have : 3 ≤ 8 * (n / 8 + 1) := by linarith
      zify [this]
      linarith
    rw [h_eq]
    exact erdos_straus_mod8_eq5 (n / 8 + 1) (by linarith)
  · -- Caso 6: n = 8q + 6 = 2 * (4q + 3)
    have h_eq : n = 2 * (4 * (n / 8) + 3) := by linarith
    rw [h_eq]
    exact erdos_straus_even (4 * (n / 8) + 3) (by linarith)
  · -- Caso 7: n = 8q + 7 = 4 * (2q + 2) - 1
    have h_eq : n = 4 * (2 * (n / 8) + 2) - 1 := by
      have : 1 ≤ 4 * (2 * (n / 8) + 2) := by linarith
      zify [this]
      linarith
    rw [h_eq]
    exact erdos_straus_mod4_eq3 (2 * (n / 8) + 2) (by linarith)
    
  -- Teorema 5: Caso n = 3m (cubre n ≡ 9 mod 24)
theorem erdos_straus_mod3_eq0 (m : ℕ) (hm : 0 < m) : ErdosStraus (3 * m) := by
  use m, 6 * m, 6 * m
  refine ⟨hm, by linarith, by linarith, ?_⟩
  have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  push_cast
  field_simp
  ring

-- Teorema 6: Caso n = 3m - 1 (cubre n ≡ 17 mod 24)
theorem erdos_straus_mod3_eq2 (m : ℕ) (hm : 0 < m) : ErdosStraus (3 * m - 1) := by
  use m, 3 * m - 1, m * (3 * m - 1)
  have h1 : 1 ≤ 3 * m := by linarith
  have h2 : 0 < 3 * m - 1 := Nat.sub_pos_of_lt (by linarith)
  have h3 : 0 < m * (3 * m - 1) := Nat.mul_pos hm h2
  refine ⟨hm, h2, h3, ?_⟩
  have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have h3m_q : ((3 * m - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  field_simp
  norm_cast
  zify [h1]
  ring

-- Teorema 7: Criba Unificada Módulo 24 (Cobertura del 95.83%)
theorem erdos_straus_sieve_mod24 (n : ℕ) (hn : 2 ≤ n) (hmod : n % 24 ≠ 1) : ErdosStraus n := by
  have h3_lt : n % 3 < 3 := Nat.mod_lt n (by linarith)
  have h3_div : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  interval_cases h3 : n % 3
  · have h_eq : n = 3 * (n / 3) := by linarith
    rw [h_eq]
    exact erdos_straus_mod3_eq0 (n / 3) (by linarith)
  · by_cases h8 : n % 8 = 1
    · exfalso
      have h24_mod3 : (n % 24) % 3 = 1 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 3 ∣ 24), h3]
      have h24_mod8 : (n % 24) % 8 = 1 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 8 ∣ 24), h8]
      have r_lt : n % 24 < 24 := Nat.mod_lt n (by linarith)
      have r_val : n % 24 = 1 := by
        interval_cases r : n % 24 <;> norm_num at *
      exact hmod r_val
    · exact erdos_straus_sieve_mod8 n hn h8
  · have h_eq : n = 3 * (n / 3 + 1) - 1 := by
      have : 1 ≤ 3 * (n / 3 + 1) := by linarith
      zify [this]
      linarith
    rw [h_eq]
    exact erdos_straus_mod3_eq2 (n / 3 + 1) (by linarith)

-- Teorema 8: Caso n = 5m (cubre n ≡ 25 mod 120)
theorem erdos_straus_mod5_eq0 (m : ℕ) (hm : 0 < m) : ErdosStraus (5 * m) := by
  use 2 * m, 5 * m, 10 * m
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  push_cast
  field_simp
  ring

-- Teorema 9: Caso n = 120k + 73 (cubre n ≡ 73 mod 120)
theorem erdos_straus_mod120_eq73 (k : ℕ) : ErdosStraus (120 * k + 73) := by
  use 32 * k + 20, 4 * (120 * k + 73), 2 * (8 * k + 5) * (120 * k + 73)
  refine ⟨by linarith, by positivity, by positivity, ?_⟩
  have h1 : ((32 * k + 20 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have h2 : ((8 * k + 5 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have h3 : ((120 * k + 73 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  push_cast
  field_simp
  ring

-- Teorema 10: Caso n = 120k + 97 (cubre n ≡ 97 mod 120)
theorem erdos_straus_mod120_eq97 (k : ℕ) : ErdosStraus (120 * k + 97) := by
  use 30 * k + 25, 2 * (6 * k + 5) * (120 * k + 97), 2 * (30 * k + 25) * (120 * k + 97)
  refine ⟨by linarith, by positivity, by positivity, ?_⟩
  have h1 : ((30 * k + 25 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have h2 : ((6 * k + 5 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have h3 : ((120 * k + 97 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  push_cast
  field_simp
  ring

-- Teorema 11: Criba Unificada Módulo 120 (Cobertura del 98.33%)
theorem erdos_straus_sieve_mod120 (n : ℕ) (hn : 2 ≤ n) (hmod1 : n % 120 ≠ 1) (hmod49 : n % 120 ≠ 49) : ErdosStraus n := by
  have h5_lt : n % 5 < 5 := Nat.mod_lt n (by linarith)
  have h5_div : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
  interval_cases h5 : n % 5
  · -- Subcaso n % 5 = 0: n = 5 * (n / 5)
    have h_eq : n = 5 * (n / 5) := by linarith
    rw [h_eq]
    exact erdos_straus_mod5_eq0 (n / 5) (by linarith)
  · -- Subcaso n % 5 = 1: si n % 24 = 1 y n % 5 = 1, entonces n % 120 = 1
    by_cases h24 : n % 24 = 1
    · exfalso
      have h120_mod24 : (n % 120) % 24 = 1 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 24 ∣ 120), h24]
      have h120_mod5 : (n % 120) % 5 = 1 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 5 ∣ 120), h5]
      have r_lt : n % 120 < 120 := Nat.mod_lt n (by linarith)
      have r_val : n % 120 = 1 := by
        interval_cases r : n % 120 <;> norm_num at *
      exact hmod1 r_val
    · exact erdos_straus_sieve_mod24 n hn h24
  · -- Subcaso n % 5 = 2: si n % 24 = 1 y n % 5 = 2, entonces n % 120 = 97
    by_cases h24 : n % 24 = 1
    · have h120_mod24 : (n % 120) % 24 = 1 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 24 ∣ 120), h24]
      have h120_mod5 : (n % 120) % 5 = 2 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 5 ∣ 120), h5]
      have r_lt : n % 120 < 120 := Nat.mod_lt n (by linarith)
      have r_val : n % 120 = 97 := by
        interval_cases r : n % 120 <;> norm_num at *
      have h_eq : n = 120 * (n / 120) + 97 := by
        have := (Nat.div_add_mod n 120).symm
        linarith
      rw [h_eq]
      exact erdos_straus_mod120_eq97 (n / 120)
    · exact erdos_straus_sieve_mod24 n hn h24
  · -- Subcaso n % 5 = 3: si n % 24 = 1 y n % 5 = 3, entonces n % 120 = 73
    by_cases h24 : n % 24 = 1
    · have h120_mod24 : (n % 120) % 24 = 1 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 24 ∣ 120), h24]
      have h120_mod5 : (n % 120) % 5 = 3 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 5 ∣ 120), h5]
      have r_lt : n % 120 < 120 := Nat.mod_lt n (by linarith)
      have r_val : n % 120 = 73 := by
        interval_cases r : n % 120 <;> norm_num at *
      have h_eq : n = 120 * (n / 120) + 73 := by
        have := (Nat.div_add_mod n 120).symm
        linarith
      rw [h_eq]
      exact erdos_straus_mod120_eq73 (n / 120)
    · exact erdos_straus_sieve_mod24 n hn h24
  · -- Subcaso n % 5 = 4: si n % 24 = 1 y n % 5 = 4, entonces n % 120 = 49
    by_cases h24 : n % 24 = 1
    · exfalso
      have h120_mod24 : (n % 120) % 24 = 1 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 24 ∣ 120), h24]
      have h120_mod5 : (n % 120) % 5 = 4 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 5 ∣ 120), h5]
      have r_lt : n % 120 < 120 := Nat.mod_lt n (by linarith)
      have r_val : n % 120 = 49 := by
        interval_cases r : n % 120 <;> norm_num at *
      exact hmod49 r_val
    · exact erdos_straus_sieve_mod24 n hn h24

-- Teorema 12: Caso n = 7m (cubre n ≡ 49 y 721 mod 840)
theorem erdos_straus_mod7_eq0 (m : ℕ) (hm : 0 < m) : ErdosStraus (7 * m) := by
  use 2 * m, 28 * m, 28 * m
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  push_cast
  field_simp
  ring

-- Teorema 13: Caso n = 28k + 17 (cubre n ≡ 241 y 769 mod 840)
theorem erdos_straus_mod28_eq17 (k : ℕ) : ErdosStraus (28 * k + 17) := by
  use 8 * k + 5, 2 * (28 * k + 17), 2 * (8 * k + 5) * (28 * k + 17)
  refine ⟨by linarith, by positivity, by positivity, ?_⟩
  have h1 : ((8 * k + 5 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have h2 : ((28 * k + 17 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  push_cast
  field_simp
  ring

-- Teorema 14: Caso n = 28k + 5 (cubre n ≡ 649 y 817 mod 840)
theorem erdos_straus_mod28_eq5 (k : ℕ) : ErdosStraus (28 * k + 5) := by
  use 8 * k + 2, 2 * (28 * k + 5), (4 * k + 1) * (28 * k + 5)
  refine ⟨by linarith, by positivity, by positivity, ?_⟩
  have h1 : ((8 * k + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have h2 : ((4 * k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have h3 : ((28 * k + 5 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  push_cast
  field_simp
  ring

-- Teorema 15: Caso n = 7m - 1 (cubre n ≡ 481 y 601 mod 840)
theorem erdos_straus_mod7_eq6 (m : ℕ) (hm : 0 < m) : ErdosStraus (7 * m - 1) := by
  use 2 * m, 2 * (7 * m - 1), 2 * m * (7 * m - 1)
  have h1 : 1 ≤ 7 * m := by linarith
  have h2 : 0 < 7 * m - 1 := Nat.sub_pos_of_lt (by linarith)
  have h3 : 0 < 2 * (7 * m - 1) := by linarith
  have h4 : 0 < 2 * m * (7 * m - 1) := Nat.mul_pos (by linarith) h2
  refine ⟨by linarith, h3, h4, ?_⟩
  have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have h7m_q : ((7 * m - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  field_simp
  norm_cast
  zify [h1]
  ring

-- Teorema 16: Criba Unificada Módulo 840 (Cobertura del 99.29%)
theorem erdos_straus_sieve_mod840 (n : ℕ) (hn : 2 ≤ n)
    (h1 : n % 840 ≠ 1) (h121 : n % 840 ≠ 121) (h169 : n % 840 ≠ 169)
    (h289 : n % 840 ≠ 289) (h361 : n % 840 ≠ 361) (h529 : n % 840 ≠ 529) :
    ErdosStraus n := by
  have h7_lt : n % 7 < 7 := Nat.mod_lt n (by linarith)
  have h7_div : n = 7 * (n / 7) + n % 7 := (Nat.div_add_mod n 7).symm
  interval_cases h7 : n % 7
  · have h_eq : n = 7 * (n / 7) := by linarith
    rw [h_eq]
    exact erdos_straus_mod7_eq0 (n / 7) (by linarith)
  · by_cases h120 : n % 120 = 1 ∨ n % 120 = 49
    · exfalso
      have h840_mod120 : (n % 840) % 120 = 1 ∨ (n % 840) % 120 = 49 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 120 ∣ 840)]
        exact h120
      have h840_mod7 : (n % 840) % 7 = 1 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 7 ∣ 840), h7]
      have r_lt : n % 840 < 840 := Nat.mod_lt n (by linarith)
      rcases h840_mod120 with h_c1 | h_c49
      · have r_val : n % 840 = 1 ∨ n % 840 = 361 := by
          interval_cases r : n % 840 <;> norm_num at *
        rcases r_val with r1 | r361
        · exact h1 r1
        · exact h361 r361
      · have r_val : n % 840 = 169 ∨ n % 840 = 529 := by
          interval_cases r : n % 840 <;> norm_num at *
        rcases r_val with r169 | r529
        · exact h169 r169
        · exact h529 r529
    · push_neg at h120
      exact erdos_straus_sieve_mod120 n hn h120.1 h120.2
  · by_cases h120 : n % 120 = 1 ∨ n % 120 = 49
    · exfalso
      have h840_mod120 : (n % 840) % 120 = 1 ∨ (n % 840) % 120 = 49 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 120 ∣ 840)]
        exact h120
      have h840_mod7 : (n % 840) % 7 = 2 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 7 ∣ 840), h7]
      have r_lt : n % 840 < 840 := Nat.mod_lt n (by linarith)
      rcases h840_mod120 with h_c1 | h_c49
      · have r_val : n % 840 = 121 := by
          interval_cases r : n % 840 <;> norm_num at *
        exact h121 r_val
      · interval_cases r : n % 840 <;> norm_num at *
    · push_neg at h120
      exact erdos_straus_sieve_mod120 n hn h120.1 h120.2
  · by_cases h4 : n % 4 = 1
    · have h28_mod4 : (n % 28) % 4 = 1 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 28), h4]
      have h28_mod7 : (n % 28) % 7 = 3 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 7 ∣ 28), h7]
      have r_lt : n % 28 < 28 := Nat.mod_lt n (by linarith)
      have r_val : n % 28 = 17 := by
        interval_cases r : n % 28 <;> norm_num at *
      have h_eq : n = 28 * (n / 28) + 17 := by
        have := (Nat.div_add_mod n 28).symm
        linarith
      rw [h_eq]
      exact erdos_straus_mod28_eq17 (n / 28)
    · have h8 : n % 8 ≠ 1 := by
        intro h8_eq
        have : n % 4 = 1 := by
          rw [← Nat.mod_mod_of_dvd n (by decide : 4 ∣ 8), h8_eq]
        exact h4 this
      exact erdos_straus_sieve_mod8 n hn h8
  · by_cases h120 : n % 120 = 1 ∨ n % 120 = 49
    · exfalso
      have h840_mod120 : (n % 840) % 120 = 1 ∨ (n % 840) % 120 = 49 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 120 ∣ 840)]
        exact h120
      have h840_mod7 : (n % 840) % 7 = 4 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 7 ∣ 840), h7]
      have r_lt : n % 840 < 840 := Nat.mod_lt n (by linarith)
      rcases h840_mod120 with h_c1 | h_c49
      · interval_cases r : n % 840 <;> norm_num at *
      · have r_val : n % 840 = 289 := by
          interval_cases r : n % 840 <;> norm_num at *
        exact h289 r_val
    · push_neg at h120
      exact erdos_straus_sieve_mod120 n hn h120.1 h120.2
  · by_cases h4 : n % 4 = 1
    · have h28_mod4 : (n % 28) % 4 = 1 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 4 ∣ 28), h4]
      have h28_mod7 : (n % 28) % 7 = 5 := by
        rw [Nat.mod_mod_of_dvd n (by decide : 7 ∣ 28), h7]
      have r_lt : n % 28 < 28 := Nat.mod_lt n (by linarith)
      have r_val : n % 28 = 5 := by
        interval_cases r : n % 28 <;> norm_num at *
      have h_eq : n = 28 * (n / 28) + 5 := by
        have := (Nat.div_add_mod n 28).symm
        linarith
      rw [h_eq]
      exact erdos_straus_mod28_eq5 (n / 28)
    · have h8 : n % 8 ≠ 1 := by
        intro h8_eq
        have : n % 4 = 1 := by
          rw [← Nat.mod_mod_of_dvd n (by decide : 4 ∣ 8), h8_eq]
        exact h4 this
      exact erdos_straus_sieve_mod8 n hn h8
  · have h_eq : n = 7 * (n / 7 + 1) - 1 := by
      have : 1 ≤ 7 * (n / 7 + 1) := by linarith
      zify [this]
      linarith
    rw [h_eq]
    exact erdos_straus_mod7_eq6 (n / 7 + 1) (by linarith)


