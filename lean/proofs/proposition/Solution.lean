import Target

/-!
Refutation of the nonvanishing statement at `p = 2`, `q = 3`, `β = π / 4`,
`m = 3` and `j = 1`.

The pair `(2, 3)` is coprime with `0 < 2 < 3`, the index `m = 3 = 0 * 2 + 1 * 3`
is admissible and its order is at least one. The series `W 2 3 β` has nonzero
coefficients only in degrees `2 + 3 * k`, so in degree five only the linear
term of the logarithm contributes. Hence `S 2 3 β 3 = Omega (2 / 3) β 1`.
The degree-one coefficient of `Omega ν β 1` is
`Omega0 * (E 1 y / 2) - (E 1 (1 - y) / 2) * Omega0` with `y = (1 + ν) / 2`,
and `E 1` is invariant under `y ↦ 1 - y`, so that coefficient is zero.
The argument follows the TrureTuring declaration
`PoschlTellerCoefficientVanishing.result` and is restated here against the
frozen target definitions.
-/

open scoped BigOperators

private lemma fucci_series_coeff_zero (a x : ℝ) :
    PowerSeries.coeff 0 (FucciStanfill.generalizedBernoulliSeries a x) = 1 := by
  simp [FucciStanfill.generalizedBernoulliSeries, PowerSeries.coeff_mul,
    FucciStanfill.bernoulliPower, PowerSeries.coeff_rescale]

private lemma fucci_G_zero (x y : ℝ) : FucciStanfill.G 0 x y = 1 := by
  simp [FucciStanfill.G, FucciStanfill.generalizedBernoulli, fucci_series_coeff_zero]

private lemma fucci_P_one_coeff_one (y : ℝ) :
    (FucciStanfill.P 1 y).coeff 1 = FucciStanfill.E 1 y / 2 := by
  simp [FucciStanfill.P, Finset.sum_range_succ, FucciStanfill.scriptE, fucci_G_zero]

private lemma fucci_E_one_reflection (y : ℝ) :
    FucciStanfill.E 1 (1 - y) = FucciStanfill.E 1 y := by
  simp [FucciStanfill.E, FucciStanfill.C]
  ring

private lemma fucci_Omega_one_coeff_one (nu beta : ℝ) :
    (FucciStanfill.Omega nu beta 1).coeff 1 = 0 := by
  have href : (1 + nu) / 2 = 1 - (1 - nu) / 2 := by ring
  simp [FucciStanfill.Omega, FucciStanfill.Pbar, Polynomial.coeff_mul_C,
    fucci_P_one_coeff_one, href, fucci_E_one_reflection]
  ring

private lemma fucci_sparse_coeff_at {R : Type*} [Semiring R] (p q : ℕ)
    (hq : 0 < q) (A : ℕ → R) (k : ℕ) :
    PowerSeries.coeff (p + k * q) (FucciStanfill.sparseSeries p q A) = A k := by
  classical
  have hex : ∃ l, p + k * q = p + l * q := ⟨k, rfl⟩
  simp only [FucciStanfill.sparseSeries, PowerSeries.coeff_mk, dif_pos hex]
  congr 1
  have hh := hex.choose_spec
  nlinarith

private lemma fucci_sparse_coeff_below {R : Type*} [Semiring R] (p q : ℕ)
    (A : ℕ → R) (d : ℕ) (hd : d < p) :
    PowerSeries.coeff d (FucciStanfill.sparseSeries p q A) = 0 := by
  classical
  have hex : ¬ ∃ k, d = p + k * q := by
    rintro ⟨k, hk⟩
    omega
  simp [FucciStanfill.sparseSeries, hex]

private lemma fucci_sparse_X_pow_dvd {R : Type*} [Semiring R] (p q : ℕ)
    (A : ℕ → R) : (PowerSeries.X : PowerSeries R) ^ p ∣ FucciStanfill.sparseSeries p q A := by
  rw [PowerSeries.X_pow_dvd_iff]
  exact fun d hd => fucci_sparse_coeff_below p q A d hd

private lemma fucci_sparse_23_gap {R : Type*} [Semiring R] (A : ℕ → R)
    (d : ℕ) (hd : d < 5) (hne : d ≠ 2) :
    PowerSeries.coeff d (FucciStanfill.sparseSeries 2 3 A) = 0 := by
  classical
  have hex : ¬ ∃ k, d = 2 + k * 3 := by
    rintro ⟨k, hk⟩
    omega
  simp [FucciStanfill.sparseSeries, hex]

private lemma fucci_sparse_23_square (A : ℕ → Polynomial ℂ) :
    PowerSeries.coeff 5 (FucciStanfill.sparseSeries 2 3 A ^ 2) = 0 := by
  rw [pow_two, PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have hs : ij.1 + ij.2 = 5 := Finset.mem_antidiagonal.mp hij
  by_cases h : ij.1 = 2
  · rw [show ij.2 = 3 by omega,
      fucci_sparse_23_gap A 3 (by omega) (by omega), mul_zero]
  · by_cases hlt : ij.1 < 5
    · rw [fucci_sparse_23_gap A ij.1 hlt h, zero_mul]
    · rw [show ij.2 = 0 by omega,
        fucci_sparse_coeff_below 2 3 A 0 (by omega), mul_zero]

private lemma fucci_sparse_23_higher (A : ℕ → Polynomial ℂ) (n : ℕ) (hn : 3 ≤ n) :
    PowerSeries.coeff 5 (FucciStanfill.sparseSeries 2 3 A ^ n) = 0 := by
  have hdvd : (PowerSeries.X : PowerSeries (Polynomial ℂ)) ^ (2 * n) ∣
      FucciStanfill.sparseSeries 2 3 A ^ n := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (fucci_sparse_X_pow_dvd 2 3 A) n
  exact PowerSeries.X_pow_dvd_iff.mp hdvd 5 (by omega)

private lemma fucci_log_sparse_23 (A : ℕ → Polynomial ℂ) :
    PowerSeries.coeff 5 (FucciStanfill.logOnePlus (FucciStanfill.sparseSeries 2 3 A)) = A 1 := by
  classical
  rw [FucciStanfill.logOnePlus, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single 1]
  · simp only [pow_one]
    rw [show (5 : ℕ) = 2 + 1 * 3 by omega, fucci_sparse_coeff_at 2 3 (by omega)]
    norm_num
  · intro n hn hne
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    by_cases hn2 : n = 2
    · subst n
      rw [fucci_sparse_23_square, smul_zero]
    · rw [fucci_sparse_23_higher A n (by omega), smul_zero]
  · simp

private lemma fucci_S_23 (beta : ℝ) :
    FucciStanfill.S 2 3 beta 3 = FucciStanfill.Omega ((2 : ℝ) / 3) beta 1 := by
  exact fucci_log_sparse_23 (FucciStanfill.Omega ((2 : ℝ) / 3) beta)

private lemma fucci_admissible_23 : FucciStanfill.admissible 2 3 3 := ⟨0, 1, by norm_num⟩

private lemma fucci_one_le_order_23 : 1 ≤ FucciStanfill.order 2 3 3 := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro k ⟨l, hl⟩
    omega
  · exact ⟨0, by norm_num⟩

private lemma fucci_g_23_vanish (beta : ℝ) : FucciStanfill.g 2 3 beta 3 1 = 0 := by
  rw [FucciStanfill.g, fucci_S_23, fucci_Omega_one_coeff_one]

private lemma fucci_beta_witness :
    Real.pi / 4 ∈ Set.Ioo 0 Real.pi ∧ Real.pi / 4 ≠ Real.pi / 2 := by
  have hp := Real.pi_pos
  constructor
  · constructor <;> linarith
  · intro h
    linarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hc := h 2 3 (by norm_num) (by norm_num) (by norm_num)
    (Real.pi / 4) fucci_beta_witness.1 fucci_beta_witness.2 3 1
    fucci_admissible_23 fucci_one_le_order_23
  exact hc (fucci_g_23_vanish (Real.pi / 4))
