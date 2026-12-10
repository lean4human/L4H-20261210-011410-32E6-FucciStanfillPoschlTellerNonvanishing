import Mathlib.NumberTheory.Bernoulli
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open scoped BigOperators

noncomputable def FucciStanfill.bernoulliPower (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1),
    ((descPochhammer ℝ k).eval a / (k.factorial : ℝ)) *
      PowerSeries.coeff n ((bernoulliPowerSeries ℝ - 1) ^ k)

/-- Generating series for the generalized Bernoulli polynomials in (B.5). -/
noncomputable def FucciStanfill.generalizedBernoulliSeries (a x : ℝ) : PowerSeries ℝ :=
  FucciStanfill.bernoulliPower a * PowerSeries.rescale x (PowerSeries.exp ℝ)

noncomputable def FucciStanfill.generalizedBernoulli (n : ℕ) (a x : ℝ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (FucciStanfill.generalizedBernoulliSeries a x)

noncomputable def FucciStanfill.C (m : ℕ) (y : ℝ) : ℂ :=
  ∑ j ∈ Finset.range m, ((2*m-1).choose (2*j) : ℂ) *
    (2^(2*m) * (y : ℂ)^(2*j) / (m-j : ℕ)) * (bernoulli (2*(m-j)) : ℂ)

noncomputable def FucciStanfill.E (k : ℕ) (y : ℝ) : ℂ :=
  2*(2*(y : ℂ))^(2*k-1) - (2*(y : ℂ))^(2*k) / (k : ℂ) - FucciStanfill.C k y

noncomputable def FucciStanfill.G (k : ℕ) (x y : ℝ) : ℂ :=
  (((descPochhammer ℝ k).eval (x-y) / (k.factorial : ℝ)) * FucciStanfill.generalizedBernoulli k (x-y+1) x : ℝ)

noncomputable def FucciStanfill.scriptE (j : ℕ) (y : ℝ) : Polynomial ℂ :=
  if j = 0 then 1 else Polynomial.C (FucciStanfill.E j y / 2) * Polynomial.X

noncomputable def FucciStanfill.P (k : ℕ) (y : ℝ) : Polynomial ℂ :=
  if k = 0 then 1 else ∑ j ∈ Finset.range (k+1),
    4^(k-j) * FucciStanfill.scriptE j y * Polynomial.C (FucciStanfill.G (2*(k-j)) (1-y) y)

noncomputable def FucciStanfill.Omega0 (nu beta : ℝ) : ℂ :=
  (Real.rpow 2 (2*nu-1) : ℂ) * Complex.Gamma (1+(nu : ℂ)) /
    Complex.Gamma (-(nu : ℂ)) * (Real.cot beta : ℂ) *
    Complex.exp (Complex.I * (Real.pi : ℂ) * (nu : ℂ))

noncomputable def FucciStanfill.Pbar (nu beta : ℝ) (k : ℕ) : Polynomial ℂ :=
  Polynomial.C (FucciStanfill.Omega0 nu beta) * FucciStanfill.P k ((1+nu)/2)

noncomputable def FucciStanfill.Omega (nu beta : ℝ) : ℕ → Polynomial ℂ
  | 0 => Polynomial.C (FucciStanfill.Omega0 nu beta)
  | k+1 => FucciStanfill.Pbar nu beta (k+1) - ∑ l : Fin (k+1),
      FucciStanfill.P (k+1-l.val) ((1-nu)/2) * FucciStanfill.Omega nu beta l.val
termination_by k => k

noncomputable def FucciStanfill.sparseSeries {R : Type*} [Semiring R] (p q : ℕ) (A : ℕ → R) : PowerSeries R :=
  by
    classical
    exact PowerSeries.mk fun d => if h : ∃ k, d = p+k*q then A h.choose else 0

noncomputable def FucciStanfill.W (p q : ℕ) (beta : ℝ) : PowerSeries (Polynomial ℂ) :=
  FucciStanfill.sparseSeries p q (FucciStanfill.Omega ((p : ℝ)/q) beta)

noncomputable def FucciStanfill.logOnePlus (w : PowerSeries (Polynomial ℂ)) : PowerSeries (Polynomial ℂ) :=
  PowerSeries.mk fun d => ∑ n ∈ Finset.Icc 1 d,
    (((-1 : ℂ)^(n+1)/(n : ℂ)) • PowerSeries.coeff d (w^n))

/-- The coefficient of degree m+p in the formal logarithm (B.32), (B.39). -/
noncomputable def FucciStanfill.S (p q : ℕ) (beta : ℝ) (m : ℕ) : Polynomial ℂ :=
  PowerSeries.coeff (m+p) (FucciStanfill.logOnePlus (FucciStanfill.W p q beta))

noncomputable def FucciStanfill.g (p q : ℕ) (beta : ℝ) (m j : ℕ) : ℂ := (FucciStanfill.S p q beta m).coeff j

noncomputable def FucciStanfill.admissible (p q m : ℕ) : Prop := ∃ l k : ℕ, l*p+k*q=m

noncomputable def FucciStanfill.order (p q m : ℕ) : ℕ := sSup {k : ℕ | ∃ l : ℕ, l*p+k*q=m}

/-- Fucci and Stanfill, arXiv:2411.17860v1, Remark B.3, pp. 31–32. -/
def wishpool_target_prop : Prop := ∀ p q : ℕ, 0 < p → p < q → Nat.Coprime p q →
  ∀ beta : ℝ, beta ∈ Set.Ioo 0 Real.pi → beta ≠ Real.pi/2 →
  ∀ m j : ℕ, FucciStanfill.admissible p q m → j ≤ FucciStanfill.order p q m → FucciStanfill.g p q beta m j ≠ 0
