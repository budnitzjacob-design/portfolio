import Mathlib

/- Scope and written reductions are detailed in the accompanying paper. -/

namespace HeOpenProblem16

/-- The Euler totient fiber `X_k = { n ∈ ℕ | φ(n) = k }`. -/
def totientFiber (k : ℕ) : Set ℕ := {n : ℕ | Nat.totient n = k}

/-- Branch 1 of `X_{2^s q}` at shift `r` (`1 ≤ r ≤ s`): multiples `m * (2^r * q + 1)`
with `m ∈ X_{2^{s-r}}` when `2^r * q + 1` is prime. -/
def branch1 (s q r : ℕ) : Set ℕ :=
  if (2 ^ r * q + 1).Prime then
    (fun m => m * (2 ^ r * q + 1)) '' totientFiber (2 ^ (s - r))
  else ∅

/-- Branch 2 of `X_{2^s q}`: elements `q^2 * m` with `q ∤ m` and `m ∈ X_{2^{s-u}}`,
occurring only when `q = 2^u + 1` is a Fermat prime with `1 ≤ u ≤ s`. -/
def branch2 (s q : ℕ) : Set ℕ :=
  {n : ℕ | ∃ u, 1 ≤ u ∧ u ≤ s ∧ q = 2 ^ u + 1 ∧
    ∃ m ∈ totientFiber (2 ^ (s - u)), ¬ q ∣ m ∧ n = q ^ 2 * m}

/-! ### Elementary helper lemmas on prime-power totients -/

private lemma totient_dvd_of_prime_pow_dvd {n p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hpe : p ^ e ∣ n) (hpe1 : ¬ p ^ (e + 1) ∣ n) :
    p ^ (e - 1) * (p - 1) ∣ Nat.totient n := by
  obtain ⟨m, rfl⟩ := hpe
  have hpm : ¬ p ∣ m := by
    intro hdiv
    apply hpe1
    obtain ⟨k, rfl⟩ := hdiv
    exact ⟨k, by ring⟩
  have hcop : Nat.Coprime (p ^ e) m :=
    (hp.coprime_iff_not_dvd.mpr hpm).pow_left e
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp (by omega)]
  exact dvd_mul_right _ _

private lemma exists_prime_dvd_of_prime_dvd_totient {n q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ Nat.totient n) :
    ∃ p, p.Prime ∧ p ∣ n ∧ (q ∣ p - 1 ∨ (p = q ∧ q ^ 2 ∣ n)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨q, hq, dvd_zero q, Or.inr ⟨rfl, dvd_zero _⟩⟩
    by_cases hn1 : n = 1
    · subst hn1
      simp only [Nat.totient_one] at hdvd
      exact absurd (Nat.dvd_one.mp hdvd) hq.ne_one
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    set e := n.factorization p
    have he1 : 1 ≤ e := (hp.dvd_iff_one_le_factorization hn0).mp hpn
    have hpe : p ^ e ∣ n := Nat.ordProj_dvd n p
    obtain ⟨m, hm_eq⟩ := hpe
    have hpm : ¬ p ∣ m := by
      intro hdiv
      have hpe1 : p ^ (e + 1) ∣ n := by
        obtain ⟨k, rfl⟩ := hdiv
        exact ⟨k, by rw [hm_eq]; ring⟩
      have hle := (hp.pow_dvd_iff_le_factorization hn0).mp hpe1
      omega
    have hcop : Nat.Coprime (p ^ e) m :=
      (hp.coprime_iff_not_dvd.mpr hpm).pow_left e
    have htot : Nat.totient n = p ^ (e - 1) * (p - 1) * Nat.totient m := by
      rw [hm_eq, Nat.totient_mul hcop, Nat.totient_prime_pow hp (by omega)]
    rw [htot] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · rcases hq.dvd_mul.mp h1 with hpow | hpm1
      · have hqp : q ∣ p := hq.dvd_of_dvd_pow hpow
        have heq : p = q := ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
        have he2 : 2 ≤ e := by
          by_contra hlt
          have : e = 1 := by omega
          rw [this] at hpow
          simp at hpow
          exact hq.ne_one hpow
        refine ⟨p, hp, hpn, Or.inr ⟨heq, ?_⟩⟩
        rw [← heq]
        exact dvd_trans (Nat.pow_dvd_pow p he2) ⟨m, hm_eq⟩
      · exact ⟨p, hp, hpn, Or.inl hpm1⟩
    · have hm0 : m ≠ 0 := by
        intro h; rw [h, mul_zero] at hm_eq; exact hn0 hm_eq
      have hmlt : m < n := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right hpe_gt (Nat.pos_of_ne_zero hm0)
          _ = n := hm_eq.symm
      obtain ⟨r, hr, hrm, hcond⟩ := ih m hmlt h2
      refine ⟨r, hr, dvd_trans hrm ⟨p ^ e, by rw [hm_eq, mul_comm]⟩, ?_⟩
      rcases hcond with h | ⟨rfl, hq2⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, dvd_trans hq2 ⟨p ^ e, by rw [hm_eq, mul_comm]⟩⟩

private lemma not_dvd_of_totient_two_pow {m p q t : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p.Prime) (hqp : q ∣ p - 1) (hm : m ∈ totientFiber (2 ^ t)) : ¬ p ∣ m := by
  intro hpm
  have hm0 : m ≠ 0 := by
    intro h; rw [totientFiber, Set.mem_ofPred_eq, h, Nat.totient_zero] at hm
    exact absurd hm.symm (by positivity)
  set e := m.factorization p
  have he1 : 1 ≤ e := (hp.dvd_iff_one_le_factorization hm0).mp hpm
  have hpe : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hpe1 : ¬ p ^ (e + 1) ∣ m := by
    intro h; have := (hp.pow_dvd_iff_le_factorization hm0).mp h; omega
  have hdvd : p ^ (e - 1) * (p - 1) ∣ 2 ^ t := by
    rw [← hm]; exact totient_dvd_of_prime_pow_dvd hp he1 hpe hpe1
  have hq2t : q ∣ 2 ^ t := dvd_trans hqp (dvd_trans (dvd_mul_left _ _) hdvd)
  have hq_dvd_2 : q ∣ 2 := hq.dvd_of_dvd_pow hq2t
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_dvd_2)

private lemma not_sq_dvd_of_totient_two_pow {m q t : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hm : m ∈ totientFiber (2 ^ t)) : ¬ q ^ 2 ∣ m := by
  intro hq2m
  have hm0 : m ≠ 0 := by
    intro h; rw [totientFiber, Set.mem_ofPred_eq, h, Nat.totient_zero] at hm
    exact absurd hm.symm (by positivity)
  set e := m.factorization q
  have he2 : 2 ≤ e := (hq.pow_dvd_iff_le_factorization hm0).mp hq2m
  have hpe : q ^ e ∣ m := Nat.ordProj_dvd m q
  have hpe1 : ¬ q ^ (e + 1) ∣ m := by
    intro h; have := (hq.pow_dvd_iff_le_factorization hm0).mp h; omega
  have hdvd : q ^ (e - 1) * (q - 1) ∣ 2 ^ t := by
    rw [← hm]; exact totient_dvd_of_prime_pow_dvd hq (by omega) hpe hpe1
  have hq_dvd : q ∣ 2 ^ t :=
    dvd_trans (dvd_pow_self q (by omega : e - 1 ≠ 0)) (dvd_trans (dvd_mul_right _ _) hdvd)
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq_dvd))

/-! ### Main Theorem 1: Complete Characterization of `X_{2^s q}` -/

/-- **Theorem 1 (Complete Characterization of `X_{2^s q}`).**
For every `s ≥ 1` and every odd prime `q`, the Euler totient fiber `X_{2^s q}` is
precisely the union of `branch1 s q r` over `1 ≤ r ≤ s` and `branch2 s q`. -/
theorem totient_fiber_two_pow_mul_prime {s q : ℕ} (_hs : 1 ≤ s) (hq : q.Prime) (hq2 : q ≠ 2) :
    totientFiber (2 ^ s * q) =
      (⋃ r ∈ Finset.Icc 1 s, branch1 s q r) ∪ branch2 s q := by
  ext n
  constructor
  · intro hn
    rw [totientFiber, Set.mem_ofPred_eq] at hn
    have hn0 : n ≠ 0 := by
      intro h; rw [h, Nat.totient_zero] at hn
      exact absurd hn.symm (Nat.mul_ne_zero (by positivity) hq.ne_zero)
    have hq_dvd_tot : q ∣ Nat.totient n := by rw [hn]; exact dvd_mul_left q _
    obtain ⟨p, hp, hpn, hcase⟩ := exists_prime_dvd_of_prime_dvd_totient hq hq_dvd_tot
    rcases hcase with hqp | ⟨_, hq2n⟩
    · -- Branch 1: p is an odd prime with q ∣ (p - 1)
      have hpq : p ≠ q := by
        intro heq; subst heq
        have h1 : p ∣ 1 := by
          have hsum : p ∣ (p - 1) + 1 := by rw [Nat.sub_add_cancel hp.one_lt.le]
          exact (Nat.dvd_add_right hqp).mp hsum
        exact hp.ne_one (Nat.dvd_one.mp h1)
      have hp2 : p ≠ 2 := by
        intro heq; subst heq
        exact hq.ne_one (Nat.dvd_one.mp hqp)
      set e := n.factorization p
      have he1 : 1 ≤ e := (hp.dvd_iff_one_le_factorization hn0).mp hpn
      have hpe : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hpe1 : ¬ p ^ (e + 1) ∣ n := by
        intro h; have := (hp.pow_dvd_iff_le_factorization hn0).mp h; omega
      have htot_dvd : p ^ (e - 1) * (p - 1) ∣ 2 ^ s * q := by
        rw [← hn]; exact totient_dvd_of_prime_pow_dvd hp he1 hpe hpe1
      have he_eq1 : e = 1 := by
        by_contra hne
        have hp_dvd : p ∣ 2 ^ s * q :=
          dvd_trans (dvd_pow_self p (by omega : e - 1 ≠ 0))
            (dvd_trans (dvd_mul_right _ _) htot_dvd)
        rcases hp.dvd_mul.mp hp_dvd with hp2s | hpq_dvd
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2s))
        · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq_dvd)
      -- Write n = m * p with ¬ p ∣ m
      rw [he_eq1, pow_one] at hpe
      obtain ⟨m, hm_eq⟩ := hpe
      have hpm : ¬ p ∣ m := by
        intro hdiv
        apply hpe1
        rw [he_eq1]
        obtain ⟨k, rfl⟩ := hdiv
        exact ⟨k, by rw [hm_eq]; ring⟩
      have hcop : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hpm).symm
      have hnm : n = m * p := by rw [hm_eq, mul_comm]
      have htot_eq : Nat.totient m * (p - 1) = 2 ^ s * q := by
        rw [← Nat.totient_prime hp, ← Nat.totient_mul hcop, ← hnm, hn]
      obtain ⟨k, hk⟩ := hqp
      have hk_dvd : k ∣ 2 ^ s := by
        have h1 : q * k ∣ q * 2 ^ s := by
          rw [← hk, mul_comm q (2 ^ s)]
          exact ⟨Nat.totient m, by linarith⟩
        exact (Nat.mul_dvd_mul_iff_left hq.pos).mp h1
      obtain ⟨r, hrs, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk_dvd
      have hr1 : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0, pow_zero, mul_one] at hk
        have hp_eq : p = q + 1 := by omega
        have hq_odd : Odd q := hq.odd_of_ne_two hq2
        have hp_even : Even p := by rw [hp_eq]; exact hq_odd.add_one
        have hp_two : p = 2 := (Nat.Prime.even_iff hp).mp hp_even
        exact hp2 hp_two
      have hp_form : p = 2 ^ r * q + 1 := by
        rw [Nat.sub_eq_iff_eq_add hp.one_lt.le] at hk
        linarith
      have hm_tot : Nat.totient m = 2 ^ (s - r) := by
        have h1 : Nat.totient m * (2 ^ r * q) = 2 ^ (s - r) * (2 ^ r * q) := by
          calc Nat.totient m * (2 ^ r * q)
              = Nat.totient m * (p - 1) := by rw [hp_form]; simp
            _ = 2 ^ s * q := htot_eq
            _ = 2 ^ (s - r + r) * q := by rw [Nat.sub_add_cancel hrs]
            _ = 2 ^ (s - r) * (2 ^ r * q) := by rw [pow_add]; ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by positivity) hq.pos) h1
      left
      simp only [Set.mem_iUnion, Finset.mem_Icc]
      refine ⟨r, ⟨hr1, hrs⟩, ?_⟩
      rw [branch1, ite_eq_left (hp_form ▸ hp)]
      exact ⟨m, hm_tot, by rw [hnm, hp_form]⟩
    · -- Branch 2: q^2 ∣ n
      set e := n.factorization q
      have he2 : 2 ≤ e := (hq.pow_dvd_iff_le_factorization hn0).mp hq2n
      have hqe : q ^ e ∣ n := Nat.ordProj_dvd n q
      have hqe1 : ¬ q ^ (e + 1) ∣ n := by
        intro h; have := (hq.pow_dvd_iff_le_factorization hn0).mp h; omega
      have htot_dvd : q ^ (e - 1) * (q - 1) ∣ 2 ^ s * q := by
        rw [← hn]; exact totient_dvd_of_prime_pow_dvd hq (by omega) hqe hqe1
      have he_eq2 : e = 2 := by
        by_contra hne
        have hq2_dvd : q ^ 2 ∣ 2 ^ s * q :=
          dvd_trans (Nat.pow_dvd_pow q (by omega : 2 ≤ e - 1))
            (dvd_trans (dvd_mul_right _ _) htot_dvd)
        have hq_dvd_2s : q ∣ 2 ^ s := by
          have : q * q ∣ q * 2 ^ s := by
            simpa [sq, mul_comm] using hq2_dvd
          exact (Nat.mul_dvd_mul_iff_left hq.pos).mp this
        exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq_dvd_2s))
      rw [he_eq2] at hqe
      obtain ⟨m, hm_eq⟩ := hqe
      have hqm : ¬ q ∣ m := by
        intro hdiv
        apply hqe1
        rw [he_eq2]
        obtain ⟨k, rfl⟩ := hdiv
        exact ⟨k, by rw [hm_eq]; ring⟩
      have hcop : Nat.Coprime (q ^ 2) m := (hq.coprime_iff_not_dvd.mpr hqm).pow_left 2
      have htot_eq : q * (q - 1) * Nat.totient m = 2 ^ s * q := by
        have hq2tot : Nat.totient (q ^ 2) = q * (q - 1) := by
          simpa using Nat.totient_prime_pow hq (by omega : 0 < 2)
        rw [← hq2tot, ← Nat.totient_mul hcop, ← hm_eq, hn]
      have hqm1 : (q - 1) * Nat.totient m = 2 ^ s := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        linarith
      have hqm1_dvd : q - 1 ∣ 2 ^ s := ⟨Nat.totient m, hqm1.symm⟩
      obtain ⟨u, hus, hu_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hqm1_dvd
      have hu1 : 1 ≤ u := by
        by_contra h0
        have : u = 0 := by omega
        rw [this, pow_zero] at hu_eq
        have : q = 2 := by omega
        exact hq2 this
      have hq_form : q = 2 ^ u + 1 := by
        rw [Nat.sub_eq_iff_eq_add hq.one_lt.le] at hu_eq
        exact hu_eq
      have hm_tot : Nat.totient m = 2 ^ (s - u) := by
        have h1 : 2 ^ u * Nat.totient m = 2 ^ u * 2 ^ (s - u) := by
          calc 2 ^ u * Nat.totient m = (q - 1) * Nat.totient m := by rw [hu_eq]
            _ = 2 ^ s := hqm1
            _ = 2 ^ (u + (s - u)) := by rw [Nat.add_sub_of_le hus]
            _ = 2 ^ u * 2 ^ (s - u) := pow_add 2 u (s - u)
        exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
      right
      exact ⟨u, hu1, hus, hq_form, m, hm_tot, hqm, hm_eq⟩
  · -- Reverse inclusion: every element in Branch 1 or Branch 2 has φ(n) = 2^s * q
    rintro (h1 | h2)
    · simp only [Set.mem_iUnion, Finset.mem_Icc] at h1
      obtain ⟨r, ⟨_hr1, hrs⟩, hmem⟩ := h1
      rw [branch1] at hmem
      split_ifs at hmem with hP
      · obtain ⟨m, hm, rfl⟩ := hmem
        have hq_dvd_Pm1 : q ∣ (2 ^ r * q + 1) - 1 := ⟨2 ^ r, by simp [mul_comm]⟩
        have hPm : ¬ (2 ^ r * q + 1) ∣ m :=
          not_dvd_of_totient_two_pow hq hq2 hP hq_dvd_Pm1 hm
        have hcop : Nat.Coprime m (2 ^ r * q + 1) :=
          (hP.coprime_iff_not_dvd.mpr hPm).symm
        rw [totientFiber, Set.mem_ofPred_eq, Nat.totient_mul hcop,
            Nat.totient_prime hP, hm]
        simp only [Nat.add_sub_cancel]
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hrs]
      · exact False.elim hmem
    · obtain ⟨u, _hu1, hus, hq_form, m, hm, hqm, rfl⟩ := h2
      have hcop : Nat.Coprime (q ^ 2) m := (hq.coprime_iff_not_dvd.mpr hqm).pow_left 2
      have hq2tot : Nat.totient (q ^ 2) = q * (q - 1) := by
        simpa using Nat.totient_prime_pow hq (by omega : 0 < 2)
      rw [totientFiber, Set.mem_ofPred_eq, Nat.totient_mul hcop, hq2tot, hm]
      have hqm1 : q - 1 = 2 ^ u := by rw [hq_form, Nat.add_sub_cancel]
      rw [hqm1]
      calc q * 2 ^ u * 2 ^ (s - u)
          = 2 ^ (u + (s - u)) * q := by rw [pow_add]; ring
        _ = 2 ^ s * q := by rw [Nat.add_sub_of_le hus]

/-! ### Pairwise Disjointness of All Branches -/

/-- Distinct shifts `r₁ ≠ r₂` in Branch 1 are disjoint. -/
theorem branch1_disjoint {s q r₁ r₂ : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hne : r₁ ≠ r₂) :
    Disjoint (branch1 s q r₁) (branch1 s q r₂) := by
  rw [Set.disjoint_left]
  intro n h1 h2
  rw [branch1] at h1 h2
  split_ifs at h1 with hP1
  · split_ifs at h2 with hP2
    · obtain ⟨m₁, _hm₁, rfl⟩ := h1
      obtain ⟨m₂, hm₂, heq⟩ := h2
      have hPne : 2 ^ r₁ * q + 1 ≠ 2 ^ r₂ * q + 1 := by
        intro h
        have h1' : 2 ^ r₁ * q = 2 ^ r₂ * q := by omega
        have h2' : 2 ^ r₁ = 2 ^ r₂ := Nat.eq_of_mul_eq_mul_right hq.pos h1'
        exact hne (Nat.pow_right_injective (by omega : 2 ≤ 2) h2')
      have hdvd : 2 ^ r₁ * q + 1 ∣ m₂ * (2 ^ r₂ * q + 1) :=
        ⟨m₁, heq.trans (mul_comm _ _)⟩
      rcases hP1.dvd_mul.mp hdvd with hm2_dvd | hP2_dvd
      · exact not_dvd_of_totient_two_pow hq hq2 hP1 ⟨2 ^ r₁, by simp [mul_comm]⟩ hm₂ hm2_dvd
      · exact hPne ((Nat.prime_dvd_prime_iff_eq hP1 hP2).mp hP2_dvd)
    · exact False.elim h2
  · exact False.elim h1

/-- Every Branch 1 component is disjoint from Branch 2. -/
theorem branch1_disjoint_branch2 {s q r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (_hr : 1 ≤ r) :
    Disjoint (branch1 s q r) (branch2 s q) := by
  rw [Set.disjoint_left]
  intro n h1 h2
  rw [branch1] at h1
  split_ifs at h1 with hP
  · obtain ⟨m₁, hm₁, rfl⟩ := h1
    obtain ⟨u, _, _, _, m₂, _, _, heq⟩ := h2
    have hq_not_P : ¬ q ∣ (2 ^ r * q + 1) := by
      intro hdiv
      have hq1 : q ∣ 1 := (Nat.dvd_add_right (dvd_mul_left q (2 ^ r))).mp hdiv
      exact hq.ne_one (Nat.dvd_one.mp hq1)
    have hcop : Nat.Coprime (q ^ 2) (2 ^ r * q + 1) :=
      (hq.coprime_iff_not_dvd.mpr hq_not_P).pow_left 2
    have hq2_dvd_prod : q ^ 2 ∣ m₁ * (2 ^ r * q + 1) := ⟨m₂, heq⟩
    have hq2_dvd_m1 : q ^ 2 ∣ m₁ := hcop.dvd_of_dvd_mul_right hq2_dvd_prod
    exact not_sq_dvd_of_totient_two_pow hq hq2 hm₁ hq2_dvd_m1
  · exact False.elim h1

/-! ### Main Theorem 2: Unconditional Resolution of Open Problem 16(b) (`|X_{2^s q}| ≠ 1`) -/

private lemma two_elements_in_totientFiber_two_pow (t : ℕ) :
    ∃ a b, a ∈ totientFiber (2 ^ t) ∧ b ∈ totientFiber (2 ^ t) ∧ a ≠ b ∧
      ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ¬ q ∣ a ∧ ¬ q ∣ b := by
  cases t with
  | zero =>
    refine ⟨1, 2, ?_, ?_, by omega, ?_⟩
    · simp [totientFiber]
    · simp [totientFiber]
    · intro q hq hq2 _
      exact ⟨fun h => hq.ne_one (Nat.dvd_one.mp h),
             fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)⟩
  | succ t =>
    refine ⟨2 ^ (t + 2), 3 * 2 ^ (t + 1), ?_, ?_, ?_, ?_⟩
    · rw [totientFiber, Set.mem_ofPred_eq, Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp
    · have hcop : Nat.Coprime 3 (2 ^ (t + 1)) :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr (by decide)).pow_right (t + 1)
      rw [totientFiber, Set.mem_ofPred_eq, Nat.totient_mul hcop,
          Nat.totient_prime Nat.prime_three,
          Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp [pow_succ]; ring
    · have h1 : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by ring
      rw [h1]
      intro h
      have := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ (t + 1)) h
      omega
    · intro q hq hq2 hq3
      constructor
      · intro h
        exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      · intro h
        rcases hq.dvd_mul.mp h with h3 | h2p
        · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3)
        · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2p))

/-- **Theorem 2 (Resolution of Open Problem 16(b)).**
For every `s ≥ 1` and every odd prime `q`, whenever `X_{2^s q}` is nonempty it contains
at least two distinct elements; in particular `|X_{2^s q}| ≠ 1`. -/
theorem totient_fiber_no_singleton {s q : ℕ} (hs : 1 ≤ s) (hq : q.Prime) (hq2 : q ≠ 2) :
    ∀ n ∈ totientFiber (2 ^ s * q), ∃ n' ∈ totientFiber (2 ^ s * q), n' ≠ n := by
  intro n hn
  have hchar := totient_fiber_two_pow_mul_prime hs hq hq2
  rw [hchar] at hn
  rcases hn with h1 | h2
  · simp only [Set.mem_iUnion, Finset.mem_Icc] at h1
    obtain ⟨r, ⟨hr1, hrs⟩, hmem⟩ := h1
    rw [branch1] at hmem
    split_ifs at hmem with hP
    · obtain ⟨m, _, rfl⟩ := hmem
      obtain ⟨a, b, ha, hb, hab, _⟩ := two_elements_in_totientFiber_two_pow (s - r)
      have hmem_a : a * (2 ^ r * q + 1) ∈ totientFiber (2 ^ s * q) := by
        rw [hchar]; left; simp only [Set.mem_iUnion, Finset.mem_Icc]
        exact ⟨r, ⟨hr1, hrs⟩, by rw [branch1, ite_eq_left hP]; exact ⟨a, ha, rfl⟩⟩
      have hmem_b : b * (2 ^ r * q + 1) ∈ totientFiber (2 ^ s * q) := by
        rw [hchar]; left; simp only [Set.mem_iUnion, Finset.mem_Icc]
        exact ⟨r, ⟨hr1, hrs⟩, by rw [branch1, ite_eq_left hP]; exact ⟨b, hb, rfl⟩⟩
      by_cases hma : a = m
      · exact ⟨b * (2 ^ r * q + 1), hmem_b, fun heq =>
          hab (hma.symm ▸ (Nat.eq_of_mul_eq_mul_right (by positivity) heq).symm)⟩
      · exact ⟨a * (2 ^ r * q + 1), hmem_a, fun heq =>
          hma (Nat.eq_of_mul_eq_mul_right (by positivity) heq)⟩
    · exact False.elim hmem
  · obtain ⟨u, hu1, hus, hq_form, m, hm, hqm, rfl⟩ := h2
    by_cases hq3 : q = 3
    · -- For q = 3, 2 * 3 + 1 = 7 is prime, so Branch 1 (r = 1) is nonempty and disjoint from Branch 2
      subst hq3
      obtain ⟨a, _, ha, _, _, _⟩ := two_elements_in_totientFiber_two_pow (s - 1)
      have hP7 : (2 ^ 1 * 3 + 1).Prime := by norm_num
      have hmem1 : a * (2 ^ 1 * 3 + 1) ∈ branch1 s 3 1 := by
        rw [branch1, ite_eq_left hP7]; exact ⟨a, ha, rfl⟩
      have hmem_tot : a * (2 ^ 1 * 3 + 1) ∈ totientFiber (2 ^ s * 3) := by
        rw [hchar]; left; simp only [Set.mem_iUnion, Finset.mem_Icc]
        exact ⟨1, ⟨le_refl 1, hs⟩, hmem1⟩
      have hne : a * (2 ^ 1 * 3 + 1) ≠ 3 ^ 2 * m := by
        intro heq
        have hdisj := branch1_disjoint_branch2 (s := s) (q := 3) (r := 1)
          Nat.prime_three (by decide) (le_refl 1)
        exact Set.disjoint_left.mp hdisj hmem1 (heq ▸ ⟨u, hu1, hus, hq_form, m, hm, hqm, rfl⟩)
      exact ⟨a * (2 ^ 1 * 3 + 1), hmem_tot, hne⟩
    · -- For q ≠ 3, Branch 2 itself contains two distinct elements q^2 * a and q^2 * b
      obtain ⟨a, b, ha, hb, hab, hndiv⟩ := two_elements_in_totientFiber_two_pow (s - u)
      obtain ⟨hqa, hqb⟩ := hndiv q hq hq2 hq3
      have hmem_a : q ^ 2 * a ∈ totientFiber (2 ^ s * q) := by
        rw [hchar]; right; exact ⟨u, hu1, hus, hq_form, a, ha, hqa, rfl⟩
      have hmem_b : q ^ 2 * b ∈ totientFiber (2 ^ s * q) := by
        rw [hchar]; right; exact ⟨u, hu1, hus, hq_form, b, hb, hqb, rfl⟩
      have hq2pos : 0 < q ^ 2 := pow_pos hq.pos 2
      by_cases hma : a = m
      · exact ⟨q ^ 2 * b, hmem_b, fun heq =>
          hab (hma.symm ▸ (Nat.eq_of_mul_eq_mul_left hq2pos heq).symm)⟩
      · exact ⟨q ^ 2 * a, hmem_a, fun heq =>
          hma (Nat.eq_of_mul_eq_mul_left hq2pos heq)⟩

/-- Corollary: `Set.ncard (totientFiber (2 ^ s * q)) ≠ 1` for all `s ≥ 1` and all odd primes `q`. -/
theorem totient_fiber_ncard_ne_one {s q : ℕ} (hs : 1 ≤ s) (hq : q.Prime) (hq2 : q ≠ 2) :
    (totientFiber (2 ^ s * q)).ncard ≠ 1 := by
  intro hcard
  obtain ⟨n, hsingle⟩ := Set.ncard_eq_one.mp hcard
  have hn : n ∈ totientFiber (2 ^ s * q) := by rw [hsingle]; exact Set.mem_singleton n
  obtain ⟨n', hn', hne⟩ := totient_fiber_no_singleton hs hq hq2 n hn
  rw [hsingle, Set.mem_singleton_iff] at hn'
  exact hne hn'

/-! ### Main Theorem 3: Complete Resolution of Open Problem 16(a) -/

/-- Exact fiber `X_1 = {1, 2}`. -/
lemma totientFiber_one : totientFiber 1 = {1, 2} := by
  ext n
  simp only [totientFiber, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    have hn3 : 3 ≤ n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp at h
      · have h1 : n ≠ 1 := fun heq => hne (Or.inl heq)
        have h2 : n ≠ 2 := fun heq => hne (Or.inr heq)
        omega
    have hgt : 1 < Nat.totient n := by
      have hn0 : n ≠ 0 := by omega
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      set e := n.factorization p
      have he1 : 1 ≤ e := (hp.dvd_iff_one_le_factorization hn0).mp hpn
      have hpe : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hpe1 : ¬ p ^ (e + 1) ∣ n := by
        intro hd; have := (hp.pow_dvd_iff_le_factorization hn0).mp hd; omega
      have hdvd : p ^ (e - 1) * (p - 1) ∣ Nat.totient n :=
        totient_dvd_of_prime_pow_dvd hp he1 hpe hpe1
      have hpos : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
      have hle : p ^ (e - 1) * (p - 1) ≤ Nat.totient n := Nat.le_of_dvd hpos hdvd
      by_cases hp2 : p = 2
      · subst hp2
        by_cases he2 : 2 ≤ e
        · have : 2 ≤ 2 ^ (e - 1) := by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        · have heq1 : e = 1 := by omega
          rw [heq1, pow_one] at hpe
          obtain ⟨m, hm⟩ := hpe
          have hm1 : m ≠ 1 := by omega
          obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm1
          have hr2 : r ≠ 2 := by
            intro h2; subst h2
            apply hpe1
            rw [heq1]
            obtain ⟨k, rfl⟩ := hrm
            exact ⟨k, by rw [hm]; ring⟩
          have hrn : r ∣ n := dvd_trans hrm ⟨2, by rw [hm, mul_comm]⟩
          set f := n.factorization r
          have hf1 : 1 ≤ f := (hr.dvd_iff_one_le_factorization hn0).mp hrn
          have hrf : r ^ f ∣ n := Nat.ordProj_dvd n r
          have hrf1 : ¬ r ^ (f + 1) ∣ n := by
            intro hd; have := (hr.pow_dvd_iff_le_factorization hn0).mp hd; omega
          have hrdvd : r ^ (f - 1) * (r - 1) ∣ Nat.totient n :=
            totient_dvd_of_prime_pow_dvd hr hf1 hrf hrf1
          have hrle : r ^ (f - 1) * (r - 1) ≤ Nat.totient n := Nat.le_of_dvd hpos hrdvd
          have hr3 : 2 ≤ r - 1 := by have := hr.two_le; omega
          have hrfpos : 1 ≤ r ^ (f - 1) := Nat.one_le_pow _ _ hr.pos
          nlinarith
      · have hp3 : 2 ≤ p - 1 := by have := hp.two_le; omega
        have hpepos : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ hp.pos
        nlinarith
    omega
  · rintro (rfl | rfl) <;> norm_num

/-- **Theorem 3(a) — Fixed `s = 3` congruence dichotomy.**
For every prime `q > 17` with `q ≡ 17 (mod 30)`, `X_{8q}` is either empty (when `8q + 1`
is composite) or the two-element set `{8q + 1, 2(8q + 1)}` (when `8q + 1` is prime);
in particular `|X_{8q}| ∈ {0, 2}`. -/
theorem open_problem_16a_s3_explicit {q : ℕ} (hq : q.Prime) (hq17 : 17 < q)
    (hmod : q % 30 = 17) :
    (totientFiber (2 ^ 3 * q) = ∅ ∧ ¬ (8 * q + 1).Prime) ∨
    (totientFiber (2 ^ 3 * q) = {8 * q + 1, 2 * (8 * q + 1)} ∧ (8 * q + 1).Prime) := by
  have hq2 : q ≠ 2 := by omega
  have hchar := totient_fiber_two_pow_mul_prime (s := 3) (q := q) (by omega) hq hq2
  have hb2 : branch2 3 q = ∅ := by
    ext n; simp only [branch2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨u, _hu1, hu3, hq_eq, _⟩
    have : 2 ^ u ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hu3
    omega
  have hnp1 : ¬ (2 ^ 1 * q + 1).Prime := by
    intro hP
    have h5 : 5 ∣ 2 ^ 1 * q + 1 := by omega
    have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hP).mp h5
    omega
  have hnp2 : ¬ (2 ^ 2 * q + 1).Prime := by
    intro hP
    have h3 : 3 ∣ 2 ^ 2 * q + 1 := by omega
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hP).mp h3
    omega
  have hfib : totientFiber (2 ^ 3 * q) = branch1 3 q 3 := by
    rw [hchar, hb2, Set.union_empty]
    ext n
    simp only [Set.mem_iUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨r, ⟨hr1, hr3⟩, hr_mem⟩
      interval_cases r
      · rw [branch1, ite_eq_right hnp1] at hr_mem; exact False.elim hr_mem
      · rw [branch1, ite_eq_right hnp2] at hr_mem; exact False.elim hr_mem
      · exact hr_mem
    · intro h3; exact ⟨3, ⟨by omega, le_refl 3⟩, h3⟩
  by_cases hP3 : (8 * q + 1).Prime
  · right
    refine ⟨?_, hP3⟩
    rw [hfib, branch1, ite_eq_left (by simpa using hP3)]
    simp only [Nat.sub_self, pow_zero, totientFiber_one]
    ext n
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨m, (rfl | rfl), rfl⟩
      · left; ring
      · right; ring
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inl rfl, by ring⟩
      · exact ⟨2, Or.inr rfl, by ring⟩
  · left
    refine ⟨?_, hP3⟩
    rw [hfib, branch1, ite_eq_right (by simpa using hP3)]

/-- Both values `0` and `2` in Theorem 3(a) are realized: `q = 47` gives `X_{376} = ∅`
and `q = 107` gives `X_{856} = {857, 1714}`. -/
theorem open_problem_16a_s3_witnesses :
    totientFiber (2 ^ 3 * 47) = ∅ ∧
    totientFiber (2 ^ 3 * 107) = {857, 1714} := by
  have h47 : Nat.Prime 47 := by norm_num
  have h107 : Nat.Prime 107 := by norm_num
  have h377 : ¬ Nat.Prime (8 * 47 + 1) := by
    intro h
    have h13 : 13 ∣ 8 * 47 + 1 := by norm_num
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 13) h).mp h13
    omega
  have h857 : Nat.Prime (8 * 107 + 1) := by norm_num
  constructor
  · rcases open_problem_16a_s3_explicit h47 (by omega) (by norm_num) with ⟨h, _⟩ | ⟨_, hp⟩
    · exact h
    · exact absurd hp h377
  · rcases open_problem_16a_s3_explicit h107 (by omega) (by norm_num) with ⟨_, hnp⟩ | ⟨h, _⟩
    · exact absurd h857 hnp
    · simpa using h

/-- **Theorem 3(b) — Uniform Obstruction across all `s ≥ 1` (Sierpiński Characterization).**
Let `q` be an odd prime that is not a Fermat prime (`∀ u, q ≠ 2^u + 1`).
Then `|X_{2^s q}| ≤ 2` holds for all `s ≥ 1` if and only if `2^r * q + 1` is composite
for all `r ≥ 1` (i.e., `q` is a Sierpiński prime), in which case `X_{2^s q} = ∅` for all `s ≥ 1`. -/
theorem open_problem_16a_uniform_sierpinski {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hnotFermat : ∀ u, q ≠ 2 ^ u + 1) :
    (∀ s ≥ 1, ∀ a b c, a ∈ totientFiber (2 ^ s * q) →
      b ∈ totientFiber (2 ^ s * q) → c ∈ totientFiber (2 ^ s * q) →
      a = b ∨ a = c ∨ b = c) ↔
    (∀ r ≥ 1, ¬ (2 ^ r * q + 1).Prime) := by
  constructor
  · intro hle2 r hr hP
    -- At s = r + 1, Branch 1 at r contains {3P, 4P, 6P} since φ(3) = φ(4) = φ(6) = 2
    have hchar := totient_fiber_two_pow_mul_prime (s := r + 1) (q := q) (by omega) hq hq2
    have h3 : 3 ∈ totientFiber (2 ^ (r + 1 - r)) := by
      simp [totientFiber, Nat.totient_prime Nat.prime_three]
    have h4 : 4 ∈ totientFiber (2 ^ (r + 1 - r)) := by
      simp [totientFiber]; decide
    have h6 : 6 ∈ totientFiber (2 ^ (r + 1 - r)) := by
      simp [totientFiber]; decide
    set P := 2 ^ r * q + 1
    have hPpos : 0 < P := by positivity
    have mem_of : ∀ m ∈ totientFiber (2 ^ (r + 1 - r)), m * P ∈ totientFiber (2 ^ (r + 1) * q) := by
      intro m hm
      rw [hchar]; left; simp only [Set.mem_iUnion, Finset.mem_Icc]
      exact ⟨r, ⟨hr, by omega⟩, by rw [branch1, ite_eq_left hP]; exact ⟨m, hm, rfl⟩⟩
    have htri := hle2 (r + 1) (by omega) (3 * P) (4 * P) (6 * P)
      (mem_of 3 h3) (mem_of 4 h4) (mem_of 6 h6)
    rcases htri with h | h | h
    · have := Nat.eq_of_mul_eq_mul_right hPpos h; omega
    · have := Nat.eq_of_mul_eq_mul_right hPpos h; omega
    · have := Nat.eq_of_mul_eq_mul_right hPpos h; omega
  · intro hSierp s hs a b c ha _ _
    have hchar := totient_fiber_two_pow_mul_prime hs hq hq2
    rw [hchar] at ha
    exfalso
    rcases ha with h1 | h2
    · simp only [Set.mem_iUnion, Finset.mem_Icc] at h1
      obtain ⟨r, ⟨hr1, _⟩, hmem⟩ := h1
      rw [branch1, ite_eq_right (hSierp r hr1)] at hmem
      exact hmem
    · obtain ⟨u, _, _, hq_eq, _⟩ := h2
      exact hnotFermat u hq_eq

end HeOpenProblem16

#print axioms HeOpenProblem16.totient_fiber_two_pow_mul_prime
#print axioms HeOpenProblem16.branch1_disjoint
#print axioms HeOpenProblem16.branch1_disjoint_branch2
#print axioms HeOpenProblem16.totient_fiber_no_singleton
#print axioms HeOpenProblem16.totient_fiber_ncard_ne_one
#print axioms HeOpenProblem16.open_problem_16a_s3_explicit
#print axioms HeOpenProblem16.open_problem_16a_s3_witnesses
#print axioms HeOpenProblem16.open_problem_16a_uniform_sierpinski

#check HeOpenProblem16.totient_fiber_two_pow_mul_prime
#check HeOpenProblem16.branch1_disjoint
#check HeOpenProblem16.branch1_disjoint_branch2
#check HeOpenProblem16.totient_fiber_no_singleton
#check HeOpenProblem16.totient_fiber_ncard_ne_one
#check HeOpenProblem16.open_problem_16a_s3_explicit
#check HeOpenProblem16.open_problem_16a_s3_witnesses
#check HeOpenProblem16.open_problem_16a_uniform_sierpinski
