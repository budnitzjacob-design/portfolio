import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Two known counterexamples to Kohen's first-zero bound

Kohen, J. Integer Sequences 29 (2026), Art. 26.4.2, §1.1 and Conjecture 13,
also arXiv:2503.21988v1, Conjecture 1. The unconditional bound in
Proposition 12 is unaffected.

Prior examples: Offutt, arXiv:2504.19031, §4.2, P₃ (see also Google DeepMind,
formal-papers-2025, leastZero_additionalPoly3), and the TrureTuring project,
issue 43309, for the prime two. The present replay proves both full prefixes
over the integers via verified polynomial arithmetic modulo the respective primes.
Minimality among positive degrees is discussed separately in the manuscript.
-/

open LaurentPolynomial Polynomial

namespace KohenConj13

/-- The Laurent degree `deg(P) = max { |i| : [x^i] P ≠ 0 }` of a one-variable Laurent polynomial
over `ℤ`, matching Kohen (2026, §1.1) on nonempty support, and zero for empty support. -/
noncomputable def laurentDeg (P : LaurentPolynomial ℤ) : ℕ :=
  P.coeff.support.sup Int.natAbs

/-- Statement of Kohen's Conjecture 13 (JIS Vol. 29 (2026), Article 26.4.2):
for every prime `p` and one-variable Laurent polynomial `P ∈ ℤ[x, x⁻¹]`,
if `p ∣ ct[P^n]` for some `n`, then `p ∣ ct[P^{n₀}]` for some `n₀ < p ^ deg(P)`. -/
def KohenConjecture13 : Prop :=
  ∀ (p : ℕ), Nat.Prime p →
    ∀ (P : LaurentPolynomial ℤ),
      (∃ n : ℕ, (p : ℤ) ∣ (P ^ n).coeff 0) →
      ∃ n₀ : ℕ, n₀ < p ^ laurentDeg P ∧ (p : ℤ) ∣ (P ^ n₀).coeff 0

/-! ### List-based polynomial arithmetic over `ZMod p` for kernel-checked evaluation -/

section ListPoly

variable {R : Type*} [CommSemiring R]

/-- Interpret a list of coefficients `[c₀, c₁, ..., c_d]` as the polynomial `∑ c_i X^i`. -/
noncomputable def listToPoly : List R → Polynomial R
  | [] => 0
  | a :: l => Polynomial.C a + Polynomial.X * listToPoly l

@[simp]
lemma listToPoly_nil : listToPoly ([] : List R) = 0 := rfl

@[simp]
lemma listToPoly_cons (a : R) (l : List R) :
    listToPoly (a :: l) = Polynomial.C a + Polynomial.X * listToPoly l := rfl

lemma coeff_listToPoly (l : List R) (k : ℕ) :
    (listToPoly l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k => simp [ih]

/-- Addition of coefficient lists. -/
def listAdd : List R → List R → List R
  | [], l => l
  | l, [] => l
  | a :: l₁, b :: l₂ => (a + b) :: listAdd l₁ l₂

lemma listToPoly_listAdd (l₁ l₂ : List R) :
    listToPoly (listAdd l₁ l₂) = listToPoly l₁ + listToPoly l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp [listAdd]
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp [listAdd]
    | cons b l₂ =>
      simp only [listAdd, listToPoly_cons, ih, map_add, mul_add]
      ring

/-- Scalar multiplication of a coefficient list. -/
def listScale (a : R) (l : List R) : List R :=
  l.map (a * ·)

lemma listToPoly_listScale (a : R) (l : List R) :
    listToPoly (listScale a l) = Polynomial.C a * listToPoly l := by
  induction l with
  | nil => simp [listScale]
  | cons b l ih =>
    change Polynomial.C (a * b) + Polynomial.X * listToPoly (listScale a l) = _
    rw [ih, listToPoly_cons, map_mul]
    ring

/-- Multiplication of coefficient lists. -/
def listMul : List R → List R → List R
  | [], _ => []
  | a :: l₁, l₂ => listAdd (listScale a l₂) (0 :: listMul l₁ l₂)

lemma listToPoly_listMul (l₁ l₂ : List R) :
    listToPoly (listMul l₁ l₂) = listToPoly l₁ * listToPoly l₂ := by
  induction l₁ with
  | nil => simp [listMul]
  | cons a l₁ ih =>
    simp only [listMul, listToPoly_listAdd, listToPoly_listScale, listToPoly_cons, ih, map_zero,
      zero_add]
    ring

/-- Power of a coefficient list. -/
def listPow (l : List R) : ℕ → List R
  | 0 => [1]
  | n + 1 => listMul l (listPow l n)

lemma listToPoly_listPow (l : List R) (n : ℕ) :
    listToPoly (listPow l n) = (listToPoly l) ^ n := by
  induction n with
  | zero => simp [listPow]
  | succ n ih =>
    simp only [listPow, listToPoly_listMul, ih, pow_succ']

end ListPoly

/-! ### Bridging Laurent polynomial constant terms to ordinary polynomial coefficients mod `p` -/

lemma coeff_T_neg_mul_toLaurent (R : Polynomial ℤ) (k : ℕ) :
    (T (-(k : ℤ)) * toLaurent R).coeff 0 = R.coeff k := by
  induction R using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hf, hg]
  | monomial j a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, toLaurent_C, map_pow, toLaurent_X, T_pow]
    have hmul : T (-(k : ℤ)) * (LaurentPolynomial.C a * T ((j : ℤ) * 1)) =
        LaurentPolynomial.C a * T ((j : ℤ) - (k : ℤ)) := by
      rw [mul_left_comm, ← T_add]; congr 2; ring
    rw [hmul, ← single_eq_C_mul_T, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    change (Finsupp.single ((j : ℤ) - (k : ℤ)) a) 0 = _
    rw [Finsupp.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
      simp [hne, Ne.symm hjk]

lemma laurent_shift_pow_coeff (P : LaurentPolynomial ℤ) (Q : Polynomial ℤ) (s : ℕ)
    (hPQ : P = T (-(s : ℤ)) * toLaurent Q) (n : ℕ) :
    (P ^ n).coeff 0 = (Q ^ n).coeff (s * n) := by
  rw [hPQ, mul_pow, T_pow, ← map_pow]
  have h1 : (n : ℤ) * (-(s : ℤ)) = -((s * n : ℕ) : ℤ) := by push_cast; ring
  rw [h1, coeff_T_neg_mul_toLaurent]

lemma dvd_coeff_iff_zmod (p : ℕ) (Q : Polynomial ℤ) (k : ℕ) :
    ((p : ℤ) ∣ Q.coeff k) ↔
      (Q.map (Int.castRingHom (ZMod p))).coeff k = 0 := by
  rw [Polynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma coeff_pow_zmod_eq_listPow {p : ℕ} (Q : Polynomial ℤ) (l : List (ZMod p))
    (hl : Q.map (Int.castRingHom (ZMod p)) = listToPoly l) (n k : ℕ) :
    ((Q ^ n).map (Int.castRingHom (ZMod p))).coeff k = (listPow l n).getD k 0 := by
  rw [Polynomial.map_pow, hl, ← listToPoly_listPow, coeff_listToPoly]

/-! ### Counterexample 1: Minimal prime (`p = 2`, `deg(P₂) = 3`, first zero `n₀ = 15 ≥ 8`) -/

/-- The Laurent polynomial `P₂(x) = x⁻² + 1 + x³ ∈ ℤ[x, x⁻¹]`. -/
noncomputable def P2 : LaurentPolynomial ℤ :=
  T (-2) + 1 + T 3

/-- The shifted ordinary polynomial `Q₂(x) = 1 + x² + x⁵ ∈ ℤ[x]`. -/
noncomputable def Q2 : Polynomial ℤ :=
  1 + X ^ 2 + X ^ 5

/-- Coefficient list of `Q₂ mod 2`. -/
def l2 : List (ZMod 2) := [1, 0, 1, 0, 0, 1]

lemma P2_eq_shift : P2 = T (-(2 : ℕ)) * toLaurent Q2 := by
  simp only [P2, Q2, map_add, map_one, map_pow, toLaurent_X, mul_add, mul_one]
  rw [T_pow, T_pow, ← T_add, ← T_add]
  norm_num

lemma Q2_map_zmod2 : Q2.map (Int.castRingHom (ZMod 2)) = listToPoly l2 := by
  simp only [Q2, l2, listToPoly, Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow,
    Polynomial.map_X, map_one, map_zero]
  ring

lemma P2_coeff_zmod2 (n : ℕ) :
    ((2 : ℤ) ∣ (P2 ^ n).coeff 0) ↔ (listPow l2 n).getD (2 * n) 0 = 0 := by
  rw [laurent_shift_pow_coeff P2 Q2 2 P2_eq_shift n,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, dvd_coeff_iff_zmod 2,
    coeff_pow_zmod_eq_listPow Q2 l2 Q2_map_zmod2 n (2 * n)]

lemma laurentDeg_P2 : laurentDeg P2 = 3 := by
  have hsub : P2.coeff.support ⊆ ({-2, 0, 3} : Finset ℤ) := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨h1, h2, h3⟩ := hnot
    have hc : P2.coeff i = 0 := by
      have hP2 : P2 = T (-2) + T 0 + T 3 := by simp [P2, T_zero]
      rw [hP2, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.add_apply, T_apply, T_apply, T_apply]
      have ha : (-2 : ℤ) ≠ i := fun h => h1 h.symm
      have hb : (0 : ℤ) ≠ i := fun h => h2 h.symm
      have hc' : (3 : ℤ) ≠ i := fun h => h3 h.symm
      simp [ha, hb, hc']
    exact hi hc
  have h3mem : (3 : ℤ) ∈ P2.coeff.support := by
    rw [Finsupp.mem_support_iff]
    have hc : P2.coeff 3 = 1 := by
      have hP2 : P2 = T (-2) + T 0 + T 3 := by simp [P2, T_zero]
      rw [hP2, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.add_apply, T_apply, T_apply, T_apply]
      decide
    simp [hc]
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    have := hsub hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> decide
  · exact Finset.le_sup (f := Int.natAbs) h3mem

lemma witness_p2_d3 :
    Nat.Prime 2 ∧
    laurentDeg P2 = 3 ∧
    ((2 : ℤ) ∣ (P2 ^ 15).coeff 0) ∧
    ∀ n < 15, ¬ ((2 : ℤ) ∣ (P2 ^ n).coeff 0) := by
  refine ⟨by decide, laurentDeg_P2, ?_, ?_⟩
  · rw [P2_coeff_zmod2 15]
    decide
  · intro n hn
    rw [P2_coeff_zmod2 n]
    have hcheck : ∀ m ∈ List.range 15, (listPow l2 m).getD (2 * m) 0 ≠ 0 := by decide
    exact hcheck n (List.mem_range.mpr hn)

theorem kohen_conj13_disproved_p2_d3 : ¬ KohenConjecture13 := by
  intro hconj
  obtain ⟨hp, hdeg, h15, hlt⟩ := witness_p2_d3
  obtain ⟨n₀, hn₀_lt, hn₀_dvd⟩ := hconj 2 hp P2 ⟨15, h15⟩
  rw [hdeg] at hn₀_lt
  exact hlt n₀ (by omega) hn₀_dvd

/-! ### Counterexample 2: Degree two (`p = 3`, `deg(P₃) = 2`, first zero `n₀ = 23 ≥ 9`) -/

/-- The Laurent polynomial `P₃(x) = 2x⁻² + x⁻¹ + 1 + x + x² ∈ ℤ[x, x⁻¹]`. -/
noncomputable def P3 : LaurentPolynomial ℤ :=
  2 * T (-2) + T (-1) + 1 + T 1 + T 2

/-- The shifted ordinary polynomial `Q₃(x) = 2 + x + x² + x³ + x⁴ ∈ ℤ[x]`. -/
noncomputable def Q3 : Polynomial ℤ :=
  2 + X + X ^ 2 + X ^ 3 + X ^ 4

/-- Coefficient list of `Q₃ mod 3`. -/
def l3 : List (ZMod 3) := [2, 1, 1, 1, 1]

lemma P3_eq_shift : P3 = T (-(2 : ℕ)) * toLaurent Q3 := by
  simp only [P3, Q3, map_add, map_ofNat, map_pow, toLaurent_X, mul_add]
  rw [T_pow, T_pow, T_pow, ← T_add, ← T_add, ← T_add, ← T_add]
  have h1 : T (-2 : ℤ) * (2 : LaurentPolynomial ℤ) = 2 * T (-2 : ℤ) := mul_comm _ _
  rw [show -(2 : ℕ) = (-2 : ℤ) from rfl, h1]
  norm_num

lemma Q3_map_zmod3 : Q3.map (Int.castRingHom (ZMod 3)) = listToPoly l3 := by
  simp only [Q3, l3, listToPoly, Polynomial.map_add, Polynomial.map_ofNat,
    Polynomial.map_pow, Polynomial.map_X, map_ofNat, map_one]
  ring

lemma P3_coeff_zmod3 (n : ℕ) :
    ((3 : ℤ) ∣ (P3 ^ n).coeff 0) ↔ (listPow l3 n).getD (2 * n) 0 = 0 := by
  rw [laurent_shift_pow_coeff P3 Q3 2 P3_eq_shift n,
    show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, dvd_coeff_iff_zmod 3,
    coeff_pow_zmod_eq_listPow Q3 l3 Q3_map_zmod3 n (2 * n)]

lemma laurentDeg_P3 : laurentDeg P3 = 2 := by
  have hP3 : P3 = LaurentPolynomial.C 2 * T (-2) + T (-1) + T 0 + T 1 + T 2 := by
    simp [P3, T_zero]
  have hsub : P3.coeff.support ⊆ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨h1, h2, h3, h4, h5⟩ := hnot
    have hc : P3.coeff i = 0 := by
      rw [hP3, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.add_apply, ← single_eq_C_mul_T, T_apply, T_apply, T_apply, T_apply]
      have h0 : (AddMonoidAlgebra.single (-2 : ℤ) (2 : ℤ)).coeff i = 0 := by
        change (Finsupp.single (-2 : ℤ) (2 : ℤ)) i = 0
        rw [Finsupp.single_apply]
        have ha : (-2 : ℤ) ≠ i := fun h => h1 h.symm
        simp [ha]
      have hb : (-1 : ℤ) ≠ i := fun h => h2 h.symm
      have hc' : (0 : ℤ) ≠ i := fun h => h3 h.symm
      have hd : (1 : ℤ) ≠ i := fun h => h4 h.symm
      have he : (2 : ℤ) ≠ i := fun h => h5 h.symm
      rw [h0]
      simp [hb, hc', hd, he]
    exact hi hc
  have h2mem : (2 : ℤ) ∈ P3.coeff.support := by
    rw [Finsupp.mem_support_iff]
    have hc : P3.coeff 2 = 1 := by
      rw [hP3, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.add_apply, ← single_eq_C_mul_T, T_apply, T_apply, T_apply, T_apply]
      have h0 : (AddMonoidAlgebra.single (-2 : ℤ) (2 : ℤ)).coeff 2 = 0 := by
        change (Finsupp.single (-2 : ℤ) (2 : ℤ)) 2 = 0
        rw [Finsupp.single_apply]
        decide
      rw [h0]; decide
    simp [hc]
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    have := hsub hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  · exact Finset.le_sup (f := Int.natAbs) h2mem

lemma witness_p3_d2 :
    Nat.Prime 3 ∧
    laurentDeg P3 = 2 ∧
    ((3 : ℤ) ∣ (P3 ^ 23).coeff 0) ∧
    ∀ n < 23, ¬ ((3 : ℤ) ∣ (P3 ^ n).coeff 0) := by
  refine ⟨by decide, laurentDeg_P3, ?_, ?_⟩
  · rw [P3_coeff_zmod3 23]
    decide
  · intro n hn
    rw [P3_coeff_zmod3 n]
    have hcheck : ∀ m ∈ List.range 23, (listPow l3 m).getD (2 * m) 0 ≠ 0 := by decide
    exact hcheck n (List.mem_range.mpr hn)

theorem kohen_conj13_disproved_p3_d2 : ¬ KohenConjecture13 := by
  intro hconj
  obtain ⟨hp, hdeg, h23, hlt⟩ := witness_p3_d2
  obtain ⟨n₀, hn₀_lt, hn₀_dvd⟩ := hconj 3 hp P3 ⟨23, h23⟩
  rw [hdeg] at hn₀_lt
  exact hlt n₀ (by omega) hn₀_dvd

/-- Main theorem: Kohen's Conjecture 13 is false. -/
theorem not_kohen_conjecture_13 : ¬ KohenConjecture13 :=
  kohen_conj13_disproved_p3_d2

/-- The same assertion restricted to positive Laurent degree. -/
def PositiveDegreeCutoff : Prop :=
  ∀ (p : ℕ), Nat.Prime p →
    ∀ (P : LaurentPolynomial ℤ), 0 < laurentDeg P →
      (∃ n : ℕ, (p : ℤ) ∣ (P ^ n).coeff 0) →
      ∃ n₀ : ℕ, n₀ < p ^ laurentDeg P ∧ (p : ℤ) ∣ (P ^ n₀).coeff 0

theorem not_positive_degree_cutoff : ¬ PositiveDegreeCutoff := by
  intro h
  obtain ⟨hp, hd, hz, he⟩ := witness_p2_d3
  obtain ⟨n, hn, hzero⟩ := h 2 hp P2 (by omega) ⟨15, hz⟩
  rw [hd] at hn
  exact he n (by omega) hzero

end KohenConj13

#print axioms KohenConj13.not_kohen_conjecture_13
#print axioms KohenConj13.witness_p2_d3
#print axioms KohenConj13.witness_p3_d2
#print axioms KohenConj13.kohen_conj13_disproved_p2_d3
#print axioms KohenConj13.kohen_conj13_disproved_p3_d2

#print axioms KohenConj13.not_positive_degree_cutoff
#print KohenConj13.laurentDeg
#print KohenConj13.KohenConjecture13
#print KohenConj13.PositiveDegreeCutoff
#print KohenConj13.P2
#print KohenConj13.P3
#check KohenConj13.witness_p2_d3
#check KohenConj13.witness_p3_d2
#check KohenConj13.kohen_conj13_disproved_p2_d3
#check KohenConj13.kohen_conj13_disproved_p3_d2
#check KohenConj13.not_kohen_conjecture_13
#check KohenConj13.not_positive_degree_cutoff
