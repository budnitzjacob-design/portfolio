import Mathlib

/-!
# Proof of Conjecture 13 of Butler, Hadaway, Lenius, Martens, and Moats (JIS 2026)

We prove Conjecture 13 of S. Butler, K. Hadaway, V. Lenius, P. Martens, and M. Moats,
"Lucky Cars and Lucky Spots in Parking Functions", *Journal of Integer Sequences*,
Vol. 29 (2026), Article 26.1.1 (`arXiv:2412.07873`).
-/

namespace HadawayConj13

open Finset BigOperators Polynomial Filter Topology

/-! ## Part 1: Polynomial `f_j`, Leading Coefficient `r_j`, and Algebraic Reduction -/

/-- The rational binomial polynomial `C(x, m) = x(x-1)⋯(x-m+1) / m!` in `ℚ[X]`. -/
noncomputable def choosePoly (m : ℕ) : Polynomial ℚ :=
  C ((m.factorial : ℚ)⁻¹) * descPochhammer ℚ m

lemma choosePoly_eval_nat (m n : ℕ) :
    (choosePoly m).eval (n : ℚ) = (n.choose m : ℚ) := by
  simp only [choosePoly, eval_mul, eval_C]
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hfac : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hfac]

lemma choosePoly_natDegree (m : ℕ) : (choosePoly m).natDegree = m := by
  unfold choosePoly
  rw [natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))]
  exact descPochhammer_natDegree ℚ m

lemma choosePoly_leadingCoeff (m : ℕ) :
    (choosePoly m).leadingCoeff = (m.factorial : ℚ)⁻¹ := by
  unfold choosePoly
  rw [leadingCoeff_mul, leadingCoeff_C, (monic_descPochhammer ℚ m).leadingCoeff, mul_one]

/-- The polynomial `f_j(x) ∈ ℚ[X]` for `j ≥ 2`:
`f_j(x) = (1 / (2j)) ∑_{m=0}^{j-2} C(x, m) * j^m * (x - j + 1)^(j - 2 - m)`. -/
noncomputable def fPoly (j : ℕ) : Polynomial ℚ :=
  C ((1 : ℚ) / (2 * j : ℚ)) *
    ∑ m ∈ range (j - 1),
      C ((j : ℚ) ^ m) * (choosePoly m * (X - C ((j : ℚ) - 1)) ^ (j - 2 - m))

/-- The rational leading coefficient `r_j = (1 / (2j)) ∑_{m=0}^{j-2} j^m / m!`. -/
def rCoeff (j : ℕ) : ℚ :=
  ((1 : ℚ) / (2 * j : ℚ)) * ∑ m ∈ range (j - 1), ((j : ℚ) ^ m) / (m.factorial : ℚ)

lemma rCoeff_pos (j : ℕ) (hj : 2 ≤ j) : 0 < rCoeff j := by
  unfold rCoeff
  apply mul_pos
  · positivity
  · apply Finset.sum_pos
    · intro m _
      positivity
    · exact Finset.nonempty_range_iff.mpr (by omega)

lemma fPoly_eval_nat (j n : ℕ) (hjn : j ≤ n) :
    (fPoly j).eval (n : ℚ) =
      ((1 : ℚ) / (2 * j : ℚ)) *
        ∑ m ∈ range (j - 1),
          (n.choose m : ℚ) * (j : ℚ) ^ m * ((n - j + 1 : ℕ) : ℚ) ^ (j - 2 - m) := by
  unfold fPoly
  rw [eval_mul, eval_C, ← Polynomial.coe_evalRingHom, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_sub, eval_X,
    choosePoly_eval_nat]
  have hsub : (n : ℚ) - ((j : ℚ) - 1) = ((n - j + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_sub hjn, Nat.cast_one]
    ring
  rw [hsub]
  ring

lemma fPoly_coeff_top (j : ℕ) (hj : 2 ≤ j) :
    (fPoly j).coeff (j - 2) = rCoeff j := by
  unfold fPoly rCoeff
  rw [coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum]
  congr 1
  simp only [Polynomial.lcoeff_apply]
  apply Finset.sum_congr rfl
  intro m hm
  rw [mem_range] at hm
  rw [coeff_C_mul]
  have hdeg1 : (choosePoly m).natDegree = m := choosePoly_natDegree m
  have hmon2 : ((X - C ((j : ℚ) - 1)) ^ (j - 2 - m)).Monic :=
    (monic_X_sub_C _).pow _
  have hdeg2 : ((X - C ((j : ℚ) - 1)) ^ (j - 2 - m)).natDegree = j - 2 - m := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hsum : m + (j - 2 - m) = j - 2 := by omega
  have hcoeff : (choosePoly m * (X - C ((j : ℚ) - 1)) ^ (j - 2 - m)).coeff (j - 2) =
      (m.factorial : ℚ)⁻¹ := by
    have hlc_ne : (choosePoly m).leadingCoeff * ((X - C ((j : ℚ) - 1)) ^ (j - 2 - m)).leadingCoeff ≠ 0 := by
      rw [choosePoly_leadingCoeff, hmon2.leadingCoeff, mul_one]
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    have hdeg : (choosePoly m * (X - C ((j : ℚ) - 1)) ^ (j - 2 - m)).natDegree = j - 2 := by
      rw [natDegree_mul' hlc_ne, hdeg1, hdeg2, hsum]
    have hlc : (choosePoly m * (X - C ((j : ℚ) - 1)) ^ (j - 2 - m)).leadingCoeff =
        (m.factorial : ℚ)⁻¹ := by
      rw [leadingCoeff_mul, choosePoly_leadingCoeff, hmon2.leadingCoeff, mul_one]
    rw [← hlc, Polynomial.leadingCoeff, hdeg]
  rw [hcoeff, div_eq_mul_inv]

lemma fPoly_natDegree_le (j : ℕ) (hj : 2 ≤ j) : (fPoly j).natDegree ≤ j - 2 := by
  unfold fPoly
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_sum_le_of_forall_le _ _ ?_)
  intro m hm
  rw [mem_range] at hm
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_mul_le).trans ?_
  rw [choosePoly_natDegree, natDegree_pow, natDegree_X_sub_C, mul_one]
  omega

lemma fPoly_natDegree (j : ℕ) (hj : 2 ≤ j) : (fPoly j).natDegree = j - 2 := by
  apply le_antisymm (fPoly_natDegree_le j hj)
  apply le_natDegree_of_ne_zero
  rw [fPoly_coeff_top j hj]
  exact ne_of_gt (rCoeff_pos j hj)

lemma fPoly_leadingCoeff (j : ℕ) (hj : 2 ≤ j) : (fPoly j).leadingCoeff = rCoeff j := by
  rw [Polynomial.leadingCoeff, fPoly_natDegree j hj, fPoly_coeff_top j hj]

/-! ### Key Binomial Identities -/

/-- Weighted binomial sum: `∑_{m=0}^n C(n, m) * m * c^m * X^(n - m) = n * c * (X + c)^(n - 1)`. -/
lemma sum_choose_mul_pow (n : ℕ) (c X : ℚ) :
    ∑ m ∈ range (n + 1), (n.choose m : ℚ) * (m : ℚ) * c ^ m * X ^ (n - m) =
      (n : ℚ) * c * (X + c) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    have h1 : ∀ m ∈ range (n + 1),
        ((n + 1).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) * c ^ (m + 1) * X ^ (n + 1 - (m + 1)) =
          ((n + 1 : ℕ) : ℚ) * c * ((n.choose m : ℚ) * c ^ m * X ^ (n - m)) := by
      intro m _
      have hch : (n + 1).choose (m + 1) * (m + 1) = (n + 1) * n.choose m := by
        have := Nat.add_one_mul_choose_eq n m
        linarith
      have hchQ : ((n + 1).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) =
          ((n + 1 : ℕ) : ℚ) * (n.choose m : ℚ) := by
        exact_mod_cast hch
      rw [Nat.add_sub_add_right, pow_succ, hchQ]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have hbin := add_pow c X n
    rw [add_comm c X] at hbin
    rw [hbin]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    ring

/-- Main binomial cancellation lemma for `k < n`. -/
lemma binomial_weighted_sum (n j k : ℕ) (c : ℚ) (hkn : k < n) :
    ∑ m ∈ Ico k (n + 1),
      (n.choose m : ℚ) * (m.choose k : ℚ) * c ^ (m - k) *
        ((m : ℚ) - (j : ℚ) + 1) * ((n : ℚ) - j + 1) ^ (n - m) =
      (n.choose k : ℚ) * (((n : ℚ) - j + 1 + c) ^ (n - k - 1)) *
        (((n - k : ℕ) : ℚ) * c + ((k : ℚ) - j + 1) * ((n : ℚ) - j + 1 + c)) := by
  set X : ℚ := (n : ℚ) - j + 1
  have hreindex :
      ∑ m ∈ Ico k (n + 1),
        (n.choose m : ℚ) * (m.choose k : ℚ) * c ^ (m - k) *
          ((m : ℚ) - (j : ℚ) + 1) * X ^ (n - m) =
      (n.choose k : ℚ) *
        ∑ t ∈ range (n - k + 1),
          ((n - k).choose t : ℚ) * c ^ t * ((t : ℚ) + ((k : ℚ) - j + 1)) * X ^ (n - k - t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m - k) ?_ ?_ ?_ ?_
    · intro m hm
      rw [mem_Ico] at hm
      rw [mem_range]
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      rw [mem_Ico] at hm₁ hm₂
      omega
    · intro t ht
      rw [mem_range] at ht
      refine ⟨t + k, ?_, by omega⟩
      rw [mem_Ico]
      omega
    · intro m hm
      rw [mem_Ico] at hm
      have hch : n.choose m * m.choose k = n.choose k * (n - k).choose (m - k) :=
        Nat.choose_mul (n := n) (k := m) (s := k) (by omega : k ≤ m)
      have hchQ : (n.choose m : ℚ) * (m.choose k : ℚ) =
          (n.choose k : ℚ) * ((n - k).choose (m - k) : ℚ) := by
        exact_mod_cast hch
      have hsub1 : n - m = n - k - (m - k) := by omega
      have hmQ : (m : ℚ) = ((m - k : ℕ) : ℚ) + (k : ℚ) := by
        have : m = (m - k) + k := by omega
        exact_mod_cast this
      rw [hsub1, hmQ]
      calc
        (n.choose m : ℚ) * (m.choose k : ℚ) * c ^ (m - k) *
            (((m - k : ℕ) : ℚ) + (k : ℚ) - (j : ℚ) + 1) * X ^ (n - k - (m - k))
          = ((n.choose m : ℚ) * (m.choose k : ℚ)) * c ^ (m - k) *
              (((m - k : ℕ) : ℚ) + ((k : ℚ) - j + 1)) * X ^ (n - k - (m - k)) := by ring
        _ = (n.choose k : ℚ) * ((n - k).choose (m - k) : ℚ) * c ^ (m - k) *
              (((m - k : ℕ) : ℚ) + ((k : ℚ) - j + 1)) * X ^ (n - k - (m - k)) := by rw [hchQ]
        _ = (n.choose k : ℚ) *
              (((n - k).choose (m - k) : ℚ) * c ^ (m - k) *
                (((m - k : ℕ) : ℚ) + ((k : ℚ) - j + 1)) * X ^ (n - k - (m - k))) := by ring
  rw [hreindex]
  have hsplit :
      ∑ t ∈ range (n - k + 1),
        ((n - k).choose t : ℚ) * c ^ t * ((t : ℚ) + ((k : ℚ) - j + 1)) * X ^ (n - k - t) =
      (∑ t ∈ range (n - k + 1), ((n - k).choose t : ℚ) * (t : ℚ) * c ^ t * X ^ (n - k - t)) +
      ((k : ℚ) - j + 1) *
        (∑ t ∈ range (n - k + 1), ((n - k).choose t : ℚ) * c ^ t * X ^ (n - k - t)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [hsplit, sum_choose_mul_pow]
  have hbin : ∑ t ∈ range (n - k + 1), ((n - k).choose t : ℚ) * c ^ t * X ^ (n - k - t) =
      (X + c) ^ (n - k) := by
    have h := add_pow c X (n - k)
    rw [add_comm c X] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [hbin]
  have hpow : (X + c) ^ (n - k) = (X + c) ^ (n - k - 1) * (X + c) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hpow]
  ring

/-- Special case 1: `k = 0, c = j` gives `X * (n + 1)^(n - 1)`. -/
lemma binomial_main_term (n j : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ range (n + 1),
      (n.choose m : ℚ) * (j : ℚ) ^ m * ((m : ℚ) - j + 1) * ((n : ℚ) - j + 1) ^ (n - m) =
      ((n : ℚ) - j + 1) * ((n : ℚ) + 1) ^ (n - 1) := by
  have h := binomial_weighted_sum n j 0 (j : ℚ) (by omega)
  simp only [Nat.Ico_zero_eq_range, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
    Nat.cast_zero, zero_sub, one_mul] at h
  rw [h]
  have h1 : (n : ℚ) - (j : ℚ) + 1 + (j : ℚ) = (n : ℚ) + 1 := by ring
  rw [h1]
  ring

/-- Special case 2: `k ≤ j - 2, c = j - 1 - k` vanishes identically! -/
lemma binomial_vanish_term (n j k : ℕ) (hjn : j ≤ n) (hk : k + 2 ≤ j) :
    ∑ m ∈ Ico k (n + 1),
      (n.choose m : ℚ) * (m.choose k : ℚ) * ((j - 1 - k : ℕ) : ℚ) ^ (m - k) *
        ((m : ℚ) - j + 1) * ((n : ℚ) - j + 1) ^ (n - m) = 0 := by
  have h := binomial_weighted_sum n j k ((j - 1 - k : ℕ) : ℚ) (by omega)
  rw [h]
  have hc : ((j - 1 - k : ℕ) : ℚ) = (j : ℚ) - 1 - (k : ℚ) := by
    have : (j - 1 - k) + k + 1 = j := by omega
    have hQ : ((j - 1 - k : ℕ) : ℚ) + (k : ℚ) + 1 = (j : ℚ) := by exact_mod_cast this
    linarith
  have hnk : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
    rw [Nat.cast_sub (by omega)]
  rw [hc, hnk]
  ring

open scoped Classical

/-! ## Part 2: Line Parking Functions and Abelian Invariance -/

/-- Existence of an unoccupied spot `≥ p` for any finite set `S : Finset ℕ`. -/
lemma exists_ge_not_mem (S : Finset ℕ) (p : ℕ) : ∃ s, p ≤ s ∧ s ∉ S := by
  refine ⟨S.sup id + p + 1, by omega, ?_⟩
  intro hmem
  have hle : S.sup id + p + 1 ≤ S.sup id := Finset.le_sup (f := id) hmem
  omega

/-- The spot where a car with preference `p` parks given occupied set `S`. -/
noncomputable def parkSpot (S : Finset ℕ) (p : ℕ) : ℕ :=
  Nat.find (exists_ge_not_mem S p)

lemma parkSpot_ge (S : Finset ℕ) (p : ℕ) : p ≤ parkSpot S p :=
  (Nat.find_spec (exists_ge_not_mem S p)).1

lemma parkSpot_not_mem (S : Finset ℕ) (p : ℕ) : parkSpot S p ∉ S :=
  (Nat.find_spec (exists_ge_not_mem S p)).2

lemma mem_of_le_lt_parkSpot (S : Finset ℕ) (p x : ℕ) (hpx : p ≤ x) (hx : x < parkSpot S p) :
    x ∈ S := by
  by_contra hnot
  exact Nat.find_min (exists_ge_not_mem S p) hx ⟨hpx, hnot⟩

lemma parkSpot_eq_iff (S : Finset ℕ) (p s : ℕ) :
    parkSpot S p = s ↔ p ≤ s ∧ s ∉ S ∧ ∀ x, p ≤ x → x < s → x ∈ S := by
  constructor
  · rintro rfl
    exact ⟨parkSpot_ge S p, parkSpot_not_mem S p, fun x h1 h2 => mem_of_le_lt_parkSpot S p x h1 h2⟩
  · rintro ⟨hps, hs, hmin⟩
    have hle : parkSpot S p ≤ s := Nat.find_min' (exists_ge_not_mem S p) ⟨hps, hs⟩
    by_contra hne
    have hlt : parkSpot S p < s := lt_of_le_of_ne hle hne
    exact parkSpot_not_mem S p (hmin _ (parkSpot_ge S p) hlt)

/-- One step of the parking process on `ℕ`. -/
noncomputable def parkStep (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  insert (parkSpot S p) S

lemma parkStep_card (S : Finset ℕ) (p : ℕ) : (parkStep S p).card = S.card + 1 := by
  rw [parkStep, Finset.card_insert_of_notMem (parkSpot_not_mem S p)]

lemma subset_parkStep (S : Finset ℕ) (p : ℕ) : S ⊆ parkStep S p :=
  Finset.subset_insert _ _

/-- Abelian (commutativity) property of parking steps: order of two arrivals does not
affect the resulting occupied set. -/
lemma parkStep_comm (S : Finset ℕ) (p q : ℕ) :
    parkStep (parkStep S p) q = parkStep (parkStep S q) p := by
  set s1 := parkSpot S p
  set s2 := parkSpot S q
  by_cases h12 : s1 = s2
  · set s := s1
    have hs1 : parkSpot S p = s := rfl
    have hs2 : parkSpot S q = s := h12.symm
    set s' := parkSpot (insert s S) s
    have hq' : parkSpot (insert s S) q = s' := by
      rw [parkSpot_eq_iff]
      refine ⟨le_trans (hs2 ▸ parkSpot_ge S q) (parkSpot_ge _ _), parkSpot_not_mem _ _, ?_⟩
      intro x hqx hxs'
      by_cases hxs : x < s
      · exact Finset.mem_insert_of_mem (mem_of_le_lt_parkSpot S q x hqx (hs2.symm ▸ hxs))
      · by_cases hxe : x = s
        · exact hxe ▸ Finset.mem_insert_self s S
        · exact mem_of_le_lt_parkSpot (insert s S) s x (by omega) hxs'
    have hp' : parkSpot (insert s S) p = s' := by
      rw [parkSpot_eq_iff]
      refine ⟨le_trans (hs1 ▸ parkSpot_ge S p) (parkSpot_ge _ _), parkSpot_not_mem _ _, ?_⟩
      intro x hpx hxs'
      by_cases hxs : x < s
      · exact Finset.mem_insert_of_mem (mem_of_le_lt_parkSpot S p x hpx (hs1.symm ▸ hxs))
      · by_cases hxe : x = s
        · exact hxe ▸ Finset.mem_insert_self s S
        · exact mem_of_le_lt_parkSpot (insert s S) s x (by omega) hxs'
    simp only [parkStep, hs1, hs2, hp', hq']
  · have hq' : parkSpot (insert s1 S) q = s2 := by
      rw [parkSpot_eq_iff]
      refine ⟨parkSpot_ge S q, ?_, ?_⟩
      · simp only [Finset.mem_insert, not_or]
        exact ⟨Ne.symm h12, parkSpot_not_mem S q⟩
      · intro x hqx hxs2
        exact Finset.mem_insert_of_mem (mem_of_le_lt_parkSpot S q x hqx hxs2)
    have hp' : parkSpot (insert s2 S) p = s1 := by
      rw [parkSpot_eq_iff]
      refine ⟨parkSpot_ge S p, ?_, ?_⟩
      · simp only [Finset.mem_insert, not_or]
        exact ⟨h12, parkSpot_not_mem S p⟩
      · intro x hpx hxs1
        exact Finset.mem_insert_of_mem (mem_of_le_lt_parkSpot S p x hpx hxs1)
    simp only [parkStep, show parkSpot S p = s1 from rfl, show parkSpot S q = s2 from rfl,
      hp', hq', Finset.insert_comm]

/-- Occupied set after parking a list of preferences starting from an initial occupied set `S`. -/
noncomputable def parkListFrom (S : Finset ℕ) (l : List ℕ) : Finset ℕ :=
  l.foldl parkStep S

/-- Occupied set after parking a list of preferences starting from the empty lot. -/
noncomputable def parkList (l : List ℕ) : Finset ℕ :=
  parkListFrom ∅ l

lemma parkListFrom_nil (S : Finset ℕ) : parkListFrom S [] = S := rfl

lemma parkListFrom_cons (S : Finset ℕ) (p : ℕ) (l : List ℕ) :
    parkListFrom S (p :: l) = parkListFrom (parkStep S p) l := rfl

lemma parkListFrom_append (S : Finset ℕ) (l₁ l₂ : List ℕ) :
    parkListFrom S (l₁ ++ l₂) = parkListFrom (parkListFrom S l₁) l₂ :=
  List.foldl_append

lemma subset_parkListFrom (S : Finset ℕ) (l : List ℕ) : S ⊆ parkListFrom S l := by
  induction l generalizing S with
  | nil => exact Finset.Subset.rfl
  | cons p l ih => exact (subset_parkStep S p).trans (ih (parkStep S p))

lemma parkListFrom_card (S : Finset ℕ) (l : List ℕ) :
    (parkListFrom S l).card = S.card + l.length := by
  induction l generalizing S with
  | nil => simp [parkListFrom]
  | cons p l ih =>
    rw [parkListFrom_cons, ih, parkStep_card, List.length_cons]
    omega

lemma parkList_card (l : List ℕ) : (parkList l).card = l.length := by
  simpa [parkList] using parkListFrom_card ∅ l

lemma parkListFrom_perm (S : Finset ℕ) {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    parkListFrom S l₁ = parkListFrom S l₂ := by
  induction h generalizing S with
  | nil => rfl
  | cons x _ ih => exact ih (parkStep S x)
  | swap x y l =>
    simp only [parkListFrom_cons]
    rw [parkStep_comm]
  | trans _ _ ih1 ih2 => exact (ih1 S).trans (ih2 S)

lemma parkList_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    parkList l₁ = parkList l₂ :=
  parkListFrom_perm ∅ h

/-- The spot where car `i` parks under preference tuple `w : Fin t → ℕ`. -/
noncomputable def parkedSpot {t : ℕ} (w : Fin t → ℕ) (i : Fin t) : ℕ :=
  parkSpot (parkList ((List.ofFn w).take i.val)) (w i)

lemma parkList_take_succ {t : ℕ} (w : Fin t → ℕ) (i : Fin t) :
    parkList ((List.ofFn w).take (i.val + 1)) =
      insert (parkedSpot w i) (parkList ((List.ofFn w).take i.val)) := by
  have htake : (List.ofFn w).take (i.val + 1) = (List.ofFn w).take i.val ++ [w i] := by
    rw [List.take_succ_eq_append_getElem (by simp)]
    simp
  rw [htake, parkList, parkListFrom_append]
  rfl

lemma parkList_take_subset {t : ℕ} (w : Fin t → ℕ) {a b : ℕ} (hab : a ≤ b) :
    parkList ((List.ofFn w).take a) ⊆ parkList ((List.ofFn w).take b) := by
  have hsplit := (List.take_append_drop a ((List.ofFn w).take b)).symm
  rw [List.take_take, min_eq_left hab] at hsplit
  unfold parkList
  rw [hsplit, parkListFrom_append]
  exact subset_parkListFrom _ _

lemma parkedSpot_mem_parkList {t : ℕ} (w : Fin t → ℕ) (i : Fin t) :
    parkedSpot w i ∈ parkList (List.ofFn w) := by
  have h1 : parkedSpot w i ∈ parkList ((List.ofFn w).take (i.val + 1)) := by
    rw [parkList_take_succ]
    exact Finset.mem_insert_self _ _
  have h2 : parkList ((List.ofFn w).take (i.val + 1)) ⊆ parkList ((List.ofFn w).take t) :=
    parkList_take_subset w (by omega)
  have h3 : (List.ofFn w).take t = List.ofFn w := by
    rw [List.take_of_length_le (by simp)]
  rw [← h3]
  exact h2 h1

lemma parkedSpot_injective {t : ℕ} (w : Fin t → ℕ) : Function.Injective (parkedSpot w) := by
  intro i j hij
  by_contra hne
  wlog hlt : i.val < j.val generalizing i j
  · exact this hij.symm (Ne.symm hne) (by omega)
  have hmem : parkedSpot w i ∈ parkList ((List.ofFn w).take j.val) := by
    have h1 : parkedSpot w i ∈ parkList ((List.ofFn w).take (i.val + 1)) := by
      rw [parkList_take_succ]
      exact Finset.mem_insert_self _ _
    exact parkList_take_subset w (by omega) h1
  rw [hij] at hmem
  exact parkSpot_not_mem _ _ hmem

lemma parkList_eq_image {t : ℕ} (w : Fin t → ℕ) :
    parkList (List.ofFn w) = Finset.univ.image (parkedSpot w) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    exact parkedSpot_mem_parkList w i
  · rw [Finset.card_image_of_injective _ (parkedSpot_injective w), Finset.card_univ,
      Fintype.card_fin, parkList_card, List.length_ofFn]

/-! ### Literal Parking Function and Lucky Spot Definitions -/

/-- `a : Fin n → ℕ` is a parking function of length `n` if every car parks in `{0, ..., n - 1}`. -/
def IsParkingFunction (n : ℕ) (a : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, parkedSpot a i < n

lemma isParkingFunction_iff_eq_range (n : ℕ) (a : Fin n → ℕ) :
    IsParkingFunction n a ↔ parkList (List.ofFn a) = Finset.range n := by
  constructor
  · intro h
    apply Finset.eq_of_subset_of_card_le
    · rw [parkList_eq_image]
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
      exact Finset.mem_range.mpr (h i)
    · rw [Finset.card_range, parkList_card, List.length_ofFn]
  · intro h i
    have hmem : parkedSpot a i ∈ Finset.range n := h ▸ parkedSpot_mem_parkList a i
    exact Finset.mem_range.mp hmem

/-- Spot `s` is lucky for `w` if some car prefers spot `s` and parks in spot `s`. -/
def IsLuckySpot (t : ℕ) (w : Fin t → ℕ) (s : ℕ) : Prop :=
  ∃ i : Fin t, w i = s ∧ parkedSpot w i = s

/-- Number of parking functions of length `n`. -/
noncomputable def pfCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun a : Fin n → Fin n =>
    IsParkingFunction n (fun i => (a i : ℕ)))).card

/-- `L_n(j)`: number of parking functions of length `n` where the `j`-th spot (1-indexed,
corresponding to `j - 1` in 0-indexing) is lucky. -/
noncomputable def luckySpotCount (n j : ℕ) : ℕ :=
  (Finset.univ.filter (fun a : Fin n → Fin n =>
    IsParkingFunction n (fun i => (a i : ℕ)) ∧
    IsLuckySpot n (fun i => (a i : ℕ)) (j - 1))).card

/-- `U_c(t)`: number of preference tuples `w : Fin t → Fin c` for which spot `c - 1` is lucky
(allowing overflow past `c - 1`). -/
noncomputable def unconstrainedLucky (c t : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin t → Fin c =>
    IsLuckySpot t (fun i => (w i : ℕ)) (c - 1))).card

/-- `A_j(m)`: number of `w : Fin m → Fin j` occupying all of `{0, ..., j - 1}` with spot `j - 1` lucky. -/
noncomputable def fullLucky (j m : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin m → Fin j =>
    Finset.range j ⊆ parkList (List.ofFn (fun i => (w i : ℕ))) ∧
    IsLuckySpot m (fun i => (w i : ℕ)) (j - 1))).card

/-- Generalized Pollak count: number of `v : Fin (N - s) → Fin N` whose line-parked
occupied set stays inside `{0, ..., N - 1}`. -/
noncomputable def genPollak (N s : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : Fin (N - s) → Fin N =>
    parkList (List.ofFn (fun i => (v i : ℕ))) ⊆ Finset.range N)).card

/-! ## Part 3: Circular Parking on `ZMod N`, Generalized Pollak, and Lemma 1 -/

lemma exists_circ_not_mem (N : ℕ) [NeZero N] (S : Finset (ZMod N)) (p : ZMod N)
    (hS : S.card < N) : ∃ d : ℕ, p + (d : ZMod N) ∉ S := by
  have hne : S ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, ZMod.card] at hS
    exact lt_irrefl N hS
  obtain ⟨x, hx⟩ : ∃ x : ZMod N, x ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  refine ⟨(x - p).val, ?_⟩
  rwa [ZMod.natCast_zmod_val, add_sub_cancel]

/-- Circular parking spot on `ZMod N` (returns `p` if `S` is already full). -/
noncomputable def circParkSpot (N : ℕ) [NeZero N] (S : Finset (ZMod N)) (p : ZMod N) : ZMod N :=
  if h : S.card < N then p + (Nat.find (exists_circ_not_mem N S p h) : ZMod N) else p

lemma circParkSpot_not_mem (N : ℕ) [NeZero N] (S : Finset (ZMod N)) (p : ZMod N)
    (hS : S.card < N) : circParkSpot N S p ∉ S := by
  simp only [circParkSpot, hS, ↓reduceDIte]
  exact Nat.find_spec (exists_circ_not_mem N S p hS)

lemma circParkSpot_eq_self_iff (N : ℕ) [NeZero N] (S : Finset (ZMod N)) (p : ZMod N)
    (hS : S.card < N) : circParkSpot N S p = p ↔ p ∉ S := by
  constructor
  · intro h
    rw [← h]
    exact circParkSpot_not_mem N S p hS
  · intro hp
    simp only [circParkSpot, hS, ↓reduceDIte]
    have h0 : Nat.find (exists_circ_not_mem N S p hS) = 0 := by
      rw [Nat.find_eq_zero]
      simpa using hp
    simp [h0]

lemma circParkSpot_shift (N : ℕ) [NeZero N] (S : Finset (ZMod N)) (p k : ZMod N) :
    circParkSpot N (S.image (· + k)) (p + k) = circParkSpot N S p + k := by
  have hcard : (S.image (· + k)).card = S.card :=
    Finset.card_image_of_injective S (add_left_injective k)
  unfold circParkSpot
  by_cases hS : S.card < N
  · have hS' : (S.image (· + k)).card < N := hcard.symm ▸ hS
    simp only [hS', hS, ↓reduceDIte]
    have hfind : Nat.find (exists_circ_not_mem N (S.image (· + k)) (p + k) hS') =
        Nat.find (exists_circ_not_mem N S p hS) := by
      congr 1
      ext d
      simp only [Finset.mem_image, not_exists, not_and]
      constructor
      · intro h hmem
        exact h (p + (d : ZMod N)) hmem (by ring)
      · intro h x hx hxeq
        have : x = p + (d : ZMod N) := by
          apply add_right_cancel (b := k)
          rw [hxeq]; ring
        exact h (this ▸ hx)
    rw [hfind]
    ring
  · have hS' : ¬ (S.image (· + k)).card < N := hcard.symm ▸ hS
    simp only [hS', hS, ↓reduceDIte]

noncomputable def circParkStep (N : ℕ) [NeZero N] (S : Finset (ZMod N)) (p : ZMod N) :
    Finset (ZMod N) :=
  insert (circParkSpot N S p) S

lemma circParkStep_shift (N : ℕ) [NeZero N] (S : Finset (ZMod N)) (p k : ZMod N) :
    circParkStep N (S.image (· + k)) (p + k) = (circParkStep N S p).image (· + k) := by
  simp only [circParkStep, Finset.image_insert, circParkSpot_shift]

noncomputable def circParkList (N : ℕ) [NeZero N] (l : List (ZMod N)) : Finset (ZMod N) :=
  l.foldl (circParkStep N) ∅

lemma circParkList_shift_from (N : ℕ) [NeZero N] (S : Finset (ZMod N)) (l : List (ZMod N))
    (k : ZMod N) :
    (l.map (· + k)).foldl (circParkStep N) (S.image (· + k)) =
      (l.foldl (circParkStep N) S).image (· + k) := by
  induction l generalizing S with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [circParkStep_shift, ih]

lemma circParkList_shift (N : ℕ) [NeZero N] (l : List (ZMod N)) (k : ZMod N) :
    circParkList N (l.map (· + k)) = (circParkList N l).image (· + k) := by
  simpa [circParkList] using circParkList_shift_from N ∅ l k

lemma circParkList_card_from (N : ℕ) [NeZero N] (S : Finset (ZMod N)) (l : List (ZMod N))
    (h : S.card + l.length ≤ N) :
    (l.foldl (circParkStep N) S).card = S.card + l.length := by
  induction l generalizing S with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, List.length_cons] at h ⊢
    have hlt : S.card < N := by omega
    have hstep : (circParkStep N S p).card = S.card + 1 := by
      rw [circParkStep, Finset.card_insert_of_notMem (circParkSpot_not_mem N S p hlt)]
    rw [ih (circParkStep N S p) (by omega), hstep]
    omega

lemma circParkList_card (N : ℕ) [NeZero N] (l : List (ZMod N)) (h : l.length ≤ N) :
    (circParkList N l).card = l.length := by
  simpa [circParkList] using circParkList_card_from N ∅ l (by simpa using h)


/-- Correspondence between line parking and circular parking on `ZMod M` before wrap-around. -/
lemma circParkSpot_eq_natCast_parkSpot (M : ℕ) [NeZero M] (S : Finset ℕ) (p : ℕ)
    (hS_sub : S ⊆ Finset.range M) (hS_card : S.card < M) (_hp : p < M)
    (hpark : parkSpot S p < M) :
    circParkSpot M (S.image (Nat.cast : ℕ → ZMod M)) (p : ZMod M) = (parkSpot S p : ZMod M) := by
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod M) (Finset.range M : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < M := Finset.mem_range.mp ha
    have hb' : b < M := Finset.mem_range.mp hb
    have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at this
  have hcard : (S.image (Nat.cast : ℕ → ZMod M)).card < M := by
    rw [Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hS_sub))]
    exact hS_card
  simp only [circParkSpot, hcard, ↓reduceDIte]
  set s := parkSpot S p
  have hps : p ≤ s := parkSpot_ge S p
  have hfind : Nat.find (exists_circ_not_mem M (S.image (Nat.cast : ℕ → ZMod M)) (p : ZMod M) hcard) =
      s - p := by
    apply le_antisymm
    · apply Nat.find_min'
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hxS, hxeq⟩
      have hcast : (p : ZMod M) + ((s - p : ℕ) : ZMod M) = (s : ZMod M) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hps]
      rw [hcast] at hxeq
      have hxs : x = s := hinj (hS_sub hxS) (Finset.mem_range.mpr hpark) hxeq
      rw [hxs] at hxS; exact parkSpot_not_mem S p hxS
    · by_contra hlt
      push Not at hlt
      set d := Nat.find (exists_circ_not_mem M (S.image (Nat.cast : ℕ → ZMod M)) (p : ZMod M) hcard)
      have hd_spec : (p : ZMod M) + (d : ZMod M) ∉ S.image (Nat.cast : ℕ → ZMod M) :=
        Nat.find_spec (exists_circ_not_mem M (S.image (Nat.cast : ℕ → ZMod M)) (p : ZMod M) hcard)
      have hpd_mem : p + d ∈ S := mem_of_le_lt_parkSpot S p (p + d) (by omega) (by omega)
      apply hd_spec
      refine Finset.mem_image.mpr ⟨p + d, hpd_mem, ?_⟩
      push_cast
      rfl
  rw [hfind, ← Nat.cast_add, Nat.add_sub_of_le hps]

lemma parkSpot_le_of_not_mem (S : Finset ℕ) (p m : ℕ) (hpm : p ≤ m) (hm : m ∉ S) :
    parkSpot S p ≤ m :=
  Nat.find_min' (exists_ge_not_mem S p) ⟨hpm, hm⟩

/-- Circular parked spot for car `i` under `u : Fin t → ZMod N`. -/
noncomputable def circParkedSpot (N : ℕ) [NeZero N] {t : ℕ} (u : Fin t → ZMod N) (i : Fin t) :
    ZMod N :=
  circParkSpot N (circParkList N ((List.ofFn u).take i.val)) (u i)

lemma circParkList_take_succ (N : ℕ) [NeZero N] {t : ℕ} (u : Fin t → ZMod N) (i : Fin t) :
    circParkList N ((List.ofFn u).take (i.val + 1)) =
      insert (circParkedSpot N u i) (circParkList N ((List.ofFn u).take i.val)) := by
  have htake : (List.ofFn u).take (i.val + 1) = (List.ofFn u).take i.val ++ [u i] := by
    rw [List.take_succ_eq_append_getElem (by simp)]
    simp
  rw [htake, circParkList, List.foldl_append]
  rfl

lemma circParkList_take_subset (N : ℕ) [NeZero N] {t : ℕ} (u : Fin t → ZMod N)
    {a b : ℕ} (hab : a ≤ b) :
    circParkList N ((List.ofFn u).take a) ⊆ circParkList N ((List.ofFn u).take b) := by
  have hsplit := (List.take_append_drop a ((List.ofFn u).take b)).symm
  rw [List.take_take, min_eq_left hab] at hsplit
  unfold circParkList
  rw [hsplit, List.foldl_append]
  generalize ((List.ofFn u).take b).drop a = r
  generalize List.foldl (circParkStep N) ∅ ((List.ofFn u).take a) = S
  induction r generalizing S with
  | nil => exact Finset.Subset.rfl
  | cons x r ih => exact (Finset.subset_insert _ _).trans (ih _)

lemma circParkedSpot_mem (N : ℕ) [NeZero N] {t : ℕ} (u : Fin t → ZMod N) (i : Fin t) :
    circParkedSpot N u i ∈ circParkList N (List.ofFn u) := by
  have h1 : circParkedSpot N u i ∈ circParkList N ((List.ofFn u).take (i.val + 1)) := by
    rw [circParkList_take_succ]
    exact Finset.mem_insert_self _ _
  have h2 := circParkList_take_subset N u (a := i.val + 1) (b := t) (by omega) h1
  rwa [List.take_of_length_le (by simp)] at h2

lemma circParkedSpot_injective (N : ℕ) [NeZero N] {t : ℕ} (ht : t ≤ N) (u : Fin t → ZMod N) :
    Function.Injective (circParkedSpot N u) := by
  intro i j hij
  by_contra hne
  wlog hlt : i.val < j.val generalizing i j
  · exact this hij.symm (Ne.symm hne) (by omega)
  have hmem : circParkedSpot N u i ∈ circParkList N ((List.ofFn u).take j.val) := by
    have h1 : circParkedSpot N u i ∈ circParkList N ((List.ofFn u).take (i.val + 1)) := by
      rw [circParkList_take_succ]
      exact Finset.mem_insert_self _ _
    exact circParkList_take_subset N u (by omega) h1
  rw [hij] at hmem
  have hcard : (circParkList N ((List.ofFn u).take j.val)).card < N := by
    rw [circParkList_card N _ (by simp; omega)]
    simp; omega
  exact circParkSpot_not_mem N _ _ hcard hmem

/-! ### Theorem 3A: Generalized Pollak Formula -/

/-- Exact correspondence between line parking staying in `range N` and circular parking on
`ZMod (N + 1)` leaving spot `N` empty. -/
lemma circParkList_not_mem_last_iff (N t : ℕ) (ht : t ≤ N) (u : Fin t → ZMod (N + 1)) :
    (N : ZMod (N + 1)) ∉ circParkList (N + 1) (List.ofFn u) ↔
      parkList (List.ofFn (fun i => (u i).val)) ⊆ Finset.range N := by
  have hcast_eq : ∀ k : Fin t, ((u k).val : ZMod (N + 1)) = u k := fun k => ZMod.natCast_zmod_val (u k)
  constructor
  · intro hN
    have hind : ∀ k ≤ t,
        parkList ((List.ofFn (fun i => (u i).val)).take k) ⊆ Finset.range N ∧
        circParkList (N + 1) ((List.ofFn u).take k) =
          (parkList ((List.ofFn (fun i => (u i).val)).take k)).image (Nat.cast : ℕ → ZMod (N + 1)) := by
      intro k hk
      induction k with
      | zero => simp [parkList, parkListFrom, circParkList]
      | succ k ih =>
        obtain ⟨hsub, himg⟩ := ih (by omega)
        set idx : Fin t := ⟨k, by omega⟩
        have hN_step : (N : ZMod (N + 1)) ∉ circParkList (N + 1) ((List.ofFn u).take (k + 1)) := by
          intro hm
          have h2 := circParkList_take_subset (N + 1) u (by omega : k + 1 ≤ t) hm
          rw [List.take_of_length_le (by simp)] at h2
          exact hN h2
        have hN_not_mem : N ∉ parkList ((List.ofFn (fun i => (u i).val)).take k) := by
          intro hm
          have := Finset.mem_range.mp (hsub hm)
          omega
        have hlt_M : (u idx).val < N + 1 := ZMod.val_lt (u idx)
        have hpark_le : parkSpot (parkList ((List.ofFn (fun i => (u i).val)).take k)) (u idx).val ≤ N :=
          parkSpot_le_of_not_mem _ _ N (by omega) hN_not_mem
        have hcard : (parkList ((List.ofFn (fun i => (u i).val)).take k)).card < N + 1 := by
          rw [parkList_card, List.length_take, List.length_ofFn]
          omega
        have hsubM : parkList ((List.ofFn (fun i => (u i).val)).take k) ⊆ Finset.range (N + 1) :=
          hsub.trans (Finset.range_mono (by omega))
        have hspot : circParkedSpot (N + 1) u idx =
            (parkedSpot (fun i => (u i).val) idx : ZMod (N + 1)) := by
          unfold circParkedSpot parkedSpot
          rw [himg, ← hcast_eq idx]
          exact circParkSpot_eq_natCast_parkSpot (N + 1) _ _ hsubM hcard hlt_M (by omega)
        have hne_N : parkedSpot (fun i => (u i).val) idx ≠ N := by
          intro heq
          apply hN_step
          rw [circParkList_take_succ (N + 1) u idx, hspot, heq]
          exact Finset.mem_insert_self _ _
        have hlt_N : parkedSpot (fun i => (u i).val) idx < N := by
          have hle' : parkedSpot (fun i => (u i).val) idx ≤ N := hpark_le
          omega
        refine ⟨?_, ?_⟩
        · rw [parkList_take_succ (fun i => (u i).val) idx]
          exact Finset.insert_subset (Finset.mem_range.mpr hlt_N) hsub
        · rw [circParkList_take_succ (N + 1) u idx, parkList_take_succ (fun i => (u i).val) idx,
            Finset.image_insert, himg, hspot]
    have hfin := (hind t le_rfl).1
    rwa [List.take_of_length_le (by simp)] at hfin
  · intro hsub
    have hind : ∀ k ≤ t,
        circParkList (N + 1) ((List.ofFn u).take k) =
          (parkList ((List.ofFn (fun i => (u i).val)).take k)).image (Nat.cast : ℕ → ZMod (N + 1)) := by
      intro k hk
      induction k with
      | zero => simp [parkList, parkListFrom, circParkList]
      | succ k ih =>
        have himg := ih (by omega)
        set idx : Fin t := ⟨k, by omega⟩
        have hsub_k : parkList ((List.ofFn (fun i => (u i).val)).take k) ⊆ Finset.range N :=
          (parkList_take_subset (fun i => (u i).val) (by omega : k ≤ t)).trans
            (by rwa [List.take_of_length_le (by simp)])
        have hpark_lt : parkedSpot (fun i => (u i).val) idx < N :=
          Finset.mem_range.mp (hsub (parkedSpot_mem_parkList (fun i => (u i).val) idx))
        have hcard : (parkList ((List.ofFn (fun i => (u i).val)).take k)).card < N + 1 := by
          rw [parkList_card, List.length_take, List.length_ofFn]
          omega
        have hspot : circParkedSpot (N + 1) u idx =
            (parkedSpot (fun i => (u i).val) idx : ZMod (N + 1)) := by
          unfold circParkedSpot parkedSpot
          rw [himg, ← hcast_eq idx]
          exact circParkSpot_eq_natCast_parkSpot (N + 1) _ _
            (hsub_k.trans (Finset.range_mono (by omega))) hcard (ZMod.val_lt (u idx))
            (by exact lt_trans hpark_lt (Nat.lt_succ_self N))
        rw [circParkList_take_succ (N + 1) u idx, parkList_take_succ (fun i => (u i).val) idx,
          Finset.image_insert, himg, hspot]
    have hfin := hind t le_rfl
    rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at hfin
    rw [hfin]
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
    have hxN : x < N := Finset.mem_range.mp (hsub hx)
    have hval := congrArg ZMod.val hxeq
    rw [ZMod.val_natCast_of_lt (by omega : x < N + 1),
      ZMod.val_natCast_of_lt (by omega : N < N + 1)] at hval
    omega

/-- Generalized Pollak formula: `(N + 1) * genPollak N s = (s + 1) * (N + 1)^(N - s)` for `s ≤ N`. -/
theorem genPollak_eq (N s : ℕ) (hs : s ≤ N) :
    (N + 1) * genPollak N s = (s + 1) * (N + 1) ^ (N - s) := by
  set t := N - s
  have ht : t ≤ N := by omega
  have hbij : genPollak N s =
      (Finset.univ.filter (fun u : Fin t → ZMod (N + 1) =>
        (N : ZMod (N + 1)) ∉ circParkList (N + 1) (List.ofFn u))).card := by
    unfold genPollak
    refine Finset.card_bij
      (fun (v : Fin t → Fin N) _ (i : Fin t) => ((v i : ℕ) : ZMod (N + 1))) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [circParkList_not_mem_last_iff N t ht]
      have hval : (fun i : Fin t => (((v i : ℕ) : ZMod (N + 1)).val)) = (fun i => (v i : ℕ)) := by
        ext i
        exact ZMod.val_natCast_of_lt (by omega)
      rw [hval]
      exact hv.2
    · intro v₁ _ v₂ _ h
      ext i
      have hi := congrFun h i
      have hval := congrArg ZMod.val hi
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      exact hval
    · intro u hu
      rw [Finset.mem_filter] at hu
      have hsub := (circParkList_not_mem_last_iff N t ht u).mp hu.2
      have hlt : ∀ i : Fin t, (u i).val < N := by
        intro i
        have hge : (u i).val ≤ parkedSpot (fun k => (u k).val) i := parkSpot_ge _ _
        have hlt' : parkedSpot (fun k => (u k).val) i < N :=
          Finset.mem_range.mp (hsub (parkedSpot_mem_parkList _ i))
        omega
      refine ⟨fun i => ⟨(u i).val, hlt i⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hsub⟩
      · ext i
        exact ZMod.natCast_zmod_val (u i)
  rw [hbij]
  have hshift : ∀ k : ZMod (N + 1),
      (Finset.univ.filter (fun u : Fin t → ZMod (N + 1) =>
        (N : ZMod (N + 1)) ∉ circParkList (N + 1) (List.ofFn u))).card =
      (Finset.univ.filter (fun u : Fin t → ZMod (N + 1) =>
        k ∉ circParkList (N + 1) (List.ofFn u))).card := by
    intro k
    refine Finset.card_bij (fun u _ i => u i + (k - (N : ZMod (N + 1)))) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmap : List.ofFn (fun i => u i + (k - (N : ZMod (N + 1)))) =
          (List.ofFn u).map (· + (k - (N : ZMod (N + 1)))) := by
        rw [List.map_ofFn]
        rfl
      rw [hmap, circParkList_shift]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
      have hxN : x = (N : ZMod (N + 1)) := by linear_combination hxeq
      exact hu.2 (hxN ▸ hx)
    · intro u₁ _ u₂ _ h
      ext i
      exact add_right_cancel (congrFun h i)
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine ⟨fun i => u i - (k - (N : ZMod (N + 1))), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hmap : List.ofFn (fun i => u i - (k - (N : ZMod (N + 1)))) =
            (List.ofFn u).map (· + ((N : ZMod (N + 1)) - k)) := by
          rw [List.map_ofFn]
          congr 1; ext i; dsimp only [Function.comp_apply]; ring
        rw [hmap, circParkList_shift]
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
        have hxk : x = k := by linear_combination hxeq
        exact hu.2 (hxk ▸ hx)
      · ext i; ring
  have hsum :
      (N + 1) * (Finset.univ.filter (fun u : Fin t → ZMod (N + 1) =>
        (N : ZMod (N + 1)) ∉ circParkList (N + 1) (List.ofFn u))).card =
      ∑ k : ZMod (N + 1), (Finset.univ.filter (fun u : Fin t → ZMod (N + 1) =>
        k ∉ circParkList (N + 1) (List.ofFn u))).card := by
    rw [Finset.sum_congr rfl (fun k _ => (hshift k).symm), Finset.sum_const, Finset.card_univ,
      ZMod.card, smul_eq_mul]
  rw [hsum]
  have hswap :
      ∑ k : ZMod (N + 1), (Finset.univ.filter (fun u : Fin t → ZMod (N + 1) =>
        k ∉ circParkList (N + 1) (List.ofFn u))).card =
      ∑ u : Fin t → ZMod (N + 1), (Finset.univ.filter (fun k : ZMod (N + 1) =>
        k ∉ circParkList (N + 1) (List.ofFn u))).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hcard_u : ∀ u : Fin t → ZMod (N + 1),
      (Finset.univ.filter (fun k : ZMod (N + 1) =>
        k ∉ circParkList (N + 1) (List.ofFn u))).card = s + 1 := by
    intro u
    have hcomp : Finset.univ.filter (fun k : ZMod (N + 1) =>
        k ∉ circParkList (N + 1) (List.ofFn u)) =
        Finset.univ \ circParkList (N + 1) (List.ofFn u) := by
      ext k; simp
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
      circParkList_card (N + 1) _ (by simp; omega), List.length_ofFn]
    omega
  rw [Finset.sum_congr rfl (fun u _ => hcard_u u), Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Classical Pollak theorem: `(n + 1) * pfCount n = (n + 1)^n`. -/
theorem pfCount_eq (n : ℕ) : (n + 1) * pfCount n = (n + 1) ^ n := by
  have h : pfCount n = genPollak n 0 := by
    unfold pfCount genPollak
    simp only [Nat.sub_zero]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isParkingFunction_iff_eq_range]
    constructor
    · intro heq; exact heq.subset
    · intro hsub
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, parkList_card, List.length_ofFn])
  rw [h]
  simpa using genPollak_eq n 0 (Nat.zero_le n)

/-! ### Theorem 3B (Lemma 1): Unconstrained Lucky Count `2 * c * U_c(t) = (c + 1) * c^t` -/

/-- For `t ≥ c ≥ 1` and `w : Fin t → Fin c`, spot `c - 1` is already occupied after the first `c` cars. -/
lemma last_spot_mem_take_c {c t : ℕ} (hc : 1 ≤ c) (hct : c ≤ t) (w : Fin t → Fin c) :
    c - 1 ∈ parkList ((List.ofFn (fun i => (w i : ℕ))).take c) := by
  by_contra hnot
  set w' : Fin c → ℕ := fun i => (w (Fin.castLE hct i) : ℕ)
  have htake : (List.ofFn (fun i => (w i : ℕ))).take c = List.ofFn w' := by
    apply List.ext_getElem
    · simp [hct]
    · intro i h1 h2
      simp [w']
  rw [htake] at hnot
  have hsub : parkList (List.ofFn w') ⊆ Finset.range (c - 1) := by
    rw [parkList_eq_image]
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    have hnot_i : c - 1 ∉ parkList ((List.ofFn w').take i.val) := by
      intro hm
      have h2 := parkList_take_subset w' (by omega : i.val ≤ c) hm
      rw [List.take_of_length_le (by simp)] at h2
      exact hnot h2
    have hle : parkedSpot w' i ≤ c - 1 :=
      parkSpot_le_of_not_mem _ _ (c - 1) (by dsimp only [w']; have := (w (Fin.castLE hct i)).isLt; omega) hnot_i
    have hne : parkedSpot w' i ≠ c - 1 := by
      intro heq
      exact hnot (heq ▸ parkedSpot_mem_parkList w' i)
    exact Finset.mem_range.mpr (by omega)
  have hcard := Finset.card_le_card hsub
  rw [parkList_card, List.length_ofFn, Finset.card_range] at hcard
  omega

/-- Reduction `U_c(t) = U_c(c) * c^(t - c)` for `t ≥ c ≥ 1`. -/
lemma unconstrainedLucky_eq_mul_pow (c t : ℕ) (hc : 1 ≤ c) (hct : c ≤ t) :
    unconstrainedLucky c t = unconstrainedLucky c c * c ^ (t - c) := by
  have hiff : ∀ w : Fin t → Fin c,
      IsLuckySpot t (fun i => (w i : ℕ)) (c - 1) ↔
      IsLuckySpot c (fun i => (w (Fin.castLE hct i) : ℕ)) (c - 1) := by
    intro w
    set w' : Fin c → ℕ := fun i => (w (Fin.castLE hct i) : ℕ)
    have htake_eq : ∀ i : Fin c,
        (List.ofFn (fun k => (w k : ℕ))).take i.val = (List.ofFn w').take i.val := by
      intro i
      apply List.ext_getElem
      · simp; omega
      · intro k h1 h2; simp [w']
    have hpark_eq : ∀ i : Fin c,
        parkedSpot (fun k => (w k : ℕ)) (Fin.castLE hct i) = parkedSpot w' i := by
      intro i
      unfold parkedSpot
      simp only [Fin.val_castLE]
      rw [htake_eq i]
    constructor
    · rintro ⟨i, hwi, hpi⟩
      by_cases hi : i.val < c
      · refine ⟨⟨i.val, hi⟩, hwi, ?_⟩
        rw [← hpark_eq ⟨i.val, hi⟩]
        exact hpi
      · exfalso
        have hmem : c - 1 ∈ parkList ((List.ofFn (fun k => (w k : ℕ))).take i.val) :=
          parkList_take_subset (fun k => (w k : ℕ)) (by omega : c ≤ i.val)
            (last_spot_mem_take_c hc hct w)
        rw [← hpi] at hmem
        exact parkSpot_not_mem _ _ hmem
    · rintro ⟨i, hwi, hpi⟩
      refine ⟨Fin.castLE hct i, hwi, ?_⟩
      rw [hpark_eq i]
      exact hpi
  unfold unconstrainedLucky
  have hprod :
      (Finset.univ.filter (fun w : Fin t → Fin c =>
        IsLuckySpot t (fun i => (w i : ℕ)) (c - 1))).card =
      ((Finset.univ.filter (fun w₁ : Fin c → Fin c =>
        IsLuckySpot c (fun i => (w₁ i : ℕ)) (c - 1))) ×ˢ
       (Finset.univ : Finset (Fin (t - c) → Fin c))).card := by
    refine Finset.card_bij
      (fun (w : Fin t → Fin c) _ =>
        (fun i : Fin c => w (Fin.castLE hct i),
         fun j : Fin (t - c) => w ⟨c + j.val, by omega⟩)) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw
      rw [Finset.mem_product, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, (hiff w).mp hw.2⟩, Finset.mem_univ _⟩
    · intro w₁ _ w₂ _ h
      have h1 : (fun i : Fin c => w₁ (Fin.castLE hct i)) = (fun i : Fin c => w₂ (Fin.castLE hct i)) :=
        congrArg Prod.fst h
      have h2 : (fun j : Fin (t - c) => w₁ ⟨c + j.val, by omega⟩) =
          (fun j : Fin (t - c) => w₂ ⟨c + j.val, by omega⟩) :=
        congrArg Prod.snd h
      funext i
      by_cases hi : i.val < c
      · exact congrFun h1 ⟨i.val, hi⟩
      · have h2i := congrFun h2 ⟨i.val - c, by omega⟩
        dsimp only at h2i
        have hidx : (⟨c + (i.val - c), by omega⟩ : Fin t) = i := Fin.ext (by dsimp only; omega)
        rwa [hidx] at h2i
    · rintro ⟨w₁, w₂⟩ hp
      rw [Finset.mem_product, Finset.mem_filter] at hp
      set w : Fin t → Fin c := fun i =>
        if h : i.val < c then w₁ ⟨i.val, h⟩ else w₂ ⟨i.val - c, by omega⟩
      have hw1 : (fun i : Fin c => w (Fin.castLE hct i)) = w₁ := by
        ext i; simp [w, i.isLt]
      have hw2 : (fun j : Fin (t - c) => w ⟨c + j.val, by omega⟩) = w₂ := by
        ext j
        have hnot : ¬ (c + j.val < c) := by omega
        simp [w, hnot]
      refine ⟨w, ?_, Prod.ext hw1 hw2⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hiff w).mpr ?_⟩
      have hw1N : (fun i : Fin c => (w (Fin.castLE hct i) : ℕ)) = (fun i : Fin c => (w₁ i : ℕ)) := by
        ext i; rw [congrFun hw1 i]
      rw [hw1N]
      exact hp.1.2
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- Circular lucky spot predicate on `ZMod c`. -/
def IsCircLucky (c : ℕ) [NeZero c] (u : Fin c → ZMod c) (x : ZMod c) : Prop :=
  ∃ i : Fin c, u i = x ∧ circParkedSpot c u i = x

/-- For `w : Fin c → Fin c`, spot `c - 1` is lucky in line parking iff `(c - 1 : ZMod c)` is lucky
in circular parking on `ZMod c`. -/
lemma isLuckySpot_iff_isCircLucky (c : ℕ) [NeZero c] (hc : 1 ≤ c) (w : Fin c → Fin c) :
    IsLuckySpot c (fun i => (w i : ℕ)) (c - 1) ↔
      IsCircLucky c (fun i => ((w i : ℕ) : ZMod c)) ((c - 1 : ℕ) : ZMod c) := by
  set u : Fin c → ZMod c := fun i => ((w i : ℕ) : ZMod c)
  set wN : Fin c → ℕ := fun i => (w i : ℕ)
  have hagree : ∀ k ≤ c,
      (c - 1 ∉ parkList ((List.ofFn wN).take k)) →
      parkList ((List.ofFn wN).take k) ⊆ Finset.range (c - 1) ∧
      circParkList c ((List.ofFn u).take k) =
        (parkList ((List.ofFn wN).take k)).image (Nat.cast : ℕ → ZMod c) := by
    intro k hk hnot
    induction k with
    | zero => simp [parkList, parkListFrom, circParkList]
    | succ k ih =>
      have hnot_k : c - 1 ∉ parkList ((List.ofFn wN).take k) :=
        fun hm => hnot (parkList_take_subset wN (by omega : k ≤ k + 1) hm)
      obtain ⟨hsub_k, himg_k⟩ := ih (by omega) hnot_k
      set idx : Fin c := ⟨k, by omega⟩
      have hle : parkedSpot wN idx ≤ c - 1 :=
        parkSpot_le_of_not_mem _ _ (c - 1) (by dsimp only [wN]; have := (w idx).isLt; omega) hnot_k
      have hne : parkedSpot wN idx ≠ c - 1 := by
        intro heq
        apply hnot
        rw [parkList_take_succ wN idx, heq]
        exact Finset.mem_insert_self _ _
      have hlt : parkedSpot wN idx < c - 1 := by omega
      have hcard : (parkList ((List.ofFn wN).take k)).card < c := by
        rw [parkList_card, List.length_take, List.length_ofFn]; omega
      have hspot : circParkedSpot c u idx = (parkedSpot wN idx : ZMod c) := by
        unfold circParkedSpot parkedSpot
        rw [himg_k]
        exact circParkSpot_eq_natCast_parkSpot c _ _
          (hsub_k.trans (Finset.range_mono (by omega))) hcard (w idx).isLt
          (by change parkedSpot wN idx < c; omega)
      refine ⟨?_, ?_⟩
      · rw [parkList_take_succ wN idx]
        exact Finset.insert_subset (Finset.mem_range.mpr hlt) hsub_k
      · rw [circParkList_take_succ c u idx, parkList_take_succ wN idx, Finset.image_insert,
          himg_k, hspot]
  have hmem_last : c - 1 ∈ parkList (List.ofFn wN) := by
    have := last_spot_mem_take_c hc le_rfl w
    rwa [List.take_of_length_le (by simp)] at this
  rw [parkList_eq_image] at hmem_last
  rcases Finset.mem_image.mp hmem_last with ⟨i₀, _, hi₀⟩
  have hnot_before : c - 1 ∉ parkList ((List.ofFn wN).take i₀.val) := by
    rw [← hi₀]
    exact parkSpot_not_mem _ _
  obtain ⟨hsub_i₀, himg_i₀⟩ := hagree i₀.val (by omega) hnot_before
  have hcard_i₀ : (parkList ((List.ofFn wN).take i₀.val)).card < c := by
    rw [parkList_card, List.length_take, List.length_ofFn]; omega
  have hcirc_i₀ : circParkedSpot c u i₀ = ((c - 1 : ℕ) : ZMod c) := by
    rw [← hi₀]
    unfold circParkedSpot parkedSpot
    rw [himg_i₀]
    exact circParkSpot_eq_natCast_parkSpot c _ _
      (hsub_i₀.trans (Finset.range_mono (by omega))) hcard_i₀ (w i₀).isLt
      (by change parkedSpot wN i₀ < c; rw [hi₀]; omega)
  constructor
  · rintro ⟨i, hwi, hpi⟩
    have hieq : i = i₀ := parkedSpot_injective wN (hpi.trans hi₀.symm)
    subst hieq
    refine ⟨i, ?_, hcirc_i₀⟩
    simp [u, wN] at hwi ⊢
    rw [hwi]
  · rintro ⟨i, hui, hci⟩
    have hieq : i = i₀ := circParkedSpot_injective c le_rfl u (hci.trans hcirc_i₀.symm)
    subst hieq
    refine ⟨i, ?_, hi₀⟩
    have hval := congrArg ZMod.val hui
    simp only [u] at hval
    rw [ZMod.val_natCast_of_lt (w i).isLt, ZMod.val_natCast_of_lt (by omega : c - 1 < c)] at hval
    exact hval

lemma two_mul_sum_sub (c : ℕ) :
    2 * ∑ i : Fin c, (c - i.val) = c * (c + 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [mul_add, ih]
    ring

/-- Base case of Lemma 1: `2 * c * U_c(c) = (c + 1) * c^c` for `c ≥ 1`. -/
lemma unconstrainedLucky_diag (c : ℕ) (hc : 1 ≤ c) :
    2 * c * unconstrainedLucky c c = (c + 1) * c ^ c := by
  have : NeZero c := ⟨by omega⟩
  have hbij : unconstrainedLucky c c =
      (Finset.univ.filter (fun u : Fin c → ZMod c =>
        IsCircLucky c u ((c - 1 : ℕ) : ZMod c))).card := by
    unfold unconstrainedLucky
    refine Finset.card_bij (fun (w : Fin c → Fin c) _ i => ((w i : ℕ) : ZMod c)) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ _, (isLuckySpot_iff_isCircLucky c hc w).mp hw.2⟩
    · intro w₁ _ w₂ _ h
      ext i
      have hval := congrArg ZMod.val (congrFun h i)
      rwa [ZMod.val_natCast_of_lt (w₁ i).isLt, ZMod.val_natCast_of_lt (w₂ i).isLt] at hval
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine ⟨fun i => ⟨(u i).val, ZMod.val_lt (u i)⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (isLuckySpot_iff_isCircLucky c hc _).mpr ?_⟩
        simpa [ZMod.natCast_zmod_val] using hu.2
      · ext i; exact ZMod.natCast_zmod_val (u i)
  have hshift : ∀ x : ZMod c,
      (Finset.univ.filter (fun u : Fin c → ZMod c =>
        IsCircLucky c u ((c - 1 : ℕ) : ZMod c))).card =
      (Finset.univ.filter (fun u : Fin c → ZMod c =>
        IsCircLucky c u x)).card := by
    intro x
    set d : ZMod c := x - ((c - 1 : ℕ) : ZMod c)
    have hcirc_shift : ∀ (u : Fin c → ZMod c) (i : Fin c),
        circParkedSpot c (fun k => u k + d) i = circParkedSpot c u i + d := by
      intro u i
      unfold circParkedSpot
      have htake : (List.ofFn (fun k => u k + d)).take i.val =
          ((List.ofFn u).take i.val).map (· + d) := by
        apply List.ext_getElem
        · simp
        · intro k h1 h2; simp
      rw [htake, circParkList_shift, circParkSpot_shift]
    refine Finset.card_bij (fun u _ k => u k + d) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hu.2 with ⟨i, hui, hci⟩
      refine ⟨i, by dsimp only; rw [hui]; ring, ?_⟩
      rw [hcirc_shift, hci]; ring
    · intro u₁ _ u₂ _ h
      ext i; exact add_right_cancel (congrFun h i)
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine ⟨fun k => u k - d, ?_, by ext k; ring⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hu.2 with ⟨i, hui, hci⟩
      refine ⟨i, by dsimp only; rw [hui]; ring, ?_⟩
      have h1 := hcirc_shift (fun k => u k - d) i
      have heq : (fun k => u k - d + d) = u := by ext k; ring
      rw [heq] at h1
      linear_combination hci - h1
  have hmul_c : c * unconstrainedLucky c c =
      ∑ i : Fin c, (Finset.univ.filter (fun u : Fin c → ZMod c =>
        circParkedSpot c u i = u i)).card := by
    rw [hbij]
    have hsum_x :
        c * (Finset.univ.filter (fun u : Fin c → ZMod c =>
          IsCircLucky c u ((c - 1 : ℕ) : ZMod c))).card =
        ∑ x : ZMod c, (Finset.univ.filter (fun u : Fin c → ZMod c =>
          IsCircLucky c u x)).card := by
      rw [Finset.sum_congr rfl (fun x _ => (hshift x).symm), Finset.sum_const, Finset.card_univ,
        ZMod.card, smul_eq_mul]
    rw [hsum_x]
    have hswap1 :
        ∑ x : ZMod c, (Finset.univ.filter (fun u : Fin c → ZMod c => IsCircLucky c u x)).card =
        ∑ u : Fin c → ZMod c, (Finset.univ.filter (fun x : ZMod c => IsCircLucky c u x)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap1]
    have hper_u : ∀ u : Fin c → ZMod c,
        (Finset.univ.filter (fun x : ZMod c => IsCircLucky c u x)).card =
        (Finset.univ.filter (fun i : Fin c => circParkedSpot c u i = u i)).card := by
      intro u
      symm
      refine Finset.card_bij (fun (i : Fin c) _ => u i) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, ⟨i, rfl, hi.2⟩⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_filter] at hi₁ hi₂
        exact circParkedSpot_injective c le_rfl u (hi₁.2.trans (heq.trans hi₂.2.symm))
      · intro x hx
        rw [Finset.mem_filter] at hx
        rcases hx.2 with ⟨i, hui, hci⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci.trans hui.symm⟩, hui⟩
    rw [Finset.sum_congr rfl (fun u _ => hper_u u)]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  -- Step 4: For each i : Fin c, #{u | circParkedSpot c u i = u i} = (c - i.val) * c^(c - 1)
  have hcount_i : ∀ i : Fin c,
      (Finset.univ.filter (fun u : Fin c → ZMod c =>
        circParkedSpot c u i = u i)).card = (c - i.val) * c ^ (c - 1) := by
    intro i
    have hiff : ∀ u : Fin c → ZMod c,
        circParkedSpot c u i = u i ↔ u i ∉ circParkList c ((List.ofFn u).take i.val) := by
      intro u
      unfold circParkedSpot
      have hcard : (circParkList c ((List.ofFn u).take i.val)).card < c := by
        rw [circParkList_card c _ (by simp)]
        simp
      exact circParkSpot_eq_self_iff c _ _ hcard
    -- Fiber over (u_pre : Fin i.val → ZMod c, u_post : Fin (c - 1 - i.val) → ZMod c)
    set T := (Fin i.val → ZMod c) × (Fin (c - 1 - i.val) → ZMod c)
    have hfiber :
        (Finset.univ.filter (fun u : Fin c → ZMod c =>
          circParkedSpot c u i = u i)).card =
        ((Finset.univ : Finset T).sigma (fun p =>
          Finset.univ.filter (fun x : ZMod c =>
            x ∉ circParkList c (List.ofFn p.1)))).card := by
      refine Finset.card_bij
        (fun (u : Fin c → ZMod c) _ =>
          ⟨(fun k : Fin i.val => u ⟨k.val, by omega⟩,
            fun k : Fin (c - 1 - i.val) => u ⟨i.val + 1 + k.val, by omega⟩),
           u i⟩) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_sigma, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
        have htake : (List.ofFn u).take i.val =
            List.ofFn (fun k : Fin i.val => u ⟨k.val, by omega⟩) := by
          apply List.ext_getElem
          · simp
          · intro k h1 h2; simp
        rw [← htake]
        exact (hiff u).mp hu.2
      · intro u₁ _ u₂ _ h
        have hp := congrArg Sigma.fst h
        have hx := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        have hpre : (fun k : Fin i.val => u₁ ⟨k.val, by omega⟩) =
            (fun k : Fin i.val => u₂ ⟨k.val, by omega⟩) := congrArg Prod.fst hp
        have hpost : (fun k : Fin (c - 1 - i.val) => u₁ ⟨i.val + 1 + k.val, by omega⟩) =
            (fun k : Fin (c - 1 - i.val) => u₂ ⟨i.val + 1 + k.val, by omega⟩) :=
          congrArg Prod.snd hp
        funext k
        by_cases hk1 : k.val < i.val
        · exact congrFun hpre ⟨k.val, hk1⟩
        · by_cases hk2 : k.val = i.val
          · have : k = i := Fin.ext hk2
            rw [this]; exact hx
          · have h2k := congrFun hpost ⟨k.val - (i.val + 1), by omega⟩
            dsimp only at h2k
            have hidx : (⟨i.val + 1 + (k.val - (i.val + 1)), by omega⟩ : Fin c) = k :=
              Fin.ext (by dsimp only; omega)
            rwa [hidx] at h2k
      · rintro ⟨⟨u_pre, u_post⟩, x⟩ hmem
        rw [Finset.mem_sigma, Finset.mem_filter] at hmem
        set u : Fin c → ZMod c := fun k =>
          if h1 : k.val < i.val then u_pre ⟨k.val, h1⟩
          else if h2 : k.val = i.val then x
          else u_post ⟨k.val - (i.val + 1), by omega⟩
        have hupre : (fun k : Fin i.val => u ⟨k.val, by omega⟩) = u_pre := by
          funext k
          dsimp only [u]
          simp only [k.isLt, ↓reduceDIte]
        have hupost : (fun k : Fin (c - 1 - i.val) => u ⟨i.val + 1 + k.val, by omega⟩) = u_post := by
          funext k
          dsimp only [u]
          have h1 : ¬ (i.val + 1 + k.val < i.val) := by omega
          have h2 : ¬ (i.val + 1 + k.val = i.val) := by omega
          simp only [h1, h2, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
        have hui : u i = x := by
          dsimp only [u]
          simp only [lt_irrefl, ↓reduceDIte]
        have htake : (List.ofFn u).take i.val = List.ofFn u_pre := by
          apply List.ext_getElem
          · simp
          · intro k h1 h2
            simp only [List.getElem_take, List.getElem_ofFn]
            have hki : k < i.val := by simp at h2; exact h2
            dsimp only [u]
            simp only [hki, ↓reduceDIte]
        refine ⟨u, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (hiff u).mpr ?_⟩
          rw [hui, htake]
          exact hmem.2.2
        · exact Sigma.ext (Prod.ext hupre hupost) (heq_of_eq hui)
    rw [hfiber, Finset.card_sigma]
    have hinner : ∀ p : T,
        (Finset.univ.filter (fun x : ZMod c => x ∉ circParkList c (List.ofFn p.1))).card =
        c - i.val := by
      intro p
      have hcomp : Finset.univ.filter (fun x : ZMod c => x ∉ circParkList c (List.ofFn p.1)) =
          Finset.univ \ circParkList c (List.ofFn p.1) := by ext x; simp
      rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
        circParkList_card c _ (by simp), List.length_ofFn]
    rw [Finset.sum_congr rfl (fun p _ => hinner p), Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_fin, smul_eq_mul, ← pow_add, show i.val + (c - 1 - i.val) = c - 1 by omega,
      mul_comm]
  have hfinal : 2 * (c * unconstrainedLucky c c) = (c + 1) * c ^ c := by
    rw [hmul_c, Finset.sum_congr rfl (fun i _ => hcount_i i), ← Finset.sum_mul, ← mul_assoc,
      two_mul_sum_sub c]
    have hpow : c * c ^ (c - 1) = c ^ c := by
      rw [mul_comm, ← pow_succ]
      congr 1; omega
    calc
      c * (c + 1) * c ^ (c - 1) = (c + 1) * (c * c ^ (c - 1)) := by ring
      _ = (c + 1) * c ^ c := by rw [hpow]
  linarith

/-- **Lemma 1**: For all `t ≥ c ≥ 1`, `2 * c * U_c(t) = (c + 1) * c^t`. -/
theorem unconstrainedLucky_eq (c t : ℕ) (hc : 1 ≤ c) (hct : c ≤ t) :
    2 * c * unconstrainedLucky c t = (c + 1) * c ^ t := by
  rw [unconstrainedLucky_eq_mul_pow c t hc hct, ← mul_assoc, unconstrainedLucky_diag c hc,
    mul_assoc, ← pow_add, Nat.add_sub_of_le hct]


/-! ## Part 4: Barrier Separation, Leftmost-Empty-Spot, Abel 1, and Spot-`j` Decomposition -/

lemma parkSpot_shift (S : Finset ℕ) (p d : ℕ) :
    parkSpot (S.image (· + d)) (p + d) = parkSpot S p + d := by
  rw [parkSpot_eq_iff]
  refine ⟨Nat.add_le_add_right (parkSpot_ge S p) d, ?_, ?_⟩
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hxS, hxeq⟩
    have : x = parkSpot S p := by omega
    exact parkSpot_not_mem S p (this ▸ hxS)
  · intro x h1 h2
    refine Finset.mem_image.mpr ⟨x - d, ?_, by omega⟩
    exact mem_of_le_lt_parkSpot S p (x - d) (by omega) (by omega)

lemma parkStep_shift (S : Finset ℕ) (p d : ℕ) :
    parkStep (S.image (· + d)) (p + d) = (parkStep S p).image (· + d) := by
  simp only [parkStep, Finset.image_insert, parkSpot_shift]

lemma parkListFrom_shift (S : Finset ℕ) (l : List ℕ) (d : ℕ) :
    parkListFrom (S.image (· + d)) (l.map (· + d)) = (parkListFrom S l).image (· + d) := by
  induction l generalizing S with
  | nil => simp [parkListFrom]
  | cons p l ih =>
    simp only [List.map_cons, parkListFrom_cons]
    rw [parkStep_shift, ih]

lemma parkList_shift (l : List ℕ) (d : ℕ) :
    parkList (l.map (· + d)) = (parkList l).image (· + d) := by
  simpa [parkList] using parkListFrom_shift ∅ l d

/-- If `S₁` and `S₂` agree below `j` and `p < j`, then `parkSpot` agrees below `j`. -/
lemma parkSpot_eq_of_inter_range {S₁ S₂ : Finset ℕ} {j p : ℕ}
    (h : S₁ ∩ Finset.range j = S₂ ∩ Finset.range j) (hp : p < j) :
    (parkSpot S₁ p < j ↔ parkSpot S₂ p < j) ∧
    (parkSpot S₁ p < j → parkSpot S₁ p = parkSpot S₂ p) := by
  have hmem : ∀ x < j, x ∈ S₁ ↔ x ∈ S₂ := by
    intro x hx
    have h1 := Finset.ext_iff.mp h x
    simpa [Finset.mem_inter, Finset.mem_range, hx] using h1
  have hdir : ∀ (A B : Finset ℕ), (∀ x < j, x ∈ A ↔ x ∈ B) →
      parkSpot A p < j → parkSpot B p = parkSpot A p := by
    intro A B hab hlt
    rw [parkSpot_eq_iff]
    refine ⟨parkSpot_ge A p, ?_, ?_⟩
    · rw [← hab _ hlt]; exact parkSpot_not_mem A p
    · intro x hpx hx
      rw [← hab _ (lt_trans hx hlt)]
      exact mem_of_le_lt_parkSpot A p x hpx hx
  constructor
  · constructor
    · intro h1; rw [hdir S₁ S₂ hmem h1]; exact h1
    · intro h2; rw [hdir S₂ S₁ (fun x hx => (hmem x hx).symm) h2]; exact h2
  · intro h1; exact (hdir S₁ S₂ hmem h1).symm

lemma parkStep_inter_range_eq {S₁ S₂ : Finset ℕ} {j : ℕ}
    (h : S₁ ∩ Finset.range j = S₂ ∩ Finset.range j) (p : ℕ) :
    parkStep S₁ p ∩ Finset.range j = parkStep S₂ p ∩ Finset.range j := by
  by_cases hp : p < j
  · obtain ⟨hiff, heq⟩ := parkSpot_eq_of_inter_range h hp
    ext x
    simp only [parkStep, Finset.mem_inter, Finset.mem_insert, Finset.mem_range]
    by_cases hx : x < j
    · have hmem : x ∈ S₁ ↔ x ∈ S₂ := by
        have h1 := Finset.ext_iff.mp h x
        simpa [Finset.mem_inter, Finset.mem_range, hx] using h1
      simp only [hx, and_true, hmem]
      by_cases hlt : parkSpot S₁ p < j
      · rw [heq hlt]
      · have hlt2 : ¬ parkSpot S₂ p < j := by rwa [← hiff]
        have h1 : x ≠ parkSpot S₁ p := by omega
        have h2 : x ≠ parkSpot S₂ p := by omega
        simp [h1, h2]
    · simp [hx]
  · ext x
    simp only [parkStep, Finset.mem_inter, Finset.mem_insert, Finset.mem_range]
    by_cases hx : x < j
    · have hmem : x ∈ S₁ ↔ x ∈ S₂ := by
        have h1 := Finset.ext_iff.mp h x
        simpa [Finset.mem_inter, Finset.mem_range, hx] using h1
      have h1 : x ≠ parkSpot S₁ p := by have := parkSpot_ge S₁ p; omega
      have h2 : x ≠ parkSpot S₂ p := by have := parkSpot_ge S₂ p; omega
      simp [hx, h1, h2, hmem]
    · simp [hx]

lemma parkListFrom_inter_range_eq {S₁ S₂ : Finset ℕ} {j : ℕ}
    (h : S₁ ∩ Finset.range j = S₂ ∩ Finset.range j) (l : List ℕ) :
    parkListFrom S₁ l ∩ Finset.range j = parkListFrom S₂ l ∩ Finset.range j := by
  induction l generalizing S₁ S₂ with
  | nil => exact h
  | cons p l ih => exact ih (parkStep_inter_range_eq h p)

/-- Cars with preference `≥ j` never affect `parkList ∩ Finset.range j`. -/
lemma parkListFrom_inter_range_filter (S : Finset ℕ) (l : List ℕ) (j : ℕ) :
    parkListFrom S l ∩ Finset.range j =
      parkListFrom (S ∩ Finset.range j) (l.filter (fun p => decide (p < j))) ∩ Finset.range j := by
  induction l generalizing S with
  | nil => simp [parkListFrom]
  | cons p l ih =>
    simp only [parkListFrom_cons, List.filter_cons]
    by_cases hp : p < j
    · simp only [decide_eq_true hp, parkListFrom_cons]
      rw [ih (parkStep S p)]
      apply parkListFrom_inter_range_eq
      rw [Finset.inter_assoc, Finset.inter_self]
      exact parkStep_inter_range_eq (by ext x; simp) p
    · simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih (parkStep S p)]
      apply parkListFrom_inter_range_eq
      ext x
      simp only [parkStep, Finset.mem_inter, Finset.mem_insert, Finset.mem_range]
      have hge : j ≤ parkSpot S p := le_trans (by omega) (parkSpot_ge S p)
      by_cases hx : x < j
      · have hne : x ≠ parkSpot S p := by omega
        simp [hx, hne]
      · simp [hx]

/-- Filtering `List.ofFn w` by a predicate equals `List.ofFn` on the order-embedded filtered Finset. -/
lemma list_filter_ofFn_eq {t : ℕ} (w : Fin t → ℕ) (P : ℕ → Bool) :
    (List.ofFn w).filter P =
      List.ofFn (fun r : Fin (Finset.univ.filter (fun i : Fin t => P (w i) = true)).card =>
        w ((Finset.univ.filter (fun i : Fin t => P (w i) = true)).orderEmbOfFin rfl r)) := by
  set I := Finset.univ.filter (fun i : Fin t => P (w i) = true)
  have h1 : (List.ofFn w).filter P = ((List.finRange t).filter (fun i => P (w i))).map w := by
    rw [List.ofFn_eq_map, List.filter_map]
    rfl
  rw [h1]
  have hsorted : (List.finRange t).filter (fun i => P (w i)) =
      List.ofFn (fun r : Fin I.card => I.orderEmbOfFin rfl r) := by
    have hnd1 : ((List.finRange t).filter (fun i => P (w i))).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange t).filter _
    have hnd2 : (List.ofFn (fun r : Fin I.card => I.orderEmbOfFin rfl r)).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.getElem_ofFn]
      exact (I.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hab)
    have hmem : ∀ i : Fin t,
        i ∈ (List.finRange t).filter (fun i => P (w i)) ↔
        i ∈ List.ofFn (fun r : Fin I.card => I.orderEmbOfFin rfl r) := by
      intro i
      rw [List.mem_filter, List.mem_ofFn]
      constructor
      · intro ⟨_, hP⟩
        have hi : i ∈ (I : Set (Fin t)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩
        have hrange := Finset.range_orderEmbOfFin I rfl
        rw [← hrange] at hi
        rcases Set.mem_range.mp hi with ⟨r, hr⟩
        exact ⟨r, hr⟩
      · rintro ⟨r, rfl⟩
        have hr : I.orderEmbOfFin rfl r ∈ I := Finset.orderEmbOfFin_mem I rfl r
        exact ⟨List.mem_finRange _, (Finset.mem_filter.mp hr).2⟩
    exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
      (hnd1.imp le_of_lt) (hnd2.imp le_of_lt)
      ((List.perm_ext_iff_of_nodup (hnd1.imp ne_of_lt) (hnd2.imp ne_of_lt)).mpr hmem)
  rw [hsorted, List.map_ofFn]
  rfl

/-- If `S ⊆ range k` and `∀ x ∈ T, k < x` and `k < p`, then `parkSpot (S ∪ T) p = parkSpot T p`. -/
lemma parkSpot_union_right {S T : Finset ℕ} {k p : ℕ}
    (hS : S ⊆ Finset.range k) (hp : k < p) :
    parkSpot (S ∪ T) p = parkSpot T p := by
  rw [parkSpot_eq_iff]
  refine ⟨parkSpot_ge T p, ?_, ?_⟩
  · simp only [Finset.mem_union, not_or]
    refine ⟨?_, parkSpot_not_mem T p⟩
    intro hmem
    have hlt := Finset.mem_range.mp (hS hmem)
    have hge := parkSpot_ge T p
    omega
  · intro x hpx hx
    exact Finset.mem_union_right S (mem_of_le_lt_parkSpot T p x hpx hx)

/-- Barrier separation: if `k ∉ parkList (List.ofFn w)`, then no car has preference `k`,
cars with preference `< k` park `< k` independently of cars `> k`, and cars `> k` park `> k`
independently of cars `< k`. -/
lemma barrier_separation {m k : ℕ} (w : Fin m → ℕ)
    (hk : k ∉ parkList (List.ofFn w)) :
    (∀ i : Fin m, w i ≠ k) ∧
    (∀ r ≤ m,
      parkList ((List.ofFn w).take r) =
        parkList (((List.ofFn w).take r).filter (fun p => decide (p < k))) ∪
        parkList (((List.ofFn w).take r).filter (fun p => decide (k < p))) ∧
      parkList (((List.ofFn w).take r).filter (fun p => decide (p < k))) ⊆ Finset.range k) := by
  have hne_k : ∀ i : Fin m, w i ≠ k := by
    intro i heq
    have hnot_i : k ∉ parkList ((List.ofFn w).take i.val) := by
      intro hm
      have h2 := parkList_take_subset w (by omega : i.val ≤ m) hm
      rw [List.take_of_length_le (by simp)] at h2
      exact hk h2
    have hspot : parkedSpot w i = k := by
      unfold parkedSpot
      rw [heq, parkSpot_eq_iff]
      exact ⟨le_rfl, hnot_i, fun x h1 h2 => by omega⟩
    exact hk (hspot ▸ parkedSpot_mem_parkList w i)
  refine ⟨hne_k, ?_⟩
  intro r hr
  induction r with
  | zero => simp [parkList, parkListFrom]
  | succ r ih =>
    obtain ⟨hsplit, hsub_lo⟩ := ih (by omega)
    set idx : Fin m := ⟨r, by omega⟩
    have htake : (List.ofFn w).take (r + 1) = (List.ofFn w).take r ++ [w idx] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp [idx]
    have hnot_r : k ∉ parkList ((List.ofFn w).take r) := by
      intro hm
      have h2 := parkList_take_subset w (by omega : r ≤ m) hm
      rw [List.take_of_length_le (by simp)] at h2
      exact hk h2
    have hnot_r1 : k ∉ parkList ((List.ofFn w).take (r + 1)) := by
      intro hm
      have h2 := parkList_take_subset w (by omega : r + 1 ≤ m) hm
      rw [List.take_of_length_le (by simp)] at h2
      exact hk h2
    set L := parkList (((List.ofFn w).take r).filter (fun p => decide (p < k)))
    set R := parkList (((List.ofFn w).take r).filter (fun p => decide (k < p)))
    have hR_gt : ∀ x ∈ R, k < x := by
      -- Every element in parkList of a list with all prefs > k is > k
      have hgen : ∀ (l : List ℕ), (∀ p ∈ l, k < p) → ∀ x ∈ parkList l, k < x := by
        intro l hl
        have hstep : ∀ (S : Finset ℕ) (l' : List ℕ), (∀ x ∈ S, k < x) → (∀ p ∈ l', k < p) →
            ∀ x ∈ parkListFrom S l', k < x := by
          intro S l' hS hl'
          induction l' generalizing S with
          | nil => exact hS
          | cons q l' ih' =>
            apply ih'
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxS
              · exact lt_of_lt_of_le (hl' q (List.mem_cons_self ..)) (parkSpot_ge S q)
              · exact hS x hxS
            · intro q' hq'; exact hl' q' (List.mem_cons_of_mem _ hq')
        exact hstep ∅ l (by simp) hl
      exact hgen _ (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2)
    by_cases hlt : w idx < k
    · have hflt_lo : ((List.ofFn w).take (r + 1)).filter (fun p => decide (p < k)) =
          ((List.ofFn w).take r).filter (fun p => decide (p < k)) ++ [w idx] := by
        rw [htake, List.filter_append]; simp [hlt]
      have hflt_hi : ((List.ofFn w).take (r + 1)).filter (fun p => decide (k < p)) =
          ((List.ofFn w).take r).filter (fun p => decide (k < p)) := by
        rw [htake, List.filter_append]; simp [show ¬ (k < w idx) by omega]
      have hspot_le : parkSpot L (w idx) ≤ k := by
        apply parkSpot_le_of_not_mem _ _ k (by omega)
        intro hm; have := Finset.mem_range.mp (hsub_lo hm); omega
      have hagree : (L ∪ R) ∩ Finset.range k = L ∩ Finset.range k := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_range]
        constructor
        · rintro ⟨hxL | hxR, hxk⟩
          · exact ⟨hxL, hxk⟩
          · exfalso; have := hR_gt x hxR; omega
        · rintro ⟨hxL, hxk⟩; exact ⟨Or.inl hxL, hxk⟩
      have hspot_lt : parkSpot (L ∪ R) (w idx) < k := by
        have hle' : parkSpot (L ∪ R) (w idx) ≤ k :=
          parkSpot_le_of_not_mem _ _ k (by omega) (hsplit ▸ hnot_r)
        have hne' : parkSpot (L ∪ R) (w idx) ≠ k := by
          intro heq
          apply hnot_r1
          rw [parkList_take_succ w idx]
          have : parkedSpot w idx = k := by
            unfold parkedSpot; rw [hsplit]; exact heq
          rw [this]; exact Finset.mem_insert_self _ _
        omega
      have hspot_eq : parkSpot (L ∪ R) (w idx) = parkSpot L (w idx) :=
        (parkSpot_eq_of_inter_range hagree hlt).2 hspot_lt
      refine ⟨?_, ?_⟩
      · rw [parkList_take_succ w idx, hflt_lo, hflt_hi]
        unfold parkedSpot
        rw [hsplit, hspot_eq, parkList, parkListFrom_append]
        change insert (parkSpot L (w idx)) (L ∪ R) = parkStep L (w idx) ∪ R
        rw [parkStep, Finset.insert_union]
      · rw [hflt_lo, parkList, parkListFrom_append]
        change insert (parkSpot L (w idx)) L ⊆ Finset.range k
        exact Finset.insert_subset (Finset.mem_range.mpr (hspot_eq ▸ hspot_lt)) hsub_lo
    · have hgt : k < w idx := by have := hne_k idx; omega
      have hflt_lo : ((List.ofFn w).take (r + 1)).filter (fun p => decide (p < k)) =
          ((List.ofFn w).take r).filter (fun p => decide (p < k)) := by
        rw [htake, List.filter_append]; simp [hlt]
      have hflt_hi : ((List.ofFn w).take (r + 1)).filter (fun p => decide (k < p)) =
          ((List.ofFn w).take r).filter (fun p => decide (k < p)) ++ [w idx] := by
        rw [htake, List.filter_append]; simp [hgt]
      have hspot_eq : parkSpot (L ∪ R) (w idx) = parkSpot R (w idx) :=
        parkSpot_union_right hsub_lo hgt
      refine ⟨?_, ?_⟩
      · rw [parkList_take_succ w idx, hflt_lo, hflt_hi]
        unfold parkedSpot
        rw [hsplit, hspot_eq]
        change insert (parkSpot R (w idx)) (L ∪ R) =
          L ∪ parkListFrom ∅ ((((List.ofFn w).take r).filter (fun p => decide (k < p))) ++ [w idx])
        rw [parkListFrom_append]
        change insert (parkSpot R (w idx)) (L ∪ R) = L ∪ parkStep R (w idx)
        rw [parkStep, Finset.union_insert]
      · rw [hflt_lo]; exact hsub_lo

lemma list_perm_filter {α : Type*} (l : List α) (p : α → Bool) :
    l.Perm (l.filter p ++ l.filter (fun x => !p x)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons a ih).trans List.perm_middle.symm
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact List.Perm.cons a ih

/-- **Theorem 4A (Abel 1 via leftmost empty spot)**:
For all `m ≤ y`, `∑_{k=0}^m C(m, k) * pfCount k * (y - k)^(m - k) = (y + 1)^m`. -/
theorem abel1_nat (m y : ℕ) (hmy : m ≤ y) :
    ∑ k ∈ Finset.range (m + 1), m.choose k * pfCount k * (y - k) ^ (m - k) = (y + 1) ^ m := by
  -- Every w : Fin m → Fin (y + 1) has a unique leftmost empty spot k ∈ Finset.range (m + 1)
  have hex_empty : ∀ w : Fin m → Fin (y + 1),
      ∃ k ≤ m, (∀ x < k, x ∈ parkList (List.ofFn (fun i => (w i : ℕ)))) ∧
        k ∉ parkList (List.ofFn (fun i => (w i : ℕ))) := by
    intro w
    set S := parkList (List.ofFn (fun i => (w i : ℕ)))
    have hne : (Finset.range (m + 1) \ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hcard := Finset.card_le_card hempty
      rw [Finset.card_range, parkList_card, List.length_ofFn] at hcard
      omega
    set k := (Finset.range (m + 1) \ S).min' hne
    have hk_mem := Finset.min'_mem _ hne
    rw [Finset.mem_sdiff, Finset.mem_range] at hk_mem
    refine ⟨k, by omega, ?_, hk_mem.2⟩
    intro x hxk
    by_contra hnot
    have hx_mem : x ∈ Finset.range (m + 1) \ S :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
    have hle := Finset.min'_le _ x hx_mem
    omega
  -- Partition Finset.univ : Finset (Fin m → Fin (y + 1)) by leftmost empty spot k ∈ range (m + 1)
  have hpart :
      (Finset.univ : Finset (Fin m → Fin (y + 1))).card =
      ∑ k ∈ Finset.range (m + 1),
        (Finset.univ.filter (fun w : Fin m → Fin (y + 1) =>
          (∀ x < k, x ∈ parkList (List.ofFn (fun i => (w i : ℕ)))) ∧
          k ∉ parkList (List.ofFn (fun i => (w i : ℕ))))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        true_and, true_iff]
      obtain ⟨k, hkm, h1, h2⟩ := hex_empty w
      exact ⟨k, by omega, h1, h2⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hw1.2.2 (hw2.2.1 k₁ hlt)
      · exact hw2.2.2 (hw1.2.1 k₂ hgt)
  -- For each k ≤ m, count the fiber: m.choose k * pfCount k * (y - k)^(m - k)
  have hfiber : ∀ k ∈ Finset.range (m + 1),
      (Finset.univ.filter (fun w : Fin m → Fin (y + 1) =>
        (∀ x < k, x ∈ parkList (List.ofFn (fun i => (w i : ℕ)))) ∧
        k ∉ parkList (List.ofFn (fun i => (w i : ℕ))))).card =
      m.choose k * pfCount k * (y - k) ^ (m - k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    -- Biject with (I : Finset (Fin m) of card k) × (PF of size k) × (Fin (m - k) → Fin (y - k))
    set A := (Finset.univ : Finset (Fin m)).powersetCard k
    set B := Finset.univ.filter (fun a : Fin k → Fin k =>
      IsParkingFunction k (fun i => (a i : ℕ)))
    set C := (Finset.univ : Finset (Fin (m - k) → Fin (y - k)))
    have hcard_prod : (A ×ˢ (B ×ˢ C)).card = m.choose k * pfCount k * (y - k) ^ (m - k) := by
      rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      change m.choose k * (pfCount k * (y - k) ^ (m - k)) = _
      ring
    rw [← hcard_prod]
    -- Map (I, a, b) ↦ w where i ∈ I gets a(rank_I(i)) and i ∉ I gets k + 1 + b(rank_{Iᶜ}(i))
    symm
    refine Finset.card_bij
      (fun (p : Finset (Fin m) × (Fin k → Fin k) × (Fin (m - k) → Fin (y - k))) hp =>
        have hI : p.1.card = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
        have hIc : p.1ᶜ.card = m - k := by
          rw [Finset.card_compl, Fintype.card_fin, hI]
        fun i : Fin m =>
          if hi : i ∈ p.1 then
            ⟨(p.2.1 ((p.1.orderIsoOfFin hI).symm ⟨i, hi⟩) : ℕ), by
              have := (p.2.1 ((p.1.orderIsoOfFin hI).symm ⟨i, hi⟩)).isLt; omega⟩
          else
            ⟨k + 1 + (p.2.2 ((p.1ᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩) : ℕ), by
              have := (p.2.2 ((p.1ᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩)).isLt; omega⟩)
      ?_ ?_ ?_
    · rintro ⟨I, a, b⟩ hp
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter] at hp
      obtain ⟨⟨_, hI⟩, ⟨_, ha⟩, _⟩ := hp
      have hIc : Iᶜ.card = m - k := by rw [Finset.card_compl, Fintype.card_fin, hI]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      set wN : Fin m → ℕ := fun i =>
        if hi : i ∈ I then (a ((I.orderIsoOfFin hI).symm ⟨i, hi⟩) : ℕ)
        else k + 1 + (b ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩) : ℕ)
      -- Show wN has filter (< k) = List.ofFn a, and filter (≥ k) = all ≥ k + 1
      have hflt_I : Finset.univ.filter (fun i : Fin m => decide (wN i < k) = true) = I := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        dsimp only [wN]
        by_cases hi : i ∈ I
        · simp only [hi, ↓reduceDIte, iff_true]; exact (a _).isLt
        · simp only [hi, ↓reduceDIte, iff_false]; omega
      have hflt_lo : (List.ofFn wN).filter (fun p => decide (p < k)) =
          List.ofFn (fun r : Fin k => (a r : ℕ)) := by
        rw [list_filter_ofFn_eq wN (fun p => decide (p < k))]
        apply List.ext_getElem
        · simp only [List.length_ofFn, hflt_I, hI]
        · intro r hr1 hr2
          simp only [List.getElem_ofFn]
          have hrk : r < k := by simpa using hr2
          have hmem : (Finset.univ.filter (fun i : Fin m => decide (wN i < k) = true)).orderEmbOfFin rfl ⟨r, by simpa using hr1⟩ ∈ I := by
            rw [← hflt_I]; exact Finset.orderEmbOfFin_mem _ rfl _
          have heq_emb : ∀ (S T : Finset (Fin m)) (hST : S = T) (hS : S.card = k) (r : Fin k),
              (S.orderEmbOfFin rfl ⟨r.val, by rw [hS]; exact r.isLt⟩) = (T.orderIsoOfFin (hST ▸ hS) r : Fin m) := by
            intro S T hST hS r; subst hST; rfl
          have hidx := heq_emb _ I hflt_I (by rw [hflt_I, hI]) ⟨r, hrk⟩
          dsimp only [wN]
          rw [dif_pos hmem]
          congr 2
          apply (I.orderIsoOfFin hI).injective
          simp only [OrderIso.apply_symm_apply]
          exact Subtype.ext hidx
      have hperm : (List.ofFn wN).Perm
          ((List.ofFn wN).filter (fun p => decide (p < k)) ++
           (List.ofFn wN).filter (fun p => !decide (p < k))) :=
        list_perm_filter (List.ofFn wN) (fun p => decide (p < k))
      have hpark_lo : parkList ((List.ofFn wN).filter (fun p => decide (p < k))) = Finset.range k := by
        rw [hflt_lo, ← isParkingFunction_iff_eq_range]
        exact ha
      have hhi_gt : ∀ p ∈ (List.ofFn wN).filter (fun p => !decide (p < k)), k < p := by
        intro p hp
        rw [List.mem_filter, List.mem_ofFn] at hp
        rcases hp.1 with ⟨i, rfl⟩
        dsimp only [wN] at hp ⊢
        by_cases hi : i ∈ I
        · simp only [hi, ↓reduceDIte] at hp
          have hlt := (a ((I.orderIsoOfFin hI).symm ⟨i, hi⟩)).isLt
          simp [hlt] at hp
        · simp only [hi, ↓reduceDIte]; omega
      have hpark_all : parkList (List.ofFn wN) =
          Finset.range k ∪ parkList ((List.ofFn wN).filter (fun p => !decide (p < k))) := by
        rw [parkList_perm hperm, parkList, parkListFrom_append, ← parkList, hpark_lo]
        -- Parking elements > k starting from range k = range k ∪ parkList of those elements
        have hgen : ∀ (l : List ℕ), (∀ p ∈ l, k < p) →
            ∀ (T : Finset ℕ), (∀ x ∈ T, k < x) →
            parkListFrom (Finset.range k ∪ T) l = Finset.range k ∪ parkListFrom T l := by
          intro l hl T hT
          induction l generalizing T with
          | nil => rfl
          | cons q l ih =>
            simp only [parkListFrom_cons, parkStep]
            rw [parkSpot_union_right Finset.Subset.rfl (hl q (List.mem_cons_self ..)),
              ← Finset.union_insert]
            apply ih (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · exact lt_of_lt_of_le (hl q (List.mem_cons_self ..)) (parkSpot_ge T q)
            · exact hT x hxT
        simpa [parkList] using hgen _ hhi_gt ∅ (by simp)
      have hhi_park_gt : ∀ x ∈ parkList ((List.ofFn wN).filter (fun p => !decide (p < k))), k < x := by
        have hstep : ∀ (S : Finset ℕ) (l' : List ℕ), (∀ x ∈ S, k < x) → (∀ p ∈ l', k < p) →
            ∀ x ∈ parkListFrom S l', k < x := by
          intro S l' hS hl'
          induction l' generalizing S with
          | nil => exact hS
          | cons q l' ih' =>
            apply ih'
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxS
              · exact lt_of_lt_of_le (hl' q (List.mem_cons_self ..)) (parkSpot_ge S q)
              · exact hS x hxS
            · intro q' hq'; exact hl' q' (List.mem_cons_of_mem _ hq')
        exact hstep ∅ _ (by simp) hhi_gt
      have hcast_eq : (fun i : Fin m =>
          Fin.val (if hi : i ∈ I then
              (⟨(a ((I.orderIsoOfFin hI).symm ⟨i, hi⟩) : ℕ), by
                have := (a ((I.orderIsoOfFin hI).symm ⟨i, hi⟩)).isLt; omega⟩ : Fin (y + 1))
            else
              (⟨k + 1 + (b ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩) : ℕ), by
                have := (b ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩)).isLt; omega⟩ : Fin (y + 1)))) = wN := by
        funext i; dsimp only [wN]; by_cases hi : i ∈ I <;> simp [hi]
      dsimp only
      rw [hcast_eq, hpark_all]
      constructor
      · intro x hxk; exact Finset.mem_union_left _ (Finset.mem_range.mpr hxk)
      · intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact lt_irrefl k (Finset.mem_range.mp h1)
        · exact lt_irrefl k (hhi_park_gt k h2)
    · -- Injectivity of (I, a, b) ↦ w
      rintro ⟨I₁, a₁, b₁⟩ hp₁ ⟨I₂, a₂, b₂⟩ hp₂ h
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter] at hp₁ hp₂
      have hI₁ : I₁.card = k := hp₁.1.2
      have hI₂ : I₂.card = k := hp₂.1.2
      have hIeq : I₁ = I₂ := by
        ext i
        have hi := congrArg Fin.val (congrFun h i)
        dsimp only at hi
        by_cases h1 : i ∈ I₁ <;> by_cases h2 : i ∈ I₂
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceDIte] at hi
          have := (a₁ ((I₁.orderIsoOfFin hI₁).symm ⟨i, h1⟩)).isLt; omega
        · simp only [h1, h2, ↓reduceDIte] at hi
          have := (a₂ ((I₂.orderIsoOfFin hI₂).symm ⟨i, h2⟩)).isLt; omega
        · simp [h1, h2]
      subst hIeq
      have hIc : I₁ᶜ.card = m - k := by rw [Finset.card_compl, Fintype.card_fin, hI₁]
      have haeq : a₁ = a₂ := by
        funext r
        set i := (I₁.orderIsoOfFin hI₁ r : Fin m)
        have hi_mem : i ∈ I₁ := (I₁.orderIsoOfFin hI₁ r).2
        have hi := congrArg Fin.val (congrFun h i)
        dsimp only at hi
        simp only [hi_mem, ↓reduceDIte] at hi
        have hsymm : (I₁.orderIsoOfFin hI₁).symm ⟨i, hi_mem⟩ = r :=
          (I₁.orderIsoOfFin hI₁).symm_apply_apply r
        rw [hsymm] at hi
        exact Fin.ext hi
      have hbeq : b₁ = b₂ := by
        funext r
        set i := (I₁ᶜ.orderIsoOfFin hIc r : Fin m)
        have hi_nmem : i ∉ I₁ := Finset.mem_compl.mp (I₁ᶜ.orderIsoOfFin hIc r).2
        have hi := congrArg Fin.val (congrFun h i)
        dsimp only at hi
        simp only [hi_nmem, ↓reduceDIte] at hi
        have hsymm : (I₁ᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi_nmem⟩ = r :=
          (I₁ᶜ.orderIsoOfFin hIc).symm_apply_apply r
        rw [hsymm] at hi
        exact Fin.ext (by omega)
      exact Prod.ext rfl (Prod.ext haeq hbeq)
    · -- Surjectivity: given w with leftmost empty spot k, extract (I, a, b)
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hbelow, hk_not⟩ := hw.2
      set wN : Fin m → ℕ := fun i => (w i : ℕ)
      obtain ⟨hne_k, hsep⟩ := barrier_separation wN hk_not
      obtain ⟨hsplit, hsub_lo⟩ := hsep m le_rfl
      rw [List.take_of_length_le (by simp)] at hsplit hsub_lo
      have hR_gt : ∀ x ∈ parkList ((List.ofFn wN).filter (fun p => decide (k < p))), k < x := by
        have hstep : ∀ (S : Finset ℕ) (l' : List ℕ), (∀ x ∈ S, k < x) → (∀ p ∈ l', k < p) →
            ∀ x ∈ parkListFrom S l', k < x := by
          intro S l' hS hl'
          induction l' generalizing S with
          | nil => exact hS
          | cons q l' ih' =>
            apply ih'
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxS
              · exact lt_of_lt_of_le (hl' q (List.mem_cons_self ..)) (parkSpot_ge S q)
              · exact hS x hxS
            · intro q' hq'; exact hl' q' (List.mem_cons_of_mem _ hq')
        exact hstep ∅ _ (by simp) (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2)
      have hlo_eq : parkList ((List.ofFn wN).filter (fun p => decide (p < k))) = Finset.range k := by
        apply Finset.Subset.antisymm hsub_lo
        intro x hx
        have hxk := Finset.mem_range.mp hx
        have hxmem := hbelow x hxk
        rw [hsplit] at hxmem
        rcases Finset.mem_union.mp hxmem with h1 | h2
        · exact h1
        · exfalso; have := Finset.mem_range.mp hx; have := hR_gt x h2; omega
      set I := Finset.univ.filter (fun i : Fin m => decide (wN i < k) = true)
      have hI : I.card = k := by
        have hlen := congrArg Finset.card hlo_eq
        rw [parkList_card, Finset.card_range, list_filter_ofFn_eq, List.length_ofFn] at hlen
        exact hlen
      have hIc : Iᶜ.card = m - k := by rw [Finset.card_compl, Fintype.card_fin, hI]
      set a : Fin k → Fin k := fun r =>
        ⟨wN (I.orderIsoOfFin hI r : Fin m), by
          have hmem := (Finset.mem_filter.mp (I.orderIsoOfFin hI r).2).2
          exact of_decide_eq_true hmem⟩
      set b : Fin (m - k) → Fin (y - k) := fun r =>
        ⟨wN (Iᶜ.orderIsoOfFin hIc r : Fin m) - (k + 1), by
          have hlt := (w (Iᶜ.orderIsoOfFin hIc r : Fin m)).isLt
          have hnmem : (Iᶜ.orderIsoOfFin hIc r : Fin m) ∉ I :=
            Finset.mem_compl.mp (Iᶜ.orderIsoOfFin hIc r).2
          have hge : ¬ wN (Iᶜ.orderIsoOfFin hIc r : Fin m) < k := by
            intro hlt'; exact hnmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hlt'⟩)
          have hne := hne_k (Iᶜ.orderIsoOfFin hIc r : Fin m)
          dsimp only [wN] at hge hne ⊢
          omega⟩
      refine ⟨(I, a, b), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter]
        refine ⟨⟨Finset.subset_univ _, hI⟩, ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        rw [isParkingFunction_iff_eq_range]
        have hlist_a : List.ofFn (fun r : Fin k => (a r : ℕ)) =
            (List.ofFn wN).filter (fun p => decide (p < k)) := by
          rw [list_filter_ofFn_eq]
          apply List.ext_getElem
          · simp only [List.length_ofFn]; exact hI.symm
          · intro r hr1 hr2
            simp only [List.getElem_ofFn, a]
            rfl
        rw [hlist_a, hlo_eq]
      · funext i
        dsimp only
        by_cases hi : i ∈ I
        · simp only [hi, ↓reduceDIte]
          apply Fin.ext
          dsimp only [a, wN]
          rw [OrderIso.apply_symm_apply]
        · simp only [hi, ↓reduceDIte]
          apply Fin.ext
          dsimp only [b, wN]
          have hsymm : ((Iᶜ.orderIsoOfFin hIc) ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩) : Fin m) = i :=
            congrArg Subtype.val ((Iᶜ.orderIsoOfFin hIc).apply_symm_apply ⟨i, Finset.mem_compl.mpr hi⟩)
          rw [hsymm]
          have hge : ¬ wN i < k := by
            intro hlt'; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hlt'⟩)
          have hne := hne_k i
          dsimp only [wN] at hge hne
          omega
  rw [← Finset.sum_congr rfl hfiber, ← hpart, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]


/-- Under a barrier `k ∉ parkList w`, a spot `s > k` is lucky for `w` iff `s - (k + 1)` is lucky
for the shifted subsequence of cars with preference `> k`. -/
lemma isLuckySpot_barrier_iff {m k s : ℕ} (w : Fin m → ℕ)
    (hk : k ∉ parkList (List.ofFn w)) (hks : k < s) :
    let J := Finset.univ.filter (fun i : Fin m => decide (k < w i) = true)
    let wHi : Fin J.card → ℕ := fun r => w (J.orderEmbOfFin rfl r) - (k + 1)
    IsLuckySpot m w s ↔ IsLuckySpot J.card wHi (s - (k + 1)) := by
  intro J wHi
  obtain ⟨hne_k, hsep⟩ := barrier_separation w hk
  -- Key: for any r : Fin J.card with i = J.orderEmbOfFin rfl r,
  -- ((List.ofFn w).take i.val).filter (> k) = ((List.ofFn wHi).take r.val).map (+ (k + 1))
  have htake_hi : ∀ r : Fin J.card,
      ((List.ofFn w).take (J.orderEmbOfFin rfl r).val).filter (fun p => decide (k < p)) =
      ((List.ofFn wHi).take r.val).map (· + (k + 1)) := by
    intro r
    set i := J.orderEmbOfFin rfl r
    have h1 : ((List.ofFn w).take i.val).filter (fun p => decide (k < p)) =
        (((List.finRange m).take i.val).filter (fun x => decide (k < w x))).map w := by
      rw [List.ofFn_eq_map, ← List.map_take, List.filter_map]
      rfl
    rw [h1]
    have hsorted : ((List.finRange m).take i.val).filter (fun x => decide (k < w x)) =
        List.ofFn (fun t : Fin r.val => J.orderEmbOfFin rfl ⟨t.val, by omega⟩) := by
      have hnd1 : (((List.finRange m).take i.val).filter (fun x => decide (k < w x))).Pairwise (· < ·) :=
        ((List.pairwise_lt_finRange m).sublist (List.take_sublist i.val _)).filter _
      have hnd2 : (List.ofFn (fun t : Fin r.val => J.orderEmbOfFin rfl ⟨t.val, by omega⟩)).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [List.getElem_ofFn]
        exact (J.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hab)
      have hmem : ∀ x : Fin m,
          x ∈ ((List.finRange m).take i.val).filter (fun x => decide (k < w x)) ↔
          x ∈ List.ofFn (fun t : Fin r.val => J.orderEmbOfFin rfl ⟨t.val, by omega⟩) := by
        intro x
        rw [List.mem_filter, List.mem_ofFn]
        have hmem_take : x ∈ (List.finRange m).take i.val ↔ x < i := by
          rw [List.mem_iff_getElem]
          simp only [List.length_take, List.length_finRange, List.getElem_take, List.getElem_finRange]
          constructor
          · rintro ⟨n, hn, rfl⟩
            exact Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le hn (Nat.min_le_left _ _))
          · intro hxi
            have hxi' : x.val < i.val := hxi
            refine ⟨x.val, by omega, Fin.ext rfl⟩
        rw [hmem_take]
        constructor
        · intro ⟨hxi, hkx⟩
          have hxJ : x ∈ (J : Set (Fin m)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkx⟩
          rw [← Finset.range_orderEmbOfFin J rfl] at hxJ
          rcases Set.mem_range.mp hxJ with ⟨t, rfl⟩
          have htr : t < r := (J.orderEmbOfFin rfl).lt_iff_lt.mp hxi
          exact ⟨⟨t.val, htr⟩, rfl⟩
        · rintro ⟨t, rfl⟩
          have hmemJ := Finset.orderEmbOfFin_mem J rfl ⟨t.val, by omega⟩
          exact ⟨(J.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr t.isLt),
            (Finset.mem_filter.mp hmemJ).2⟩
      exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
        (hnd1.imp le_of_lt) (hnd2.imp le_of_lt)
        ((List.perm_ext_iff_of_nodup (hnd1.imp ne_of_lt) (hnd2.imp ne_of_lt)).mpr hmem)
    rw [hsorted, List.map_ofFn]
    apply List.ext_getElem
    · simp
    · intro n hn1 hn2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_take, Function.comp_apply, wHi]
      have hmemJ := Finset.orderEmbOfFin_mem J rfl ⟨n, by simp at hn1; omega⟩
      have hgt : k < w (J.orderEmbOfFin rfl ⟨n, by simp at hn1; omega⟩) :=
        of_decide_eq_true (Finset.mem_filter.mp hmemJ).2
      omega
  have hpark_hi : ∀ r : Fin J.card,
      parkedSpot w (J.orderEmbOfFin rfl r) = parkedSpot wHi r + (k + 1) := by
    intro r
    set i := J.orderEmbOfFin rfl r
    have hgt : k < w i := of_decide_eq_true (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem J rfl r)).2
    obtain ⟨hsplit, hsub_lo⟩ := hsep i.val (le_of_lt i.isLt)
    unfold parkedSpot
    rw [hsplit, parkSpot_union_right hsub_lo hgt, htake_hi r, parkList_shift]
    have hshift : w i = wHi r + (k + 1) := by dsimp only [wHi, i] at hgt ⊢; omega
    rw [hshift, parkSpot_shift]
  constructor
  · rintro ⟨i, hwi, hpi⟩
    have hiJ : i ∈ (J : Set (Fin m)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (by rw [hwi]; exact hks)⟩
    rw [← Finset.range_orderEmbOfFin J rfl] at hiJ
    rcases Set.mem_range.mp hiJ with ⟨r, rfl⟩
    refine ⟨r, ?_, ?_⟩
    · dsimp only [wHi]; rw [hwi]
    · have hp := hpark_hi r; omega
  · rintro ⟨r, hwr, hpr⟩
    set i := J.orderEmbOfFin rfl r
    have hgt : k < w i := of_decide_eq_true (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem J rfl r)).2
    refine ⟨i, ?_, ?_⟩
    · dsimp only [wHi, i] at hgt hwr ⊢; omega
    · have hp := hpark_hi r; dsimp only [i] at hp ⊢; omega

/-- **Lemma 2 (Leftmost-empty-spot decomposition of `U_j(m)`)**:
For `2 ≤ j` and `j ≤ m`:
`U_j(m) = A_j(m) + ∑_{k=0}^{j-2} C(m, k) * pfCount k * U_{j - 1 - k}(m - k)`. -/
theorem unconstrainedLucky_decomp (j m : ℕ) (hj : 2 ≤ j) (hjm : j ≤ m) :
    unconstrainedLucky j m =
      fullLucky j m +
        ∑ k ∈ Finset.range (j - 1),
          m.choose k * pfCount k * unconstrainedLucky (j - 1 - k) (m - k) := by
  set S_all := Finset.univ.filter (fun w : Fin m → Fin j =>
    IsLuckySpot m (fun i => (w i : ℕ)) (j - 1))
  set S_full := Finset.univ.filter (fun w : Fin m → Fin j =>
    Finset.range j ⊆ parkList (List.ofFn (fun i => (w i : ℕ))) ∧
    IsLuckySpot m (fun i => (w i : ℕ)) (j - 1))
  set S_k := fun k => Finset.univ.filter (fun w : Fin m → Fin j =>
    (∀ x < k, x ∈ parkList (List.ofFn (fun i => (w i : ℕ)))) ∧
    k ∉ parkList (List.ofFn (fun i => (w i : ℕ))) ∧
    IsLuckySpot m (fun i => (w i : ℕ)) (j - 1))
  have hpart : S_all = S_full ∪ (Finset.range (j - 1)).biUnion S_k := by
    ext w
    simp only [S_all, S_full, S_k, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlucky
      by_cases hfull : Finset.range j ⊆ parkList (List.ofFn (fun i => (w i : ℕ)))
      · exact Or.inl ⟨hfull, hlucky⟩
      · right
        have hne : (Finset.range j \ parkList (List.ofFn (fun i => (w i : ℕ)))).Nonempty := by
          rw [Finset.sdiff_nonempty]; exact hfull
        set k := (Finset.range j \ parkList (List.ofFn (fun i => (w i : ℕ)))).min' hne
        have hk_mem : k ∈ Finset.range j \ parkList (List.ofFn (fun i => (w i : ℕ))) :=
          Finset.min'_mem _ hne
        rw [Finset.mem_sdiff, Finset.mem_range] at hk_mem
        have hlast_mem : j - 1 ∈ parkList (List.ofFn (fun i => (w i : ℕ))) := by
          rcases hlucky with ⟨i, _, hpi⟩
          rw [← hpi]
          exact parkedSpot_mem_parkList _ i
        have hkne : k ≠ j - 1 := by intro h; rw [h] at hk_mem; exact hk_mem.2 hlast_mem
        refine ⟨k, by have := hk_mem.1; omega, ?_, hk_mem.2, hlucky⟩
        intro x hxk
        by_contra hnot
        have hle : k ≤ x := Finset.min'_le _ x (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by have := hk_mem.1; omega), hnot⟩)
        omega
    · rintro (⟨_, hlucky⟩ | ⟨k, _, _, _, hlucky⟩) <;> exact hlucky
  have hdisj_full : Disjoint S_full ((Finset.range (j - 1)).biUnion S_k) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_filter] at hw1
    rw [Finset.mem_biUnion] at hw2
    rcases hw2 with ⟨k, hk, hwk⟩
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter] at hwk
    exact hwk.2.2.1 (hw1.2.1 (Finset.mem_range.mpr (by omega)))
  have hdisj_k : Set.PairwiseDisjoint (Finset.range (j - 1) : Set ℕ) S_k := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_filter] at hw1 hw2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hw1.2.2.1 (hw2.2.1 k₁ hlt)
    · exact hw2.2.2.1 (hw1.2.1 k₂ hgt)
  have hcard_k : ∀ k ∈ Finset.range (j - 1),
      (S_k k).card = m.choose k * pfCount k * unconstrainedLucky (j - 1 - k) (m - k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    set A := (Finset.univ : Finset (Fin m)).powersetCard k
    set B := Finset.univ.filter (fun a : Fin k → Fin k =>
      IsParkingFunction k (fun i => (a i : ℕ)))
    set C := Finset.univ.filter (fun b : Fin (m - k) → Fin (j - 1 - k) =>
      IsLuckySpot (m - k) (fun i => (b i : ℕ)) (j - 1 - k - 1))
    have hcard_prod : (A ×ˢ (B ×ˢ C)).card =
        m.choose k * pfCount k * unconstrainedLucky (j - 1 - k) (m - k) := by
      rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
      change m.choose k * (pfCount k * unconstrainedLucky (j - 1 - k) (m - k)) = _
      ring
    rw [← hcard_prod]
    symm
    refine Finset.card_bij
      (fun (p : Finset (Fin m) × (Fin k → Fin k) × (Fin (m - k) → Fin (j - 1 - k))) hp =>
        have hI : p.1.card = k := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
        have hIc : p.1ᶜ.card = m - k := by rw [Finset.card_compl, Fintype.card_fin, hI]
        fun i : Fin m =>
          if hi : i ∈ p.1 then
            ⟨(p.2.1 ((p.1.orderIsoOfFin hI).symm ⟨i, hi⟩) : ℕ), by
              have := (p.2.1 ((p.1.orderIsoOfFin hI).symm ⟨i, hi⟩)).isLt; omega⟩
          else
            ⟨k + 1 + (p.2.2 ((p.1ᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩) : ℕ), by
              have := (p.2.2 ((p.1ᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩)).isLt; omega⟩)
      ?_ ?_ ?_
    · rintro ⟨I, a, b⟩ hp
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter,
        Finset.mem_filter] at hp
      obtain ⟨⟨_, hI⟩, ⟨_, ha⟩, ⟨_, hb⟩⟩ := hp
      have hIc : Iᶜ.card = m - k := by rw [Finset.card_compl, Fintype.card_fin, hI]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      set wN : Fin m → ℕ := fun i =>
        if hi : i ∈ I then (a ((I.orderIsoOfFin hI).symm ⟨i, hi⟩) : ℕ)
        else k + 1 + (b ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩) : ℕ)
      have hflt_I : Finset.univ.filter (fun i : Fin m => decide (wN i < k) = true) = I := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        dsimp only [wN]
        by_cases hi : i ∈ I
        · simp only [hi, ↓reduceDIte, iff_true]; exact (a _).isLt
        · simp only [hi, ↓reduceDIte, iff_false]; omega
      have hflt_Ic : Finset.univ.filter (fun i : Fin m => decide (k < wN i) = true) = Iᶜ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_compl]
        dsimp only [wN]
        by_cases hi : i ∈ I
        · simp only [hi, ↓reduceDIte, not_true_eq_false, iff_false]
          have hlt := (a ((I.orderIsoOfFin hI).symm ⟨i, hi⟩)).isLt; omega
        · simp only [hi, ↓reduceDIte, not_false_eq_true, iff_true]; omega
      have hflt_lo : (List.ofFn wN).filter (fun p => decide (p < k)) =
          List.ofFn (fun r : Fin k => (a r : ℕ)) := by
        rw [list_filter_ofFn_eq wN (fun p => decide (p < k))]
        apply List.ext_getElem
        · simp only [List.length_ofFn, hflt_I, hI]
        · intro r hr1 hr2
          simp only [List.getElem_ofFn]
          have hrk : r < k := by simpa using hr2
          have hmem : (Finset.univ.filter (fun i : Fin m => decide (wN i < k) = true)).orderEmbOfFin rfl ⟨r, by simpa using hr1⟩ ∈ I := by
            rw [← hflt_I]; exact Finset.orderEmbOfFin_mem _ rfl _
          have heq_emb : ∀ (S T : Finset (Fin m)) (hST : S = T) (hS : S.card = k) (r : Fin k),
              (S.orderEmbOfFin rfl ⟨r.val, by rw [hS]; exact r.isLt⟩) = (T.orderIsoOfFin (hST ▸ hS) r : Fin m) := by
            intro S T hST hS r; subst hST; rfl
          have hidx := heq_emb _ I hflt_I (by rw [hflt_I, hI]) ⟨r, hrk⟩
          dsimp only [wN]
          rw [dif_pos hmem]
          congr 2
          apply (I.orderIsoOfFin hI).injective
          simp only [OrderIso.apply_symm_apply]
          exact Subtype.ext hidx
      have hperm := list_perm_filter (List.ofFn wN) (fun p => decide (p < k))
      have hpark_lo : parkList ((List.ofFn wN).filter (fun p => decide (p < k))) = Finset.range k := by
        rw [hflt_lo, ← isParkingFunction_iff_eq_range]; exact ha
      have hhi_gt : ∀ p ∈ (List.ofFn wN).filter (fun p => !decide (p < k)), k < p := by
        intro p hp
        rw [List.mem_filter, List.mem_ofFn] at hp
        rcases hp.1 with ⟨i, rfl⟩
        dsimp only [wN] at hp ⊢
        by_cases hi : i ∈ I
        · simp only [hi, ↓reduceDIte] at hp
          have hlt := (a ((I.orderIsoOfFin hI).symm ⟨i, hi⟩)).isLt
          simp [hlt] at hp
        · simp only [hi, ↓reduceDIte]; omega
      have hpark_all : parkList (List.ofFn wN) =
          Finset.range k ∪ parkList ((List.ofFn wN).filter (fun p => !decide (p < k))) := by
        rw [parkList_perm hperm, parkList, parkListFrom_append, ← parkList, hpark_lo]
        have hgen : ∀ (l : List ℕ), (∀ p ∈ l, k < p) →
            ∀ (T : Finset ℕ), (∀ x ∈ T, k < x) →
            parkListFrom (Finset.range k ∪ T) l = Finset.range k ∪ parkListFrom T l := by
          intro l hl T hT
          induction l generalizing T with
          | nil => rfl
          | cons q l ih =>
            simp only [parkListFrom_cons, parkStep]
            rw [parkSpot_union_right Finset.Subset.rfl (hl q (List.mem_cons_self ..)),
              ← Finset.union_insert]
            apply ih (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq'))
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · exact lt_of_lt_of_le (hl q (List.mem_cons_self ..)) (parkSpot_ge T q)
            · exact hT x hxT
        simpa [parkList] using hgen _ hhi_gt ∅ (by simp)
      have hhi_park_gt : ∀ x ∈ parkList ((List.ofFn wN).filter (fun p => !decide (p < k))), k < x := by
        have hstep : ∀ (S : Finset ℕ) (l' : List ℕ), (∀ x ∈ S, k < x) → (∀ p ∈ l', k < p) →
            ∀ x ∈ parkListFrom S l', k < x := by
          intro S l' hS hl'
          induction l' generalizing S with
          | nil => exact hS
          | cons q l' ih' =>
            apply ih'
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxS
              · exact lt_of_lt_of_le (hl' q (List.mem_cons_self ..)) (parkSpot_ge S q)
              · exact hS x hxS
            · intro q' hq'; exact hl' q' (List.mem_cons_of_mem _ hq')
        exact hstep ∅ _ (by simp) hhi_gt
      have hcast_eq : (fun i : Fin m =>
          Fin.val (if hi : i ∈ I then
              (⟨(a ((I.orderIsoOfFin hI).symm ⟨i, hi⟩) : ℕ), by
                have := (a ((I.orderIsoOfFin hI).symm ⟨i, hi⟩)).isLt; omega⟩ : Fin j)
            else
              (⟨k + 1 + (b ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩) : ℕ), by
                have := (b ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩)).isLt; omega⟩ : Fin j))) = wN := by
        funext i; dsimp only [wN]; by_cases hi : i ∈ I <;> simp [hi]
      have hk_not : k ∉ parkList (List.ofFn wN) := by
        rw [hpark_all]
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact lt_irrefl k (Finset.mem_range.mp h1)
        · exact lt_irrefl k (hhi_park_gt k h2)
      dsimp only
      rw [hcast_eq]
      refine ⟨fun x hxk => hpark_all ▸ Finset.mem_union_left _ (Finset.mem_range.mpr hxk), hk_not, ?_⟩
      -- Show IsLuckySpot m wN (j - 1) from hb using isLuckySpot_barrier_iff
      refine (isLuckySpot_barrier_iff wN hk_not (by omega : k < j - 1)).mpr ?_
      set J := Finset.univ.filter (fun i : Fin m => decide (k < wN i) = true)
      have hJ_card : J.card = m - k := by rw [hflt_Ic, hIc]
      -- Identify wHi with b via hJ_card
      have hb' : ∀ (t : ℕ) (ht : t = m - k) (f : Fin t → ℕ),
          (∀ r : Fin t, f r = (b ⟨r.val, by omega⟩ : ℕ)) →
          IsLuckySpot t f (j - 1 - (k + 1)) := by
        intro t ht f hf
        subst ht
        have hfeq : f = (fun r => (b r : ℕ)) := funext hf
        rw [hfeq, show j - 1 - (k + 1) = j - 1 - k - 1 by omega]
        exact hb
      apply hb' J.card hJ_card
      intro r
      have hmemIc : J.orderEmbOfFin rfl r ∉ I := by
        set x := J.orderEmbOfFin rfl r
        have hx : x ∈ J := Finset.orderEmbOfFin_mem J rfl r
        rw [hflt_Ic, Finset.mem_compl] at hx
        exact hx
      have heq_emb : ∀ (S T : Finset (Fin m)) (hST : S = T) (hS : S.card = m - k) (r : Fin S.card),
          S.orderEmbOfFin rfl r = (T.orderIsoOfFin (hST ▸ hS) ⟨r.val, by omega⟩ : Fin m) := by
        intro S T hST hS r; subst hST; rfl
      have hidx := heq_emb J Iᶜ hflt_Ic hJ_card r
      dsimp only [wN]
      simp only [hmemIc, ↓reduceDIte]
      have hsymm : (Iᶜ.orderIsoOfFin hIc).symm ⟨J.orderEmbOfFin rfl r, Finset.mem_compl.mpr hmemIc⟩ =
          ⟨r.val, by omega⟩ := by
        apply (Iᶜ.orderIsoOfFin hIc).injective
        simp only [OrderIso.apply_symm_apply]
        exact Subtype.ext hidx
      rw [hsymm]
      omega
    · -- Injectivity
      rintro ⟨I₁, a₁, b₁⟩ hp₁ ⟨I₂, a₂, b₂⟩ hp₂ h
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter,
        Finset.mem_filter] at hp₁ hp₂
      have hI₁ : I₁.card = k := hp₁.1.2
      have hI₂ : I₂.card = k := hp₂.1.2
      have hIeq : I₁ = I₂ := by
        ext i
        have hi := congrArg Fin.val (congrFun h i)
        dsimp only at hi
        by_cases h1 : i ∈ I₁ <;> by_cases h2 : i ∈ I₂
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceDIte] at hi
          have := (a₁ ((I₁.orderIsoOfFin hI₁).symm ⟨i, h1⟩)).isLt; omega
        · simp only [h1, h2, ↓reduceDIte] at hi
          have := (a₂ ((I₂.orderIsoOfFin hI₂).symm ⟨i, h2⟩)).isLt; omega
        · simp [h1, h2]
      subst hIeq
      have hIc : I₁ᶜ.card = m - k := by rw [Finset.card_compl, Fintype.card_fin, hI₁]
      have haeq : a₁ = a₂ := by
        funext r
        set i := (I₁.orderIsoOfFin hI₁ r : Fin m)
        have hi_mem : i ∈ I₁ := (I₁.orderIsoOfFin hI₁ r).2
        have hi := congrArg Fin.val (congrFun h i)
        dsimp only at hi
        simp only [hi_mem, ↓reduceDIte] at hi
        rw [(I₁.orderIsoOfFin hI₁).symm_apply_apply r] at hi
        exact Fin.ext hi
      have hbeq : b₁ = b₂ := by
        funext r
        set i := (I₁ᶜ.orderIsoOfFin hIc r : Fin m)
        have hi_nmem : i ∉ I₁ := Finset.mem_compl.mp (I₁ᶜ.orderIsoOfFin hIc r).2
        have hi := congrArg Fin.val (congrFun h i)
        dsimp only at hi
        simp only [hi_nmem, ↓reduceDIte] at hi
        rw [(I₁ᶜ.orderIsoOfFin hIc).symm_apply_apply r] at hi
        exact Fin.ext (by omega)
      exact Prod.ext rfl (Prod.ext haeq hbeq)
    · -- Surjectivity
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨hbelow, hk_not, hlucky⟩ := hw.2
      set wN : Fin m → ℕ := fun i => (w i : ℕ)
      obtain ⟨hne_k, hsep⟩ := barrier_separation wN hk_not
      obtain ⟨hsplit, hsub_lo⟩ := hsep m le_rfl
      rw [List.take_of_length_le (by simp)] at hsplit hsub_lo
      have hR_gt : ∀ x ∈ parkList ((List.ofFn wN).filter (fun p => decide (k < p))), k < x := by
        have hstep : ∀ (S : Finset ℕ) (l' : List ℕ), (∀ x ∈ S, k < x) → (∀ p ∈ l', k < p) →
            ∀ x ∈ parkListFrom S l', k < x := by
          intro S l' hS hl'
          induction l' generalizing S with
          | nil => exact hS
          | cons q l' ih' =>
            apply ih'
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxS
              · exact lt_of_lt_of_le (hl' q (List.mem_cons_self ..)) (parkSpot_ge S q)
              · exact hS x hxS
            · intro q' hq'; exact hl' q' (List.mem_cons_of_mem _ hq')
        exact hstep ∅ _ (by simp) (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2)
      have hlo_eq : parkList ((List.ofFn wN).filter (fun p => decide (p < k))) = Finset.range k := by
        apply Finset.Subset.antisymm hsub_lo
        intro x hx
        have hxmem := hbelow x (Finset.mem_range.mp hx)
        rw [hsplit] at hxmem
        rcases Finset.mem_union.mp hxmem with h1 | h2
        · exact h1
        · exfalso; have := Finset.mem_range.mp hx; have := hR_gt x h2; omega
      set I := Finset.univ.filter (fun i : Fin m => decide (wN i < k) = true)
      have hI : I.card = k := by
        have hlen := congrArg Finset.card hlo_eq
        rw [parkList_card, Finset.card_range, list_filter_ofFn_eq, List.length_ofFn] at hlen
        exact hlen
      have hIc : Iᶜ.card = m - k := by rw [Finset.card_compl, Fintype.card_fin, hI]
      have hJ_eq : Finset.univ.filter (fun i : Fin m => decide (k < wN i) = true) = Iᶜ := by
        ext i; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
          decide_eq_true_eq]
        have := hne_k i; constructor <;> intro h <;> omega
      set a : Fin k → Fin k := fun r =>
        ⟨wN (I.orderIsoOfFin hI r : Fin m),
          of_decide_eq_true (Finset.mem_filter.mp (I.orderIsoOfFin hI r).2).2⟩
      set b : Fin (m - k) → Fin (j - 1 - k) := fun r =>
        ⟨wN (Iᶜ.orderIsoOfFin hIc r : Fin m) - (k + 1), by
          have hlt := (w (Iᶜ.orderIsoOfFin hIc r : Fin m)).isLt
          have hnmem : (Iᶜ.orderIsoOfFin hIc r : Fin m) ∉ I :=
            Finset.mem_compl.mp (Iᶜ.orderIsoOfFin hIc r).2
          have hge : ¬ wN (Iᶜ.orderIsoOfFin hIc r : Fin m) < k := by
            intro hlt'; exact hnmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hlt'⟩)
          have hne := hne_k (Iᶜ.orderIsoOfFin hIc r : Fin m)
          dsimp only [wN] at hge hne ⊢
          omega⟩
      refine ⟨(I, a, b), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter,
          Finset.mem_filter]
        refine ⟨⟨Finset.subset_univ _, hI⟩, ⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩
        · rw [isParkingFunction_iff_eq_range]
          have hlist_a : List.ofFn (fun r : Fin k => (a r : ℕ)) =
              (List.ofFn wN).filter (fun p => decide (p < k)) := by
            rw [list_filter_ofFn_eq]
            apply List.ext_getElem
            · simp only [List.length_ofFn]; exact hI.symm
            · intro r hr1 hr2
              simp only [List.getElem_ofFn, a]; rfl
          rw [hlist_a, hlo_eq]
        · have hlucky' := (isLuckySpot_barrier_iff wN hk_not (by omega : k < j - 1)).mp hlucky
          set J := Finset.univ.filter (fun i : Fin m => decide (k < wN i) = true)
          have hJ_card : J.card = m - k := by rw [hJ_eq, hIc]
          have htrans : ∀ (t : ℕ) (ht : t = m - k) (f : Fin t → ℕ),
              IsLuckySpot t f (j - 1 - (k + 1)) →
              (∀ r : Fin t, f r = (b ⟨r.val, by omega⟩ : ℕ)) →
              IsLuckySpot (m - k) (fun r => (b r : ℕ)) (j - 1 - k - 1) := by
            intro t ht f hf hfeq
            subst ht
            have hfun : f = (fun r => (b r : ℕ)) := funext hfeq
            rw [← hfun, show j - 1 - k - 1 = j - 1 - (k + 1) by omega]
            exact hf
          apply htrans J.card hJ_card _ hlucky'
          intro r
          have heq_emb : ∀ (S T : Finset (Fin m)) (hST : S = T) (hS : S.card = m - k) (r : Fin S.card),
              S.orderEmbOfFin rfl r = (T.orderIsoOfFin (hST ▸ hS) ⟨r.val, by omega⟩ : Fin m) := by
            intro S T hST hS r; subst hST; rfl
          dsimp only [b]
          rw [heq_emb J Iᶜ hJ_eq hJ_card r]
      · funext i
        dsimp only
        by_cases hi : i ∈ I
        · simp only [hi, ↓reduceDIte]
          apply Fin.ext; dsimp only [a, wN]; rw [OrderIso.apply_symm_apply]
        · simp only [hi, ↓reduceDIte]
          apply Fin.ext; dsimp only [b, wN]
          have hsymm : ((Iᶜ.orderIsoOfFin hIc) ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩) : Fin m) = i :=
            congrArg Subtype.val ((Iᶜ.orderIsoOfFin hIc).apply_symm_apply ⟨i, Finset.mem_compl.mpr hi⟩)
          rw [hsymm]
          have hge : ¬ wN i < k := by
            intro hlt'; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hlt'⟩)
          have hne := hne_k i
          dsimp only [wN] at hge hne; omega
  change S_all.card = S_full.card + _
  rw [hpart, Finset.card_union_of_disjoint hdisj_full, Finset.card_biUnion hdisj_k]
  congr 1
  exact Finset.sum_congr rfl hcard_k



/-! ### Part 4C: Lemma 3 (Spot-`j` Decomposition) and Abel 2 -/

lemma parkSpot_eq_self_iff (S : Finset ℕ) (p : ℕ) :
    parkSpot S p = p ↔ p ∉ S := by
  constructor
  · intro h
    rw [← h]
    exact parkSpot_not_mem S p
  · intro h
    exact le_antisymm (parkSpot_le_of_not_mem S p p le_rfl h) (parkSpot_ge S p)

/-- If all preferences in `l` are `< j` and `range j ⊆ parkList l`, then `parkList l = range l.length`. -/
lemma parkList_eq_range_of_lt {j : ℕ} (l : List ℕ)
    (hlt : ∀ p ∈ l, p < j) (hsub : Finset.range j ⊆ parkList l) :
    parkList l = Finset.range l.length := by
  have hgap : ∀ (S : Finset ℕ) (l' : List ℕ),
      (∀ x ∈ S, ∀ y, j ≤ y → y < x → y ∈ S) →
      (∀ p ∈ l', p < j) →
      ∀ x ∈ parkListFrom S l', ∀ y, j ≤ y → y < x → y ∈ parkListFrom S l' := by
    intro S l'
    induction l' generalizing S with
    | nil =>
      intro hS _; exact hS
    | cons p l' ih =>
      intro hS hl'
      apply ih
      · intro x hx y hjy hyx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · apply Finset.mem_insert_of_mem
          by_contra hny
          have hle := parkSpot_le_of_not_mem S p y
            (le_trans (le_of_lt (hl' p (List.mem_cons_self ..))) hjy) hny
          omega
        · exact Finset.mem_insert_of_mem (hS x hxS y hjy hyx)
      · intro q hq; exact hl' q (List.mem_cons_of_mem _ hq)
  have hdown : ∀ x ∈ parkList l, ∀ y < x, y ∈ parkList l := by
    intro x hx y hyx
    by_cases hjy : y < j
    · exact hsub (Finset.mem_range.mpr hjy)
    · exact hgap ∅ l (by simp) hlt x hx y (by omega) hyx
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_range]
    by_contra hge
    have hsub' : Finset.range (x + 1) ⊆ parkList l := by
      intro y hy
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)) with hlt' | rfl
      · exact hdown x hx y hlt'
      · exact hx
    have hle := Finset.card_le_card hsub'
    rw [Finset.card_range, parkList_card] at hle
    omega
  · rw [Finset.card_range, parkList_card]

/-- Adding `s` cars with preference `0` to an occupied set `S` of size `N - s` stays inside
`range N` iff `S ⊆ range N`. -/
lemma parkListFrom_replicate_zero_subset_iff {N s : ℕ} (S : Finset ℕ)
    (hcard : S.card + s = N) :
    parkListFrom S (List.replicate s 0) ⊆ Finset.range N ↔ S ⊆ Finset.range N := by
  have hsub_from : ∀ (T : Finset ℕ) (l : List ℕ), T ⊆ parkListFrom T l := by
    intro T l
    induction l generalizing T with
    | nil => exact Finset.Subset.rfl
    | cons p l ih =>
      exact Finset.Subset.trans (Finset.subset_insert _ T) (ih (parkStep T p))
  constructor
  · exact Finset.Subset.trans (hsub_from S _)
  · intro hsub
    induction s generalizing S with
    | zero => simpa [parkListFrom] using hsub
    | succ s ih =>
      simp only [List.replicate_succ, parkListFrom, parkStep]
      have hne : (Finset.range N \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have h1 : Finset.range N ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have h2 := Finset.card_le_card h1
        rw [Finset.card_range] at h2
        omega
      rcases hne with ⟨x, hx⟩
      rw [Finset.mem_sdiff, Finset.mem_range] at hx
      have hspot_lt : parkSpot S 0 < N :=
        lt_of_le_of_lt (parkSpot_le_of_not_mem S 0 x (Nat.zero_le x) hx.2) hx.1
      apply ih (insert (parkSpot S 0) S)
      · rw [Finset.card_insert_of_notMem (parkSpot_not_mem S 0)]; omega
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact Finset.mem_range.mpr hspot_lt
        · exact hsub hyS

/-- Parking a list shifted by `d` starting from `range d ∪ S.image (+ d)` equals
`range d ∪ (parkListFrom S l).image (+ d)`. -/
lemma parkListFrom_range_union_shift (d : ℕ) (S : Finset ℕ) (l : List ℕ) :
    parkListFrom (Finset.range d ∪ S.image (· + d)) (l.map (· + d)) =
      Finset.range d ∪ (parkListFrom S l).image (· + d) := by
  induction l generalizing S with
  | nil => simp [parkListFrom]
  | cons p l ih =>
    simp only [List.map_cons, parkListFrom, List.foldl_cons, parkStep]
    have hspot : parkSpot (Finset.range d ∪ S.image (· + d)) (p + d) = parkSpot S p + d := by
      have hsub : Finset.range d ⊆ Finset.range d := Finset.Subset.rfl
      have h1 : parkSpot (Finset.range d ∪ S.image (· + d)) (p + d) =
          parkSpot (S.image (· + d)) (p + d) := by
        apply le_antisymm
        · apply parkSpot_le_of_not_mem _ _ _ (parkSpot_ge _ _)
          intro hmem
          rcases Finset.mem_union.mp hmem with hL | hR
          · have hge := parkSpot_ge (S.image (· + d)) (p + d)
            have hlt := Finset.mem_range.mp hL
            omega
          · exact parkSpot_not_mem _ _ hR
        · apply parkSpot_le_of_not_mem _ _ _ (parkSpot_ge _ _)
          intro hmem
          exact parkSpot_not_mem (Finset.range d ∪ S.image (· + d)) (p + d)
            (Finset.mem_union_right _ hmem)
      rw [h1, parkSpot_shift]
    rw [hspot]
    have hins : insert (parkSpot S p + d) (Finset.range d ∪ S.image (· + d)) =
        Finset.range d ∪ (insert (parkSpot S p) S).image (· + d) := by
      rw [Finset.image_insert, Finset.union_insert]
    rw [hins]
    exact ih (insert (parkSpot S p) S)

/-- `range (d + s) = range d ∪ (range s).image (+ d)`. -/
lemma range_add_eq_union_image (d s : ℕ) :
    Finset.range (d + s) = Finset.range d ∪ (Finset.range s).image (· + d) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hx
    by_cases h : x < d
    · exact Or.inl h
    · exact Or.inr ⟨x - d, by omega, by omega⟩
  · rintro (h | ⟨y, hy, rfl⟩) <;> omega

/-- `parkList (List.replicate s 0) = Finset.range s`. -/
lemma parkList_replicate_zero (s : ℕ) :
    parkList (List.replicate s 0) = Finset.range s := by
  have h : ∀ k : ℕ, parkList (List.replicate k 0) = Finset.range k := by
    intro k
    induction k with
    | zero => simp [parkList, parkListFrom]
    | succ k ih =>
      rw [List.replicate_succ', parkList, parkListFrom_append, ← parkList, ih]
      simp only [parkListFrom, List.foldl_cons, List.foldl_nil, parkStep]
      have hspot : parkSpot (Finset.range k) 0 = k := by
        apply le_antisymm
        · exact parkSpot_le_of_not_mem _ 0 k (Nat.zero_le k) (by simp)
        · by_contra hlt
          exact parkSpot_not_mem (Finset.range k) 0 (Finset.mem_range.mpr (by omega))
      rw [hspot, ← Finset.range_add_one]
  exact h s

/-- **Lemma 3 (Spot-`j` decomposition)**:
For `1 ≤ j ≤ n`,
`luckySpotCount n j = ∑ m ∈ Icc j n, C(n, m) * fullLucky j m * genPollak (n - j) (m - j)`. -/
theorem luckySpotCount_eq_sum (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    luckySpotCount n j =
      ∑ m ∈ Finset.Icc j n,
        n.choose m * fullLucky j m * genPollak (n - j) (m - j) := by
  unfold luckySpotCount
  set S_all := Finset.univ.filter (fun a : Fin n → Fin n =>
    IsParkingFunction n (fun i => (a i : ℕ)) ∧
    IsLuckySpot n (fun i => (a i : ℕ)) (j - 1))
  set S_m := fun m => Finset.univ.filter (fun a : Fin n → Fin n =>
    IsParkingFunction n (fun i => (a i : ℕ)) ∧
    IsLuckySpot n (fun i => (a i : ℕ)) (j - 1) ∧
    (Finset.univ.filter (fun i : Fin n => decide ((a i : ℕ) < j) = true)).card = m)
  have hpart : S_all = (Finset.Icc j n).biUnion S_m := by
    ext a
    simp only [S_all, S_m, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hpf, hlucky⟩
      set I := Finset.univ.filter (fun i : Fin n => decide ((a i : ℕ) < j) = true)
      refine ⟨I.card, ⟨?_, ?_⟩, hpf, hlucky, rfl⟩
      · have hpf_eq : parkList (List.ofFn (fun i => (a i : ℕ))) = Finset.range n := (isParkingFunction_iff_eq_range n _).mp hpf
        have hinter := parkListFrom_inter_range_filter ∅ (List.ofFn (fun i => (a i : ℕ))) j
        simp only [Finset.empty_inter] at hinter
        change parkList (List.ofFn (fun i => (a i : ℕ))) ∩ Finset.range j =
          parkList ((List.ofFn (fun i => (a i : ℕ))).filter (fun p => decide (p < j))) ∩
            Finset.range j at hinter
        rw [hpf_eq, Finset.inter_eq_right.mpr (Finset.range_mono hjn)] at hinter
        have hsub : Finset.range j ⊆
            parkList ((List.ofFn (fun i => (a i : ℕ))).filter (fun p => decide (p < j))) := by
          rw [hinter]; exact Finset.inter_subset_left
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range, parkList_card, list_filter_ofFn_eq, List.length_ofFn] at hle
        exact hle
      · exact (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
    · rintro ⟨m, _, hpf, hlucky, _⟩
      exact ⟨hpf, hlucky⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc j n : Set ℕ) S_m := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rw [Finset.mem_filter] at ha1 ha2
    exact hne (ha1.2.2.2.symm.trans ha2.2.2.2)
  rw [hpart, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_Icc] at hm
  obtain ⟨hjm, hmn⟩ := hm
  -- Bijection between (I, w, v) and S_m m
  set A := Finset.univ.powersetCard m (α := Fin n)
  set B := Finset.univ.filter (fun w : Fin m → Fin j =>
    Finset.range j ⊆ parkList (List.ofFn (fun i => (w i : ℕ))) ∧
    IsLuckySpot m (fun i => (w i : ℕ)) (j - 1))
  set C := Finset.univ.filter (fun v : Fin (n - j - (m - j)) → Fin (n - j) =>
    parkList (List.ofFn (fun i => (v i : ℕ))) ⊆ Finset.range (n - j))
  have hA : A.card = n.choose m := by simp [A, Finset.card_powersetCard, Fintype.card_fin]
  have hB : B.card = fullLucky j m := rfl
  have hC : C.card = genPollak (n - j) (m - j) := rfl
  have hnm : n - m = n - j - (m - j) := by omega
  rw [← hA, ← hB, ← hC, ← Finset.card_product, ← Finset.card_product]
  symm
  -- Helper: IsLuckySpot n a (j - 1) ↔ IsLuckySpot m w (j - 1)
  have hlucky_iff : ∀ (a : Fin n → ℕ) (I : Finset (Fin n)) (hI : I.card = m)
      (hI_eq : Finset.univ.filter (fun i : Fin n => decide (a i < j) = true) = I),
      IsLuckySpot n a (j - 1) ↔
        IsLuckySpot m (fun r : Fin m => a (I.orderIsoOfFin hI r)) (j - 1) := by
    intro a I hI hI_eq
    set w : Fin m → ℕ := fun r => a (I.orderIsoOfFin hI r)
    have htake_lo : ∀ r : Fin m,
        ((List.ofFn a).take (I.orderIsoOfFin hI r : Fin n).val).filter (fun p => decide (p < j)) =
        (List.ofFn w).take r.val := by
      intro r
      set i := (I.orderIsoOfFin hI r : Fin n)
      have h1 : ((List.ofFn a).take i.val).filter (fun p => decide (p < j)) =
          (((List.finRange n).take i.val).filter (fun x => decide (a x < j))).map a := by
        rw [List.ofFn_eq_map, ← List.map_take, List.filter_map]
        rfl
      have h2 : (List.ofFn w).take r.val =
          ((List.finRange m).take r.val).map (fun t => a (I.orderIsoOfFin hI t)) := by
        rw [List.ofFn_eq_map, ← List.map_take]
      rw [h1, h2]
      have hlist : ((List.finRange n).take i.val).filter (fun x => decide (a x < j)) =
          ((List.finRange m).take r.val).map (fun t => (I.orderIsoOfFin hI t : Fin n)) := by
        have hnd1 : (((List.finRange n).take i.val).filter (fun x => decide (a x < j))).Pairwise (· < ·) :=
          ((List.pairwise_lt_finRange n).sublist (List.take_sublist i.val _)).filter _
        have hnd2 : (((List.finRange m).take r.val).map (fun t => (I.orderIsoOfFin hI t : Fin n))).Pairwise (· < ·) := by
          rw [List.pairwise_map]
          exact ((List.pairwise_lt_finRange m).sublist (List.take_sublist r.val _)).imp
            (fun h => (I.orderIsoOfFin hI).strictMono h)
        have hmem : ∀ x : Fin n,
            x ∈ ((List.finRange n).take i.val).filter (fun x => decide (a x < j)) ↔
            x ∈ ((List.finRange m).take r.val).map (fun t => (I.orderIsoOfFin hI t : Fin n)) := by
          intro x
          rw [List.mem_filter, List.mem_map]
          have hmem_take : ∀ {N : ℕ} (k : Fin N) (u : Fin N),
              u ∈ (List.finRange N).take k.val ↔ u < k := by
            intro N k u
            rw [List.mem_iff_getElem]
            simp only [List.length_take, List.length_finRange, List.getElem_take,
              List.getElem_finRange]
            constructor
            · rintro ⟨q, hq, rfl⟩
              exact Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le hq (Nat.min_le_left _ _))
            · intro huk
              have huk' : u.val < k.val := huk
              refine ⟨u.val, by omega, Fin.ext rfl⟩
          rw [hmem_take i x]
          constructor
          · rintro ⟨hxi, hax⟩
            have hxI : x ∈ I := by
              rw [← hI_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩
            set t := (I.orderIsoOfFin hI).symm ⟨x, hxI⟩
            refine ⟨t, ?_, ?_⟩
            · rw [hmem_take r t]
              have hlt_sub : (⟨x, hxI⟩ : I) < I.orderIsoOfFin hI r := hxi
              have := (I.orderIsoOfFin hI).symm.strictMono hlt_sub
              simpa [t] using this
            · exact congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨x, hxI⟩)
          · rintro ⟨t, htr, rfl⟩
            rw [hmem_take r t] at htr
            set y := (I.orderIsoOfFin hI t : Fin n)
            have htI : y ∈ I := (I.orderIsoOfFin hI t).2
            rw [← hI_eq, Finset.mem_filter] at htI
            exact ⟨(I.orderIsoOfFin hI).strictMono htr, htI.2⟩
        exact List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
          (hnd1.imp le_of_lt) (hnd2.imp le_of_lt)
          ((List.perm_ext_iff_of_nodup (hnd1.imp ne_of_lt) (hnd2.imp ne_of_lt)).mpr hmem)
      rw [hlist, List.map_map]
      rfl
    constructor
    · rintro ⟨i, hai, hpi⟩
      have hiI : i ∈ I := by
        rw [← hI_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (by omega)⟩
      set r := (I.orderIsoOfFin hI).symm ⟨i, hiI⟩
      have hir : (I.orderIsoOfFin hI r : Fin n) = i :=
        congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨i, hiI⟩)
      have hwr : w r = j - 1 := by change a (I.orderIsoOfFin hI r) = j - 1; rw [hir, hai]
      refine ⟨r, hwr, ?_⟩
      unfold parkedSpot at hpi ⊢
      rw [hai, parkSpot_eq_self_iff] at hpi
      rw [hwr, parkSpot_eq_self_iff]
      intro hmem
      apply hpi
      have hinter := parkListFrom_inter_range_filter ∅ ((List.ofFn a).take i.val) j
      simp only [Finset.empty_inter] at hinter
      change parkList ((List.ofFn a).take i.val) ∩ Finset.range j =
        parkList (((List.ofFn a).take i.val).filter (fun p => decide (p < j))) ∩ Finset.range j at hinter
      have hmem' : j - 1 ∈ parkList ((List.ofFn a).take i.val) ∩ Finset.range j := by
        rw [hinter, ← hir, htake_lo r]
        exact Finset.mem_inter.mpr ⟨hmem, Finset.mem_range.mpr (by omega)⟩
      exact (Finset.mem_inter.mp hmem').1
    · rintro ⟨r, hwr, hpr⟩
      set i := (I.orderIsoOfFin hI r : Fin n)
      refine ⟨i, hwr, ?_⟩
      unfold parkedSpot at hpr ⊢
      rw [hwr, parkSpot_eq_self_iff] at hpr
      rw [show a i = j - 1 from hwr, parkSpot_eq_self_iff]
      intro hmem
      apply hpr
      have hinter := parkListFrom_inter_range_filter ∅ ((List.ofFn a).take i.val) j
      simp only [Finset.empty_inter] at hinter
      change parkList ((List.ofFn a).take i.val) ∩ Finset.range j =
        parkList (((List.ofFn a).take i.val).filter (fun p => decide (p < j))) ∩ Finset.range j at hinter
      have hmem' : j - 1 ∈ parkList (((List.ofFn a).take i.val).filter (fun p => decide (p < j))) ∩
          Finset.range j := by
        rw [← hinter]
        exact Finset.mem_inter.mpr ⟨hmem, Finset.mem_range.mpr (by omega)⟩
      rw [htake_lo r] at hmem'
      exact (Finset.mem_inter.mp hmem').1
  refine Finset.card_bij (fun p _ =>
    if h : p ∈ (A ×ˢ B) ×ˢ C then
      let I := p.1.1
      let w := p.1.2
      let v := p.2
      have hI : I.card = m := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp h).1).1).2
      have hIc : Iᶜ.card = n - j - (m - j) := by rw [Finset.card_compl, Fintype.card_fin, hI]; omega
      fun i : Fin n =>
        if hi : i ∈ I then
          ⟨(w ((I.orderIsoOfFin hI).symm ⟨i, hi⟩) : ℕ), by
            have := (w ((I.orderIsoOfFin hI).symm ⟨i, hi⟩)).isLt; omega⟩
        else
          ⟨j + (v ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩) : ℕ), by
            have := (v ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩)).isLt; omega⟩
    else fun _ => ⟨0, by omega⟩) ?_ ?_ ?_
  · -- Maps into S_m m
    rintro ⟨⟨I, w⟩, v⟩ hp
    simp only [hp, ↓reduceDIte]
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_filter, Finset.mem_filter] at hp
    obtain ⟨⟨⟨_, hI⟩, ⟨_, hw_full, hw_lucky⟩⟩, ⟨_, hv⟩⟩ := hp
    have hIc : Iᶜ.card = n - j - (m - j) := by rw [Finset.card_compl, Fintype.card_fin, hI]; omega
    set aN : Fin n → ℕ := fun i =>
      if hi : i ∈ I then (w ((I.orderIsoOfFin hI).symm ⟨i, hi⟩) : ℕ)
      else j + (v ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩) : ℕ)
    have hcast_eq : (fun i : Fin n =>
        Fin.val (if hi : i ∈ I then
            (⟨(w ((I.orderIsoOfFin hI).symm ⟨i, hi⟩) : ℕ), by
              have := (w ((I.orderIsoOfFin hI).symm ⟨i, hi⟩)).isLt; omega⟩ : Fin n)
          else
            (⟨j + (v ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩) : ℕ), by
              have := (v ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩)).isLt; omega⟩ : Fin n))) = aN := by
      funext i; dsimp only [aN]; by_cases hi : i ∈ I <;> simp [hi]
    have hflt_I : Finset.univ.filter (fun i : Fin n => decide (aN i < j) = true) = I := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      dsimp only [aN]
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceDIte, iff_true]; exact (w _).isLt
      · simp only [hi, ↓reduceDIte, iff_false]; omega
    have hflt_Ic : Finset.univ.filter (fun i : Fin n => (!decide (aN i < j)) = true) = Iᶜ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
        decide_eq_false_iff_not, Finset.mem_compl]
      dsimp only [aN]
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceDIte, not_true_eq_false, iff_false, not_not]
        exact (w _).isLt
      · simp only [hi, ↓reduceDIte, not_false_eq_true, iff_true]; omega
    have hflt_lo : (List.ofFn aN).filter (fun p => decide (p < j)) =
        List.ofFn (fun r : Fin m => (w r : ℕ)) := by
      rw [list_filter_ofFn_eq aN (fun p => decide (p < j))]
      apply List.ext_getElem
      · simp only [List.length_ofFn, hflt_I, hI]
      · intro r hr1 hr2
        simp only [List.getElem_ofFn]
        have hmemI : (Finset.univ.filter (fun i : Fin n => decide (aN i < j) = true)).orderEmbOfFin rfl
            ⟨r, by simpa using hr1⟩ ∈ I := by
          rw [← hflt_I]; exact Finset.orderEmbOfFin_mem _ rfl _
        dsimp only [aN]
        rw [dif_pos hmemI]
        have heq_emb : ∀ (S T : Finset (Fin n)) (hST : S = T) (hS : S.card = m) (r : ℕ)
            (hrS : r < S.card) (hrT : r < m),
            S.orderEmbOfFin rfl ⟨r, hrS⟩ = (T.orderIsoOfFin (hST ▸ hS) ⟨r, hrT⟩ : Fin n) := by
          intro S T hST hS r hrS hrT; subst hST; rfl
        have hidx := heq_emb _ I hflt_I (by rw [hflt_I, hI]) r (by simpa using hr1) (by simpa using hr2)
        have hsymm : (I.orderIsoOfFin hI).symm ⟨(Finset.univ.filter (fun i : Fin n => decide (aN i < j) = true)).orderEmbOfFin rfl ⟨r, by simpa using hr1⟩, hmemI⟩ = ⟨r, by simpa using hr2⟩ := by
          apply (I.orderIsoOfFin hI).injective
          rw [(I.orderIsoOfFin hI).apply_symm_apply]
          exact Subtype.ext hidx
        rw [hsymm]
    have hflt_hi : (List.ofFn aN).filter (fun p => !decide (p < j)) =
        (List.ofFn (fun r : Fin (n - j - (m - j)) => (v r : ℕ))).map (· + j) := by
      rw [list_filter_ofFn_eq aN (fun p => !decide (p < j))]
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_map, hflt_Ic, hIc]
      · intro r hr1 hr2
        simp only [List.getElem_ofFn, List.getElem_map]
        have hmemIc : (Finset.univ.filter (fun i : Fin n => (!decide (aN i < j)) = true)).orderEmbOfFin rfl
            ⟨r, by simpa using hr1⟩ ∉ I := by
          set x := (Finset.univ.filter (fun i : Fin n => (!decide (aN i < j)) = true)).orderEmbOfFin rfl
            ⟨r, by simpa using hr1⟩
          have hx : x ∈ Finset.univ.filter (fun i : Fin n => (!decide (aN i < j)) = true) :=
            Finset.orderEmbOfFin_mem _ rfl _
          rw [hflt_Ic, Finset.mem_compl] at hx
          exact hx
        dsimp only [aN]
        rw [dif_neg hmemIc]
        have heq_emb : ∀ (S T : Finset (Fin n)) (hST : S = T) (hS : S.card = n - j - (m - j)) (r : ℕ)
            (hrS : r < S.card) (hrT : r < n - j - (m - j)),
            S.orderEmbOfFin rfl ⟨r, hrS⟩ = (T.orderIsoOfFin (hST ▸ hS) ⟨r, hrT⟩ : Fin n) := by
          intro S T hST hS r hrS hrT; subst hST; rfl
        have hidx := heq_emb _ Iᶜ hflt_Ic (by rw [hflt_Ic, hIc]) r (by simpa using hr1) (by simpa using hr2)
        have hsymm : (Iᶜ.orderIsoOfFin hIc).symm ⟨(Finset.univ.filter (fun i : Fin n => (!decide (aN i < j)) = true)).orderEmbOfFin rfl ⟨r, by simpa using hr1⟩, Finset.mem_compl.mpr hmemIc⟩ = ⟨r, by simpa using hr2⟩ := by
          apply (Iᶜ.orderIsoOfFin hIc).injective
          rw [(Iᶜ.orderIsoOfFin hIc).apply_symm_apply]
          exact Subtype.ext hidx
        rw [hsymm]; omega
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · -- IsParkingFunction
      dsimp only
      rw [hcast_eq, isParkingFunction_iff_eq_range]
      have hperm := list_perm_filter (List.ofFn aN) (fun p => decide (p < j))
      rw [parkList_perm hperm, parkList, parkListFrom_append, ← parkList, hflt_lo, hflt_hi]
      have hlo_range : parkList (List.ofFn (fun r : Fin m => (w r : ℕ))) = Finset.range m := by
        have h := parkList_eq_range_of_lt (List.ofFn (fun r : Fin m => (w r : ℕ)))
          (fun p hp => by rcases List.mem_ofFn.mp hp with ⟨r, rfl⟩; exact (w r).isLt) hw_full
        simpa [List.length_ofFn] using h
      have hm_eq : Finset.range m = Finset.range (j + (m - j)) := by congr 1; omega
      rw [hlo_range, hm_eq, range_add_eq_union_image, parkListFrom_range_union_shift]
      have hrep : parkListFrom (Finset.range (m - j))
          (List.ofFn (fun r : Fin (n - j - (m - j)) => (v r : ℕ))) ⊆ Finset.range (n - j) := by
        rw [← parkList_replicate_zero (m - j), parkList, ← parkListFrom_append, ← parkList,
          parkList_perm (List.perm_append_comm), parkList, parkListFrom_append, ← parkList]
        rw [parkListFrom_replicate_zero_subset_iff]
        · exact hv
        · rw [parkList_card, List.length_ofFn]; omega
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_union.mp hx with hL | hR
        · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hL) hjn)
        · rcases Finset.mem_image.mp hR with ⟨y, hy, rfl⟩
          have hy' := Finset.mem_range.mp (hrep hy)
          exact Finset.mem_range.mpr (by omega)
      · rw [Finset.card_range]
        have hcard_eq : (Finset.range j ∪ (parkListFrom (Finset.range (m - j))
            (List.ofFn (fun r : Fin (n - j - (m - j)) => (v r : ℕ)))).image (· + j)).card = n := by
          rw [Finset.card_union_of_disjoint, Finset.card_range,
            Finset.card_image_of_injective _ (fun x y h => by omega),
            parkListFrom_card, Finset.card_range, List.length_ofFn]
          · omega
          · rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
            have := Finset.mem_range.mp hx1; omega
        omega
    · -- IsLuckySpot
      dsimp only
      rw [hcast_eq, hlucky_iff aN I hI hflt_I]
      have heq : (fun r : Fin m => aN (I.orderIsoOfFin hI r)) = fun r => (w r : ℕ) := by
        funext r
        dsimp only [aN]
        have hrI : (I.orderIsoOfFin hI r : Fin n) ∈ I := (I.orderIsoOfFin hI r).2
        simp only [hrI, ↓reduceDIte]
        rw [(I.orderIsoOfFin hI).symm_apply_apply r]
      rw [heq]; exact hw_lucky
    · -- Card = m
      dsimp only
      have hcast_eq' : ∀ i : Fin n,
          Fin.val (if hi : i ∈ I then
              (⟨(w ((I.orderIsoOfFin hI).symm ⟨i, hi⟩) : ℕ), by
                have := (w ((I.orderIsoOfFin hI).symm ⟨i, hi⟩)).isLt; omega⟩ : Fin n)
            else
              (⟨j + (v ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩) : ℕ), by
                have := (v ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩)).isLt; omega⟩ : Fin n)) = aN i :=
        fun i => congrFun hcast_eq i
      simp_rw [hcast_eq']
      rw [hflt_I, hI]
  · -- Injectivity
    rintro ⟨⟨I₁, w₁⟩, v₁⟩ hp₁ ⟨⟨I₂, w₂⟩, v₂⟩ hp₂ h
    simp only [hp₁, hp₂, ↓reduceDIte] at h
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_powersetCard] at hp₁ hp₂
    have hI₁ : I₁.card = m := hp₁.1.1.2
    have hI₂ : I₂.card = m := hp₂.1.1.2
    have hIeq : I₁ = I₂ := by
      ext i
      have hi := congrArg Fin.val (congrFun h i)
      by_cases h1 : i ∈ I₁ <;> by_cases h2 : i ∈ I₂
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceDIte] at hi
        have := (w₁ ((I₁.orderIsoOfFin hI₁).symm ⟨i, h1⟩)).isLt; omega
      · simp only [h1, h2, ↓reduceDIte] at hi
        have := (w₂ ((I₂.orderIsoOfFin hI₂).symm ⟨i, h2⟩)).isLt; omega
      · simp [h1, h2]
    subst hIeq
    have hIc : I₁ᶜ.card = n - j - (m - j) := by rw [Finset.card_compl, Fintype.card_fin, hI₁]; omega
    have hweq : w₁ = w₂ := by
      funext r
      set i := (I₁.orderIsoOfFin hI₁ r : Fin n)
      have hi_mem : i ∈ I₁ := (I₁.orderIsoOfFin hI₁ r).2
      have hi := congrArg Fin.val (congrFun h i)
      simp only [hi_mem, ↓reduceDIte] at hi
      rw [(I₁.orderIsoOfFin hI₁).symm_apply_apply r] at hi
      exact Fin.ext hi
    have hveq : v₁ = v₂ := by
      funext r
      set i := (I₁ᶜ.orderIsoOfFin hIc r : Fin n)
      have hi_nmem : i ∉ I₁ := Finset.mem_compl.mp (I₁ᶜ.orderIsoOfFin hIc r).2
      have hi := congrArg Fin.val (congrFun h i)
      simp only [hi_nmem, ↓reduceDIte] at hi
      rw [(I₁ᶜ.orderIsoOfFin hIc).symm_apply_apply r] at hi
      exact Fin.ext (by omega)
    exact Prod.ext (Prod.ext rfl hweq) hveq
  · -- Surjectivity
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨hpf, hlucky, hI⟩ := ha.2
    set aN : Fin n → ℕ := fun i => (a i : ℕ)
    set I := Finset.univ.filter (fun i : Fin n => decide (aN i < j) = true)
    have hIc : Iᶜ.card = n - j - (m - j) := by rw [Finset.card_compl, Fintype.card_fin, hI]; omega
    set w : Fin m → Fin j := fun r =>
      ⟨aN (I.orderIsoOfFin hI r), by
        have hrI := (I.orderIsoOfFin hI r).2
        exact of_decide_eq_true (Finset.mem_filter.mp hrI).2⟩
    set v : Fin (n - j - (m - j)) → Fin (n - j) := fun r =>
      ⟨aN (Iᶜ.orderIsoOfFin hIc r) - j, by
        have hlt := (a (Iᶜ.orderIsoOfFin hIc r)).isLt
        have hr := r.isLt
        dsimp only [aN]; omega⟩
    have hflt_lo : (List.ofFn aN).filter (fun p => decide (p < j)) =
        List.ofFn (fun r : Fin m => (w r : ℕ)) := by
      rw [list_filter_ofFn_eq aN (fun p => decide (p < j))]
      apply List.ext_getElem
      · simp only [List.length_ofFn]; exact hI
      · intro r hr1 hr2
        simp only [List.getElem_ofFn, w]
        rfl
    have hflt_Ic : Finset.univ.filter (fun i : Fin n => (!decide (aN i < j)) = true) = Iᶜ := by
      ext i; simp [I]
    have hflt_hi : (List.ofFn aN).filter (fun p => !decide (p < j)) =
        (List.ofFn (fun r : Fin (n - j - (m - j)) => (v r : ℕ))).map (· + j) := by
      rw [list_filter_ofFn_eq aN (fun p => !decide (p < j))]
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_map, hflt_Ic, hIc]
      · intro r hr1 hr2
        simp only [List.getElem_ofFn, List.getElem_map, v]
        have heq_emb : ∀ (S T : Finset (Fin n)) (hST : S = T) (hS : S.card = n - j - (m - j)) (r : ℕ)
            (hrS : r < S.card) (hrT : r < n - j - (m - j)),
            S.orderEmbOfFin rfl ⟨r, hrS⟩ = (T.orderIsoOfFin (hST ▸ hS) ⟨r, hrT⟩ : Fin n) := by
          intro S T hST hS r hrS hrT; subst hST; rfl
        have hidx := heq_emb _ Iᶜ hflt_Ic (by rw [hflt_Ic, hIc]) r (by simpa using hr1) (by simpa using hr2)
        rw [hidx]
        have hge : ¬ aN (Iᶜ.orderIsoOfFin hIc ⟨r, by simpa using hr2⟩) < j := by
          have := Finset.mem_compl.mp (Iᶜ.orderIsoOfFin hIc ⟨r, by simpa using hr2⟩).2
          intro hlt; exact this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hlt⟩)
        omega
    have hw_full : Finset.range j ⊆ parkList (List.ofFn (fun r : Fin m => (w r : ℕ))) := by
      have hpf_eq : parkList (List.ofFn aN) = Finset.range n := (isParkingFunction_iff_eq_range n aN).mp hpf
      have hinter := parkListFrom_inter_range_filter ∅ (List.ofFn aN) j
      simp only [Finset.empty_inter] at hinter
      change parkList (List.ofFn aN) ∩ Finset.range j =
        parkList ((List.ofFn aN).filter (fun p => decide (p < j))) ∩ Finset.range j at hinter
      rw [hpf_eq, Finset.inter_eq_right.mpr (Finset.range_mono hjn), hflt_lo] at hinter
      rw [hinter]; exact Finset.inter_subset_left
    have hw_lucky : IsLuckySpot m (fun r : Fin m => (w r : ℕ)) (j - 1) :=
      (hlucky_iff aN I hI rfl).mp hlucky
    have hv_mem : parkList (List.ofFn (fun r : Fin (n - j - (m - j)) => (v r : ℕ))) ⊆
        Finset.range (n - j) := by
      have hpf_eq : parkList (List.ofFn aN) = Finset.range n := (isParkingFunction_iff_eq_range n aN).mp hpf
      have hperm := list_perm_filter (List.ofFn aN) (fun p => decide (p < j))
      rw [parkList_perm hperm, parkList, parkListFrom_append, ← parkList, hflt_lo, hflt_hi] at hpf_eq
      have hlo_range : parkList (List.ofFn (fun r : Fin m => (w r : ℕ))) = Finset.range m := by
        have h := parkList_eq_range_of_lt (List.ofFn (fun r : Fin m => (w r : ℕ)))
          (fun p hp => by rcases List.mem_ofFn.mp hp with ⟨r, rfl⟩; exact (w r).isLt) hw_full
        simpa [List.length_ofFn] using h
      have hm_eq : Finset.range m = Finset.range (j + (m - j)) := by congr 1; omega
      rw [hlo_range, hm_eq, range_add_eq_union_image, parkListFrom_range_union_shift] at hpf_eq
      have hrep_sub : parkListFrom (Finset.range (m - j))
          (List.ofFn (fun r : Fin (n - j - (m - j)) => (v r : ℕ))) ⊆ Finset.range (n - j) := by
        intro y hy
        have hmem : y + j ∈ Finset.range n := by
          rw [← hpf_eq]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hmem; omega)
      rw [← parkList_replicate_zero (m - j), parkList, ← parkListFrom_append, ← parkList,
        parkList_perm (List.perm_append_comm), parkList, parkListFrom_append, ← parkList] at hrep_sub
      exact (parkListFrom_replicate_zero_subset_iff _ (by rw [parkList_card, List.length_ofFn]; omega)).mp hrep_sub
    have hmem : ((I, w), v) ∈ (A ×ˢ B) ×ˢ C := by
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨⟨Finset.subset_univ _, hI⟩, ⟨Finset.mem_univ _, hw_full, hw_lucky⟩⟩,
        ⟨Finset.mem_univ _, hv_mem⟩⟩
    refine ⟨((I, w), v), hmem, ?_⟩
    simp only [hmem, ↓reduceDIte]
    funext i
    apply Fin.ext
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceDIte, w, aN]
      have hsymm : ((I.orderIsoOfFin hI) ((I.orderIsoOfFin hI).symm ⟨i, hi⟩) : Fin n) = i :=
        congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨i, hi⟩)
      rw [hsymm]
    · simp only [hi, ↓reduceDIte, v, aN]
      have hsymm : ((Iᶜ.orderIsoOfFin hIc) ((Iᶜ.orderIsoOfFin hIc).symm ⟨i, Finset.mem_compl.mpr hi⟩) : Fin n) = i :=
        congrArg Subtype.val ((Iᶜ.orderIsoOfFin hIc).apply_symm_apply ⟨i, Finset.mem_compl.mpr hi⟩)
      rw [hsymm]
      have hge : ¬ (a i : ℕ) < j := fun hlt => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hlt⟩)
      omega

/-- **Abel Identity 2 (in `ℚ`)**:
For `m < y`,
`(y - m) * ∑_{k=0}^{m} C(m, k) * pfCount k * (y - k)^(m - k) / (y - k) = (y + 1 - m) * (y + 1)^(m - 1)`
(written without negative exponents so it also covers `m = 0`). -/
lemma abel2_rat (m y : ℕ) (hmy : m < y) :
    ((y - m : ℕ) : ℚ) *
      ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℚ) * (pfCount k : ℚ) *
          (((y - k : ℕ) : ℚ) ^ (m - k) / ((y - k : ℕ) : ℚ)) =
      (((y + 1 - m : ℕ) : ℚ) / ((y + 1 : ℕ) : ℚ)) * ((y + 1 : ℕ) : ℚ) ^ m := by
  have hy1_ne : ((y + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  cases m with
  | zero =>
    have hy_ne : (y : ℚ) ≠ 0 := by exact_mod_cast (by omega : y ≠ 0)
    have hpf0 : pfCount 0 = 1 := by have h := pfCount_eq 0; simp at h; omega
    simp only [Nat.sub_zero, Nat.zero_add, Finset.sum_range_one, Nat.choose_self,
      Nat.cast_one, hpf0, pow_zero, one_mul, one_div]
    field_simp [hy_ne, hy1_ne]
  | succ m =>
    have habel_succ :
        ∑ k ∈ Finset.range (m + 2),
          ((m + 1).choose k : ℚ) * (pfCount k : ℚ) * ((y - k : ℕ) : ℚ) ^ (m + 1 - k) =
          ((y + 1 : ℕ) : ℚ) ^ (m + 1) := by
      exact_mod_cast abel1_nat (m + 1) y (by omega)
    have habel_prev :
        ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℚ) * (pfCount k : ℚ) * ((y - k : ℕ) : ℚ) ^ (m - k) =
          ((y + 1 : ℕ) : ℚ) ^ m := by
      exact_mod_cast abel1_nat m y (by omega)
    rw [Finset.mul_sum]
    have hsplit : ∀ k ∈ Finset.range (m + 2),
        ((y - (m + 1) : ℕ) : ℚ) *
          (((m + 1).choose k : ℚ) * (pfCount k : ℚ) *
            (((y - k : ℕ) : ℚ) ^ (m + 1 - k) / ((y - k : ℕ) : ℚ))) =
        ((m + 1).choose k : ℚ) * (pfCount k : ℚ) * ((y - k : ℕ) : ℚ) ^ (m + 1 - k) -
        ((m + 1 - k : ℕ) : ℚ) * ((m + 1).choose k : ℚ) * (pfCount k : ℚ) *
          (((y - k : ℕ) : ℚ) ^ (m + 1 - k) / ((y - k : ℕ) : ℚ)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hyk_ne : ((y - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : y - k ≠ 0)
      have hsub_cast : ((y - (m + 1) : ℕ) : ℚ) = ((y - k : ℕ) : ℚ) - ((m + 1 - k : ℕ) : ℚ) := by
        have : y - (m + 1) + (m + 1 - k) = y - k := by omega
        have h' : ((y - (m + 1) : ℕ) : ℚ) + ((m + 1 - k : ℕ) : ℚ) = ((y - k : ℕ) : ℚ) := by
          exact_mod_cast this
        linarith
      rw [hsub_cast]
      field_simp [hyk_ne]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, habel_succ]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((m + 1 - k : ℕ) : ℚ) * ((m + 1).choose k : ℚ) * (pfCount k : ℚ) *
          (((y - k : ℕ) : ℚ) ^ (m + 1 - k) / ((y - k : ℕ) : ℚ)) =
        ((m + 1 : ℕ) : ℚ) * ((m.choose k : ℚ) * (pfCount k : ℚ) * ((y - k : ℕ) : ℚ) ^ (m - k)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hyk_ne : ((y - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : y - k ≠ 0)
      have hpow : ((y - k : ℕ) : ℚ) ^ (m + 1 - k) / ((y - k : ℕ) : ℚ) =
          ((y - k : ℕ) : ℚ) ^ (m - k) := by
        rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ, mul_div_cancel_right₀ _ hyk_ne]
      rw [hpow]
      have hbin : (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
        have h2 := Nat.choose_mul_succ_eq m k
        linarith
      have hbin_q : ((m + 1 - k : ℕ) : ℚ) * ((m + 1).choose k : ℚ) =
          ((m + 1 : ℕ) : ℚ) * (m.choose k : ℚ) := by exact_mod_cast hbin
      calc ((m + 1 - k : ℕ) : ℚ) * ((m + 1).choose k : ℚ) * (pfCount k : ℚ) *
              ((y - k : ℕ) : ℚ) ^ (m - k)
          = (((m + 1 - k : ℕ) : ℚ) * ((m + 1).choose k : ℚ)) *
              ((pfCount k : ℚ) * ((y - k : ℕ) : ℚ) ^ (m - k)) := by ring
        _ = (((m + 1 : ℕ) : ℚ) * (m.choose k : ℚ)) *
              ((pfCount k : ℚ) * ((y - k : ℕ) : ℚ) ^ (m - k)) := by rw [hbin_q]
        _ = ((m + 1 : ℕ) : ℚ) * ((m.choose k : ℚ) * (pfCount k : ℚ) * ((y - k : ℕ) : ℚ) ^ (m - k)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, habel_prev]
    have hcast : ((y + 1 - (m + 1) : ℕ) : ℚ) = ((y + 1 : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ) := by
      have : y + 1 - (m + 1) + (m + 1) = y + 1 := by omega
      have h' : ((y + 1 - (m + 1) : ℕ) : ℚ) + ((m + 1 : ℕ) : ℚ) = ((y + 1 : ℕ) : ℚ) := by
        exact_mod_cast this
      linarith
    rw [hcast, pow_succ]
    field_simp [hy1_ne]


/-! ## Part 5: Main Exact Formula and Asymptotic Limit (Hadaway et al., Conjecture 13) -/

/-- Inner bracket cancellation in the proof of Conjecture 13:
For `2 ≤ j` and `0 ≤ m ≤ j - 2`,
`(j - 1 - m) * [((j + 1) / (2 * j)) * j^m - ∑_{k=0}^m C(m, k) * pfCount k * ((j - k) / (2 * (j - 1 - k))) * (j - 1 - k)^(m - k)]
  = - (1 / (2 * j)) * j^m`. -/
lemma inner_bracket_cancel (j m : ℕ) (hj : 2 ≤ j) (hm : m + 2 ≤ j) :
    ((j - 1 - m : ℕ) : ℚ) *
      ((((j : ℚ) + 1) / (2 * (j : ℚ))) * (j : ℚ) ^ m -
        ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℚ) * (pfCount k : ℚ) *
            ((((j - k : ℕ) : ℚ) / (2 * ((j - 1 - k : ℕ) : ℚ))) *
              ((j - 1 - k : ℕ) : ℚ) ^ (m - k))) =
      -((1 : ℚ) / (2 * (j : ℚ))) * (j : ℚ) ^ m := by
  set y := j - 1
  have hy_eq : (y : ℚ) + 1 = (j : ℚ) := by
    have : y + 1 = j := by omega
    exact_mod_cast this
  have hy1_eq : ((y + 1 : ℕ) : ℚ) = (j : ℚ) := by
    have : y + 1 = j := by omega
    exact_mod_cast this
  have hmy : m < y := by omega
  have hj_ne : (j : ℚ) ≠ 0 := by positivity
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (m.choose k : ℚ) * (pfCount k : ℚ) *
        ((((j - k : ℕ) : ℚ) / (2 * ((j - 1 - k : ℕ) : ℚ))) *
          ((j - 1 - k : ℕ) : ℚ) ^ (m - k)) =
      (1 / 2 : ℚ) * ((m.choose k : ℚ) * (pfCount k : ℚ) * ((y - k : ℕ) : ℚ) ^ (m - k)) +
      (1 / 2 : ℚ) * ((m.choose k : ℚ) * (pfCount k : ℚ) *
        (((y - k : ℕ) : ℚ) ^ (m - k) / ((y - k : ℕ) : ℚ))) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hyk_ne : ((y - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : y - k ≠ 0)
    have hjk : ((j - k : ℕ) : ℚ) = ((y - k : ℕ) : ℚ) + 1 := by
      have : j - k = (y - k) + 1 := by omega
      exact_mod_cast this
    have hj1k : ((j - 1 - k : ℕ) : ℚ) = ((y - k : ℕ) : ℚ) := rfl
    rw [hjk, hj1k]
    field_simp [hyk_ne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hab1 : ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℚ) * (pfCount k : ℚ) * ((y - k : ℕ) : ℚ) ^ (m - k) = (j : ℚ) ^ m := by
    have h := abel1_nat m y (by omega)
    have hq : ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℚ) * (pfCount k : ℚ) * ((y - k : ℕ) : ℚ) ^ (m - k) =
        ((y + 1 : ℕ) : ℚ) ^ m := by exact_mod_cast h
    rw [hq, hy1_eq]
  have hab2 := abel2_rat m y hmy
  rw [hy1_eq] at hab2
  have hjm_cast : ((j - 1 - m : ℕ) : ℚ) = ((y - m : ℕ) : ℚ) := rfl
  have hym1_cast : ((y + 1 - m : ℕ) : ℚ) = ((y - m : ℕ) : ℚ) + 1 := by
    have : y + 1 - m = (y - m) + 1 := by omega
    exact_mod_cast this
  rw [hab1, hjm_cast]
  calc ((y - m : ℕ) : ℚ) *
        ((((j : ℚ) + 1) / (2 * (j : ℚ))) * (j : ℚ) ^ m -
          ((1 / 2 : ℚ) * (j : ℚ) ^ m +
            (1 / 2 : ℚ) * ∑ k ∈ Finset.range (m + 1),
              (m.choose k : ℚ) * (pfCount k : ℚ) *
                (((y - k : ℕ) : ℚ) ^ (m - k) / ((y - k : ℕ) : ℚ))))
      = ((y - m : ℕ) : ℚ) * ((((j : ℚ) + 1) / (2 * (j : ℚ)) - 1 / 2) * (j : ℚ) ^ m) -
        (1 / 2 : ℚ) * (((y - m : ℕ) : ℚ) * ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℚ) * (pfCount k : ℚ) *
            (((y - k : ℕ) : ℚ) ^ (m - k) / ((y - k : ℕ) : ℚ))) := by ring
    _ = ((y - m : ℕ) : ℚ) * ((((j : ℚ) + 1) / (2 * (j : ℚ)) - 1 / 2) * (j : ℚ) ^ m) -
        (1 / 2 : ℚ) * ((((y + 1 - m : ℕ) : ℚ) / (j : ℚ)) * (j : ℚ) ^ m) := by rw [hab2]
    _ = -((1 : ℚ) / (2 * (j : ℚ))) * (j : ℚ) ^ m := by
        rw [hym1_cast]
        field_simp [hj_ne]
        ring

/-- **Main Theorem (Hadaway et al., Conjecture 13 — Exact Formula)**:
For every `j ≥ 2` and `n ≥ j`, the number of parking functions of length `n` for which
spot `j` (0-indexed `j - 1`) is lucky equals
`((j + 1) / (2 * j)) * (n + 1)^(n - 1) - f_j(n) * (n - j + 1)^(n - j + 1)`. -/
theorem hadaway_conj13_exact (j n : ℕ) (hj : 2 ≤ j) (hjn : j ≤ n) :
    (luckySpotCount n j : ℚ) =
      (((j : ℚ) + 1) / (2 * (j : ℚ))) * ((n : ℚ) + 1) ^ (n - 1) -
      (fPoly j).eval (n : ℚ) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - j + 1) := by
  have hj_ne : (j : ℚ) ≠ 0 := by positivity
  have hnj1_cast : ((n - j + 1 : ℕ) : ℚ) = (n : ℚ) - (j : ℚ) + 1 := by
    have h1 : (n - j : ℕ) + j = n := Nat.sub_add_cancel hjn
    have h2 : ((n - j : ℕ) : ℚ) + (j : ℚ) = (n : ℚ) := by exact_mod_cast h1
    push_cast; linarith
  have hnj1_ne : (n : ℚ) - (j : ℚ) + 1 ≠ 0 := by rw [← hnj1_cast]; positivity
  -- Multiply both sides by (n - j + 1)
  apply mul_left_cancel₀ hnj1_ne
  -- Step 1: Expand LHS using Lemma 3 + Generalized Pollak
  have hlhs1 : ((n : ℚ) - (j : ℚ) + 1) * (luckySpotCount n j : ℚ) =
      ∑ m ∈ Finset.Icc j n,
        (n.choose m : ℚ) * (fullLucky j m : ℚ) *
          (((m : ℚ) - (j : ℚ) + 1) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m)) := by
    rw [luckySpotCount_eq_sum n j (by omega) hjn, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hgp := genPollak_eq (n - j) (m - j) (by omega)
    have hgp_q : ((n - j + 1 : ℕ) : ℚ) * (genPollak (n - j) (m - j) : ℚ) =
        ((m - j + 1 : ℕ) : ℚ) * ((n - j + 1 : ℕ) : ℚ) ^ (n - j - (m - j)) := by
      exact_mod_cast hgp
    have hmj1 : ((m - j + 1 : ℕ) : ℚ) = (m : ℚ) - (j : ℚ) + 1 := by
      have h1 : (m - j : ℕ) + j = m := Nat.sub_add_cancel hm.1
      have h2 : ((m - j : ℕ) : ℚ) + (j : ℚ) = (m : ℚ) := by exact_mod_cast h1
      push_cast; linarith
    have hexp : n - j - (m - j) = n - m := by omega
    rw [hnj1_cast, hmj1, hexp] at hgp_q
    push_cast
    calc ((n : ℚ) - (j : ℚ) + 1) * ((n.choose m : ℚ) * (fullLucky j m : ℚ) * (genPollak (n - j) (m - j) : ℚ))
        = (n.choose m : ℚ) * (fullLucky j m : ℚ) * (((n : ℚ) - (j : ℚ) + 1) * (genPollak (n - j) (m - j) : ℚ)) := by ring
      _ = (n.choose m : ℚ) * (fullLucky j m : ℚ) * (((m : ℚ) - (j : ℚ) + 1) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m)) := by rw [hgp_q]
  -- Step 2: Substitute Lemma 2 + Lemma 1 for fullLucky j m
  have hfull_eq : ∀ m ∈ Finset.Icc j n,
      (fullLucky j m : ℚ) =
        (((j : ℚ) + 1) / (2 * (j : ℚ))) * (j : ℚ) ^ m -
          ∑ k ∈ Finset.range (j - 1),
            (m.choose k : ℚ) * (pfCount k : ℚ) *
              ((((j - k : ℕ) : ℚ) / (2 * ((j - 1 - k : ℕ) : ℚ))) *
                ((j - 1 - k : ℕ) : ℚ) ^ (m - k)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hdec := unconstrainedLucky_decomp j m hj hm.1
    have hdec_q : (unconstrainedLucky j m : ℚ) =
        (fullLucky j m : ℚ) +
          ∑ k ∈ Finset.range (j - 1),
            (m.choose k : ℚ) * (pfCount k : ℚ) * (unconstrainedLucky (j - 1 - k) (m - k) : ℚ) := by
      exact_mod_cast hdec
    have hUj : (unconstrainedLucky j m : ℚ) = (((j : ℚ) + 1) / (2 * (j : ℚ))) * (j : ℚ) ^ m := by
      have h := unconstrainedLucky_eq j m (by omega) hm.1
      have hq : 2 * (j : ℚ) * (unconstrainedLucky j m : ℚ) = ((j : ℚ) + 1) * (j : ℚ) ^ m := by
        exact_mod_cast h
      have h2j : (2 : ℚ) * (j : ℚ) ≠ 0 := by positivity
      field_simp [hj_ne]
      linarith
    have hUk : ∀ k ∈ Finset.range (j - 1),
        (unconstrainedLucky (j - 1 - k) (m - k) : ℚ) =
          (((j - k : ℕ) : ℚ) / (2 * ((j - 1 - k : ℕ) : ℚ))) *
            ((j - 1 - k : ℕ) : ℚ) ^ (m - k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h := unconstrainedLucky_eq (j - 1 - k) (m - k) (by omega) (by omega)
      have hq : 2 * ((j - 1 - k : ℕ) : ℚ) * (unconstrainedLucky (j - 1 - k) (m - k) : ℚ) =
          (((j - 1 - k : ℕ) : ℚ) + 1) * ((j - 1 - k : ℕ) : ℚ) ^ (m - k) := by
        exact_mod_cast h
      have hc_ne : ((j - 1 - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : j - 1 - k ≠ 0)
      have hjk : ((j - 1 - k : ℕ) : ℚ) + 1 = ((j - k : ℕ) : ℚ) := by
        have : (j - 1 - k) + 1 = j - k := by omega
        exact_mod_cast this
      rw [hjk] at hq
      field_simp [hc_ne]
      linarith
    have hsum_eq : ∑ k ∈ Finset.range (j - 1),
        (m.choose k : ℚ) * (pfCount k : ℚ) * (unconstrainedLucky (j - 1 - k) (m - k) : ℚ) =
        ∑ k ∈ Finset.range (j - 1),
          (m.choose k : ℚ) * (pfCount k : ℚ) *
            ((((j - k : ℕ) : ℚ) / (2 * ((j - 1 - k : ℕ) : ℚ))) *
              ((j - 1 - k : ℕ) : ℚ) ^ (m - k)) := by
      apply Finset.sum_congr rfl
      intro k hk; rw [hUk k hk]
    linarith
  -- Step 3: Split the sum into main term T₁ and subtracted double sum T₂
  rw [hlhs1]
  have hlhs2 :
      ∑ m ∈ Finset.Icc j n,
        (n.choose m : ℚ) * (fullLucky j m : ℚ) *
          (((m : ℚ) - (j : ℚ) + 1) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m)) =
      (((j : ℚ) + 1) / (2 * (j : ℚ))) *
        ∑ m ∈ Finset.Icc j n,
          (n.choose m : ℚ) * (j : ℚ) ^ m * ((m : ℚ) - (j : ℚ) + 1) *
            ((n : ℚ) - (j : ℚ) + 1) ^ (n - m) -
      ∑ k ∈ Finset.range (j - 1),
        (pfCount k : ℚ) * (((j - k : ℕ) : ℚ) / (2 * ((j - 1 - k : ℕ) : ℚ))) *
          ∑ m ∈ Finset.Icc j n,
            (n.choose m : ℚ) * (m.choose k : ℚ) * ((j - 1 - k : ℕ) : ℚ) ^ (m - k) *
              ((m : ℚ) - (j : ℚ) + 1) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m) := by
    have hrew : ∀ m ∈ Finset.Icc j n,
        (n.choose m : ℚ) * (fullLucky j m : ℚ) *
          (((m : ℚ) - (j : ℚ) + 1) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m)) =
        (((j : ℚ) + 1) / (2 * (j : ℚ))) *
          ((n.choose m : ℚ) * (j : ℚ) ^ m * ((m : ℚ) - (j : ℚ) + 1) *
            ((n : ℚ) - (j : ℚ) + 1) ^ (n - m)) -
        ∑ k ∈ Finset.range (j - 1),
          (pfCount k : ℚ) * (((j - k : ℕ) : ℚ) / (2 * ((j - 1 - k : ℕ) : ℚ))) *
            ((n.choose m : ℚ) * (m.choose k : ℚ) * ((j - 1 - k : ℕ) : ℚ) ^ (m - k) *
              ((m : ℚ) - (j : ℚ) + 1) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m)) := by
      intro m hm
      rw [hfull_eq m hm, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · ring
      · apply Finset.sum_congr rfl; intro k _; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum]
  rw [hlhs2]
  -- Step 4: Replace Icc j n sums using binomial_main_term and binomial_vanish_term
  have hmain_tail :
      ∑ m ∈ Finset.Icc j n,
        (n.choose m : ℚ) * (j : ℚ) ^ m * ((m : ℚ) - (j : ℚ) + 1) *
          ((n : ℚ) - (j : ℚ) + 1) ^ (n - m) =
      ((n : ℚ) - (j : ℚ) + 1) * ((n : ℚ) + 1) ^ (n - 1) +
        ∑ m ∈ Finset.range (j - 1),
          (n.choose m : ℚ) * (j : ℚ) ^ m * ((j - 1 - m : ℕ) : ℚ) *
            ((n : ℚ) - (j : ℚ) + 1) ^ (n - m) := by
    have hfull := binomial_main_term n j (by omega)
    have hsplit : Finset.range (n + 1) = Finset.range j ∪ Finset.Icc j n := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range j) (Finset.Icc j n) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      rw [Finset.mem_range] at hm1; rw [Finset.mem_Icc] at hm2; omega
    rw [hsplit, Finset.sum_union hdisj] at hfull
    have hrange_j : Finset.range j = insert (j - 1) (Finset.range (j - 1)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hrange_j, Finset.sum_insert (by simp)] at hfull
    have hzero : ((j - 1 : ℕ) : ℚ) - (j : ℚ) + 1 = 0 := by
      have : (j - 1 : ℕ) + 1 = j := by omega
      have h' : ((j - 1 : ℕ) : ℚ) + 1 = (j : ℚ) := by exact_mod_cast this
      linarith
    simp only [hzero, mul_zero, zero_mul, zero_add] at hfull
    have hneg : ∑ m ∈ Finset.range (j - 1),
        (n.choose m : ℚ) * (j : ℚ) ^ m * ((m : ℚ) - (j : ℚ) + 1) *
          ((n : ℚ) - (j : ℚ) + 1) ^ (n - m) =
        -(∑ m ∈ Finset.range (j - 1),
          (n.choose m : ℚ) * (j : ℚ) ^ m * ((j - 1 - m : ℕ) : ℚ) *
            ((n : ℚ) - (j : ℚ) + 1) ^ (n - m)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_range] at hm
      have hsub : ((j - 1 - m : ℕ) : ℚ) = (j : ℚ) - 1 - (m : ℚ) := by
        have : (j - 1 - m) + m + 1 = j := by omega
        have h' : ((j - 1 - m : ℕ) : ℚ) + (m : ℚ) + 1 = (j : ℚ) := by exact_mod_cast this
        linarith
      rw [hsub]; ring
    linarith
  have hvanish_tail : ∀ k ∈ Finset.range (j - 1),
      ∑ m ∈ Finset.Icc j n,
        (n.choose m : ℚ) * (m.choose k : ℚ) * ((j - 1 - k : ℕ) : ℚ) ^ (m - k) *
          ((m : ℚ) - (j : ℚ) + 1) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m) =
      ∑ m ∈ Finset.Ico k (j - 1),
        (n.choose m : ℚ) * (m.choose k : ℚ) * ((j - 1 - k : ℕ) : ℚ) ^ (m - k) *
          ((j - 1 - m : ℕ) : ℚ) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hfull := binomial_vanish_term n j k hjn (by omega)
    have hsplit : Finset.Ico k (n + 1) = Finset.Ico k j ∪ Finset.Icc j n := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Ico k j) (Finset.Icc j n) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      rw [Finset.mem_Ico] at hm1; rw [Finset.mem_Icc] at hm2; omega
    rw [hsplit, Finset.sum_union hdisj] at hfull
    have hico_j : Finset.Ico k j = insert (j - 1) (Finset.Ico k (j - 1)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : j - 1 ∉ Finset.Ico k (j - 1) := by simp
    rw [hico_j, Finset.sum_insert hnotmem] at hfull
    have hzero : ((j - 1 : ℕ) : ℚ) - (j : ℚ) + 1 = 0 := by
      have : (j - 1 : ℕ) + 1 = j := by omega
      have h' : ((j - 1 : ℕ) : ℚ) + 1 = (j : ℚ) := by exact_mod_cast this
      linarith
    simp only [hzero, mul_zero, zero_mul, zero_add] at hfull
    have hneg : ∑ m ∈ Finset.Ico k (j - 1),
        (n.choose m : ℚ) * (m.choose k : ℚ) * ((j - 1 - k : ℕ) : ℚ) ^ (m - k) *
          ((m : ℚ) - (j : ℚ) + 1) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m) =
        -(∑ m ∈ Finset.Ico k (j - 1),
          (n.choose m : ℚ) * (m.choose k : ℚ) * ((j - 1 - k : ℕ) : ℚ) ^ (m - k) *
            ((j - 1 - m : ℕ) : ℚ) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hsub : ((j - 1 - m : ℕ) : ℚ) = (j : ℚ) - 1 - (m : ℚ) := by
        have : (j - 1 - m) + m + 1 = j := by omega
        have h' : ((j - 1 - m : ℕ) : ℚ) + (m : ℚ) + 1 = (j : ℚ) := by exact_mod_cast this
        linarith
      rw [hsub]; ring
    linarith
  rw [hmain_tail]
  have hsub_sum :
      ∑ k ∈ Finset.range (j - 1),
        (pfCount k : ℚ) * (((j - k : ℕ) : ℚ) / (2 * ((j - 1 - k : ℕ) : ℚ))) *
          ∑ m ∈ Finset.Icc j n,
            (n.choose m : ℚ) * (m.choose k : ℚ) * ((j - 1 - k : ℕ) : ℚ) ^ (m - k) *
              ((m : ℚ) - (j : ℚ) + 1) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m) =
      ∑ m ∈ Finset.range (j - 1),
        (n.choose m : ℚ) * ((j - 1 - m : ℕ) : ℚ) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m) *
          ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℚ) * (pfCount k : ℚ) *
              ((((j - k : ℕ) : ℚ) / (2 * ((j - 1 - k : ℕ) : ℚ))) *
                ((j - 1 - k : ℕ) : ℚ) ^ (m - k)) := by
    have h1 : ∀ k ∈ Finset.range (j - 1),
        (pfCount k : ℚ) * (((j - k : ℕ) : ℚ) / (2 * ((j - 1 - k : ℕ) : ℚ))) *
          ∑ m ∈ Finset.Icc j n,
            (n.choose m : ℚ) * (m.choose k : ℚ) * ((j - 1 - k : ℕ) : ℚ) ^ (m - k) *
              ((m : ℚ) - (j : ℚ) + 1) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m) =
        ∑ m ∈ Finset.range (j - 1),
          if k ≤ m then
            (pfCount k : ℚ) * (((j - k : ℕ) : ℚ) / (2 * ((j - 1 - k : ℕ) : ℚ))) *
              ((n.choose m : ℚ) * (m.choose k : ℚ) * ((j - 1 - k : ℕ) : ℚ) ^ (m - k) *
                ((j - 1 - m : ℕ) : ℚ) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m))
          else 0 := by
      intro k hk
      rw [hvanish_tail k hk, Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext m; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hflt : (Finset.range (j - 1)).filter (fun k => k ≤ m) = Finset.range (m + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hflt]
    apply Finset.sum_congr rfl
    intro k _; ring
  rw [hsub_sum]
  -- Step 5: Combine the two range (j - 1) sums and apply inner_bracket_cancel
  have hcombine :
      (((j : ℚ) + 1) / (2 * (j : ℚ))) *
        (((n : ℚ) - (j : ℚ) + 1) * ((n : ℚ) + 1) ^ (n - 1) +
          ∑ m ∈ Finset.range (j - 1),
            (n.choose m : ℚ) * (j : ℚ) ^ m * ((j - 1 - m : ℕ) : ℚ) *
              ((n : ℚ) - (j : ℚ) + 1) ^ (n - m)) -
      ∑ m ∈ Finset.range (j - 1),
        (n.choose m : ℚ) * ((j - 1 - m : ℕ) : ℚ) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m) *
          ∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℚ) * (pfCount k : ℚ) *
              ((((j - k : ℕ) : ℚ) / (2 * ((j - 1 - k : ℕ) : ℚ))) *
                ((j - 1 - k : ℕ) : ℚ) ^ (m - k)) =
      ((n : ℚ) - (j : ℚ) + 1) *
        ((((j : ℚ) + 1) / (2 * (j : ℚ))) * ((n : ℚ) + 1) ^ (n - 1)) +
      ∑ m ∈ Finset.range (j - 1),
        (n.choose m : ℚ) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m) *
          (((j - 1 - m : ℕ) : ℚ) *
            ((((j : ℚ) + 1) / (2 * (j : ℚ))) * (j : ℚ) ^ m -
              ∑ k ∈ Finset.range (m + 1),
                (m.choose k : ℚ) * (pfCount k : ℚ) *
                  ((((j - k : ℕ) : ℚ) / (2 * ((j - 1 - k : ℕ) : ℚ))) *
                    ((j - 1 - k : ℕ) : ℚ) ^ (m - k)))) := by
    rw [mul_add, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro m _; ring
  rw [hcombine]
  have hcancel :
      ∑ m ∈ Finset.range (j - 1),
        (n.choose m : ℚ) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m) *
          (((j - 1 - m : ℕ) : ℚ) *
            ((((j : ℚ) + 1) / (2 * (j : ℚ))) * (j : ℚ) ^ m -
              ∑ k ∈ Finset.range (m + 1),
                (m.choose k : ℚ) * (pfCount k : ℚ) *
                  ((((j - k : ℕ) : ℚ) / (2 * ((j - 1 - k : ℕ) : ℚ))) *
                    ((j - 1 - k : ℕ) : ℚ) ^ (m - k)))) =
      -((n : ℚ) - (j : ℚ) + 1) *
        ((fPoly j).eval (n : ℚ) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - j + 1)) := by
    rw [fPoly_eval_nat j n hjn]
    have hstep : ∀ m ∈ Finset.range (j - 1),
        (n.choose m : ℚ) * ((n : ℚ) - (j : ℚ) + 1) ^ (n - m) *
          (((j - 1 - m : ℕ) : ℚ) *
            ((((j : ℚ) + 1) / (2 * (j : ℚ))) * (j : ℚ) ^ m -
              ∑ k ∈ Finset.range (m + 1),
                (m.choose k : ℚ) * (pfCount k : ℚ) *
                  ((((j - k : ℕ) : ℚ) / (2 * ((j - 1 - k : ℕ) : ℚ))) *
                    ((j - 1 - k : ℕ) : ℚ) ^ (m - k)))) =
        -((n : ℚ) - (j : ℚ) + 1) * ((1 : ℚ) / (2 * (j : ℚ))) *
          ((n.choose m : ℚ) * (j : ℚ) ^ m * ((n - j + 1 : ℕ) : ℚ) ^ (j - 2 - m)) *
          ((n : ℚ) - (j : ℚ) + 1) ^ (n - j + 1) := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [inner_bracket_cancel j m hj (by omega), hnj1_cast]
      have hexp : n - m = 1 + (j - 2 - m) + (n - j + 1) := by omega
      rw [hexp, pow_add, pow_add, pow_one]
      ring
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hcancel]
  ring

/-! ### Asymptotic Limit -/

/-- Helper: `((n.choose m : ℝ) / (n + 1 : ℝ)^m) → 1 / m!` as `n → ∞`. -/
lemma tendsto_choose_div_pow_succ (m : ℕ) :
    Filter.Tendsto (fun n : ℕ => (n.choose m : ℝ) / ((n : ℝ) + 1) ^ m)
      Filter.atTop (nhds ((1 : ℝ) / (m.factorial : ℝ))) := by
  have hdesc : ∀ n : ℕ, (n.choose m : ℝ) = ((n.descFactorial m : ℕ) : ℝ) / (m.factorial : ℝ) := by
    intro n
    have h : n.descFactorial m = m.factorial * n.choose m := Nat.descFactorial_eq_factorial_mul_choose n m
    have hq : ((n.descFactorial m : ℕ) : ℝ) = (m.factorial : ℝ) * (n.choose m : ℝ) := by exact_mod_cast h
    have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfac]; linarith
  have hprod : ∀ (k n : ℕ), k ≤ n →
      ((n.descFactorial k : ℕ) : ℝ) / ((n : ℝ) + 1) ^ k =
        ∏ i ∈ Finset.range k, (((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1)) := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro n hkn
      rw [Nat.descFactorial_succ, Nat.cast_mul, Finset.prod_range_succ, pow_succ]
      have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
        have h1 : (n - k : ℕ) + k = n := Nat.sub_add_cancel (by omega)
        have h2 : ((n - k : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast h1
        linarith
      rw [hcast, ← ih n (by omega)]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
  have hlim_factor : ∀ i : ℕ,
      Filter.Tendsto (fun n : ℕ => ((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
    intro i
    have hrew : ∀ n : ℕ, ((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1) = 1 - ((i : ℝ) + 1) / ((n : ℝ) + 1) := by
      intro n
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    simp_rw [hrew]
    have hzero : Filter.Tendsto (fun n : ℕ => ((i : ℝ) + 1) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub hzero
  have hlim_prod : ∀ k : ℕ, Filter.Tendsto
      (fun n : ℕ => ∏ i ∈ Finset.range k, (((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1)))
      Filter.atTop (nhds 1) := by
    intro k
    induction k with
    | zero => simpa using (tendsto_const_nhds (x := (1 : ℝ)))
    | succ k ih =>
      have h := ih.mul (hlim_factor k)
      rw [mul_one] at h
      refine h.congr fun n => ?_
      rw [Finset.prod_range_succ]
  have hlim_desc : Filter.Tendsto
      (fun n : ℕ => ((n.descFactorial m : ℕ) : ℝ) / ((n : ℝ) + 1) ^ m)
      Filter.atTop (nhds 1) := by
    refine (hlim_prod m).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop m] with n hn
    exact (hprod m n hn).symm
  have hlim_final : Filter.Tendsto
      (fun n : ℕ => (((n.descFactorial m : ℕ) : ℝ) / ((n : ℝ) + 1) ^ m) / (m.factorial : ℝ))
      Filter.atTop (nhds ((1 : ℝ) / (m.factorial : ℝ))) :=
    hlim_desc.div_const (m.factorial : ℝ)
  refine hlim_final.congr fun n => ?_
  rw [hdesc n]; ring

/-- **Main Theorem (Hadaway et al., Conjecture 13 — Asymptotic Limit)**:
For every fixed `j ≥ 2`, the proportion of parking functions of length `n` for which
spot `j` is lucky converges to `(j + 1) / (2 * j) - r_j * exp(-j)` as `n → ∞`,
where `r_j = (1 / (2 * j)) * ∑_{m=0}^{j-2} j^m / m! > 0` is the leading coefficient of `f_j`. -/
theorem hadaway_conj13_asymptotic (j : ℕ) (hj : 2 ≤ j) :
    Filter.Tendsto
      (fun n : ℕ => (luckySpotCount n j : ℝ) / (pfCount n : ℝ))
      Filter.atTop
      (nhds (((j : ℝ) + 1) / (2 * (j : ℝ)) - (rCoeff j : ℝ) * Real.exp (-(j : ℝ)))) := by
  -- Step 1: Limit of (fPoly j).eval n / (n + 1)^(j - 2) → rCoeff j
  have hlim_f : Filter.Tendsto
      (fun n : ℕ => (((fPoly j).eval (n : ℚ) : ℚ) : ℝ) / ((n : ℝ) + 1) ^ (j - 2))
      Filter.atTop (nhds (rCoeff j : ℝ)) := by
    have hsum_lim : Filter.Tendsto
        (fun n : ℕ =>
          ((1 : ℝ) / (2 * (j : ℝ))) *
            ∑ m ∈ Finset.range (j - 1),
              ((n.choose m : ℝ) / ((n : ℝ) + 1) ^ m) * (j : ℝ) ^ m *
                (((n : ℝ) - (j : ℝ) + 1) / ((n : ℝ) + 1)) ^ (j - 2 - m))
        Filter.atTop
        (nhds (((1 : ℝ) / (2 * (j : ℝ))) *
          ∑ m ∈ Finset.range (j - 1), ((1 : ℝ) / (m.factorial : ℝ)) * (j : ℝ) ^ m * (1 : ℝ) ^ (j - 2 - m))) := by
      apply Filter.Tendsto.const_mul
      have h2 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) - (j : ℝ) + 1) / ((n : ℝ) + 1))
          Filter.atTop (nhds 1) := by
        have hrew : ∀ n : ℕ, ((n : ℝ) - (j : ℝ) + 1) / ((n : ℝ) + 1) = 1 - (j : ℝ) / ((n : ℝ) + 1) := by
          intro n; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]; ring
        simp_rw [hrew]
        have hzero : Filter.Tendsto (fun n : ℕ => (j : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub hzero
      have hterm_lim : ∀ m : ℕ, Filter.Tendsto
          (fun n : ℕ => ((n.choose m : ℝ) / ((n : ℝ) + 1) ^ m) * (j : ℝ) ^ m *
            (((n : ℝ) - (j : ℝ) + 1) / ((n : ℝ) + 1)) ^ (j - 2 - m))
          Filter.atTop (nhds (((1 : ℝ) / (m.factorial : ℝ)) * (j : ℝ) ^ m * (1 : ℝ) ^ (j - 2 - m))) :=
        fun m => ((tendsto_choose_div_pow_succ m).mul_const ((j : ℝ) ^ m)).mul (h2.pow (j - 2 - m))
      have hsum_range : ∀ k : ℕ, Filter.Tendsto
          (fun n : ℕ => ∑ m ∈ Finset.range k,
            ((n.choose m : ℝ) / ((n : ℝ) + 1) ^ m) * (j : ℝ) ^ m *
              (((n : ℝ) - (j : ℝ) + 1) / ((n : ℝ) + 1)) ^ (j - 2 - m))
          Filter.atTop
          (nhds (∑ m ∈ Finset.range k, ((1 : ℝ) / (m.factorial : ℝ)) * (j : ℝ) ^ m * (1 : ℝ) ^ (j - 2 - m))) := by
        intro k
        induction k with
        | zero => simpa using (tendsto_const_nhds (x := (0 : ℝ)))
        | succ k ih => simpa [Finset.sum_range_succ] using ih.add (hterm_lim k)
      exact hsum_range (j - 1)
    have hr_eq : ((1 : ℝ) / (2 * (j : ℝ))) *
        ∑ m ∈ Finset.range (j - 1), ((1 : ℝ) / (m.factorial : ℝ)) * (j : ℝ) ^ m * (1 : ℝ) ^ (j - 2 - m) =
        (rCoeff j : ℝ) := by
      unfold rCoeff
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro m _; ring
    rw [hr_eq] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop j] with n hjn
    rw [fPoly_eval_nat j n hjn]
    push_cast
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    have hnj : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
      have h1 : (n - j : ℕ) + j = n := Nat.sub_add_cancel hjn
      have h2 : ((n - j : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by exact_mod_cast h1
      linarith
    have hpow : ((n : ℝ) + 1) ^ (j - 2) = ((n : ℝ) + 1) ^ m * ((n : ℝ) + 1) ^ (j - 2 - m) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hnj, div_pow, hpow]
    have hne1 : ((n : ℝ) + 1) ^ m ≠ 0 := by positivity
    have hne2 : ((n : ℝ) + 1) ^ (j - 2 - m) ≠ 0 := by positivity
    field_simp [hne1, hne2]
  -- Step 2: Limit of ((n - j + 1) / (n + 1))^(n - j + 1) → exp(-j)
  have hlim_exp : Filter.Tendsto
      (fun n : ℕ => (((n : ℝ) - (j : ℝ) + 1) / ((n : ℝ) + 1)) ^ (n - j + 1))
      Filter.atTop (nhds (Real.exp (-(j : ℝ)))) := by
    have hbase := Real.tendsto_one_add_div_pow_exp (-(j : ℝ))
    have hshift : Filter.Tendsto
        (fun n : ℕ => (1 + (-(j : ℝ)) / ((n + 1 : ℕ) : ℝ)) ^ (n + 1))
        Filter.atTop (nhds (Real.exp (-(j : ℝ)))) :=
      hbase.comp (Filter.tendsto_add_atTop_nat 1)
    have hratio : Filter.Tendsto
        (fun n : ℕ => (((n : ℝ) + 1) / ((n : ℝ) - (j : ℝ) + 1)) ^ j)
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) - (j : ℝ) + 1) / ((n : ℝ) + 1))
          Filter.atTop (nhds 1) := by
        have hrew : ∀ n : ℕ, ((n : ℝ) - (j : ℝ) + 1) / ((n : ℝ) + 1) = 1 - (j : ℝ) / ((n : ℝ) + 1) := by
          intro n; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]; ring
        simp_rw [hrew]
        have hzero : Filter.Tendsto (fun n : ℕ => (j : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub hzero
      have hinv := h1.inv₀ (by norm_num)
      have hpow := hinv.pow j
      simpa [inv_div] using hpow
    have hprod := hshift.mul hratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop j] with n hjn
    have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnj1_pos : (0 : ℝ) < (n : ℝ) - (j : ℝ) + 1 := by
      have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
      linarith
    have hne2 : (n : ℝ) - (j : ℝ) + 1 ≠ 0 := ne_of_gt hnj1_pos
    have hrew1 : 1 + (-(j : ℝ)) / ((n + 1 : ℕ) : ℝ) = ((n : ℝ) - (j : ℝ) + 1) / ((n : ℝ) + 1) := by
      push_cast; field_simp [hne1]; ring
    rw [hrew1, show n + 1 = (n - j + 1) + j by omega, pow_add, mul_assoc]
    have hcancel : (((n : ℝ) - (j : ℝ) + 1) / ((n : ℝ) + 1)) ^ j *
        (((n : ℝ) + 1) / ((n : ℝ) - (j : ℝ) + 1)) ^ j = 1 := by
      rw [← mul_pow]
      have h1 : (((n : ℝ) - (j : ℝ) + 1) / ((n : ℝ) + 1)) *
          (((n : ℝ) + 1) / ((n : ℝ) - (j : ℝ) + 1)) = 1 := by
        field_simp [hne1, hne2]
      rw [h1, one_pow]
    rw [hcancel, mul_one]
  -- Step 3: Combine Step 1 and Step 2 via hadaway_conj13_exact
  have hcomb : Filter.Tendsto
      (fun n : ℕ =>
        (((j : ℝ) + 1) / (2 * (j : ℝ))) -
          ((((fPoly j).eval (n : ℚ) : ℚ) : ℝ) / ((n : ℝ) + 1) ^ (j - 2)) *
            ((((n : ℝ) - (j : ℝ) + 1) / ((n : ℝ) + 1)) ^ (n - j + 1)))
      Filter.atTop
      (nhds (((j : ℝ) + 1) / (2 * (j : ℝ)) - (rCoeff j : ℝ) * Real.exp (-(j : ℝ)))) :=
    tendsto_const_nhds.sub (hlim_f.mul hlim_exp)
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop j] with n hjn
  have hexact := hadaway_conj13_exact j n hj hjn
  have hexact_r : (luckySpotCount n j : ℝ) =
      (((j : ℝ) + 1) / (2 * (j : ℝ))) * ((n : ℝ) + 1) ^ (n - 1) -
        (((fPoly j).eval (n : ℚ) : ℚ) : ℝ) * ((n : ℝ) - (j : ℝ) + 1) ^ (n - j + 1) := by
    have h := congrArg (Rat.cast (K := ℝ)) hexact
    simpa using h
  have hpf : (pfCount n : ℝ) = ((n : ℝ) + 1) ^ (n - 1) := by
    have h := pfCount_eq n
    have hr : ((n : ℝ) + 1) * (pfCount n : ℝ) = ((n : ℝ) + 1) ^ n := by exact_mod_cast h
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hpow : ((n : ℝ) + 1) ^ n = ((n : ℝ) + 1) ^ (n - 1) * ((n : ℝ) + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow] at hr
    exact mul_left_cancel₀ hne (by linarith)
  rw [hexact_r, hpf]
  have hne_tot : ((n : ℝ) + 1) ^ (n - 1) ≠ 0 := by positivity
  have hexp : n - 1 = (j - 2) + (n - j + 1) := by omega
  rw [sub_div, mul_div_cancel_right₀ _ hne_tot]
  congr 1
  rw [hexp, pow_add, div_pow]
  have hne1 : ((n : ℝ) + 1) ^ (j - 2) ≠ 0 := by positivity
  have hne2 : ((n : ℝ) + 1) ^ (n - j + 1) ≠ 0 := by positivity
  field_simp [hne1, hne2]
  rw [pow_add]; ring

end HadawayConj13

#print axioms HadawayConj13.hadaway_conj13_exact
#print axioms HadawayConj13.fPoly_natDegree
#print axioms HadawayConj13.fPoly_leadingCoeff
#print axioms HadawayConj13.rCoeff_pos
#print axioms HadawayConj13.hadaway_conj13_asymptotic
