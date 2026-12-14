/-
  Binary AS-GASP: Optimality and Non-Obvious Manipulability (NOM)
  Resolves the open conjecture of Fomenko & Varricchio (2026, arXiv:2606.05048, Table 1 & §5).
  Zero external dependencies; Lean 4.36.0.
-/

namespace BinaryASGASP

-- ============================================================================
-- Section 1: Finite Sums, Counts, and Basic Arithmetic Helpers
-- ============================================================================

def b2n (b : Bool) : Nat := if b then 1 else 0

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by
  cases b <;> decide

theorem b2n_true : b2n true = 1 := rfl
theorem b2n_false : b2n false = 0 := rfl

def sumFin (n : Nat) (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map f).sum

def countFin (n : Nat) (P : Fin n → Bool) : Nat :=
  sumFin n (fun i => b2n (P i))

theorem sum_map_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.Mem.head t)
    have h2 := ih (fun x hx => h x (List.Mem.tail a hx))
    omega

theorem sum_map_le {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.Mem.head t)
    have h2 := ih (fun x hx => h x (List.Mem.tail a hx))
    omega

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih, Nat.succ_mul]
    omega

theorem sum_map_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, Nat.mul_add]

theorem sum_map_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, Nat.add_mul]

theorem sum_map_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    (la.map (fun a => (lb.map (fun b => f a b)).sum)).sum =
    (lb.map (fun b => (la.map (fun a => f a b)).sum)).sum := by
  induction la with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction lb with
    | nil => rfl
    | cons b tb ihb =>
      rw [List.map_cons, List.sum_cons, Nat.zero_add]
      exact ihb
  | cons a ta iha =>
    simp only [List.map_cons, List.sum_cons]
    rw [iha]
    rw [← sum_map_add lb (fun b => f a b) (fun b => (ta.map (fun x => f x b)).sum)]

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g :=
  sum_map_congr (fun x _ => h x)

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g :=
  sum_map_le (fun x _ => h x)

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g :=
  sum_map_add (List.finRange n) f g

theorem sumFin_swap {n k : Nat} (f : Fin n → Fin k → Nat) :
    sumFin n (fun i => sumFin k (fun j => f i j)) =
    sumFin k (fun j => sumFin n (fun i => f i j)) :=
  sum_map_swap (List.finRange n) (List.finRange k) f

theorem sumFin_zero {n : Nat} : sumFin n (fun _ => 0) = 0 := by
  unfold sumFin
  rw [sum_map_const]
  simp

theorem sumFin_const {n : Nat} (c : Nat) : sumFin n (fun _ => c) = n * c := by
  unfold sumFin
  rw [sum_map_const, List.length_finRange]

theorem sumFin_ite_eq {n : Nat} (k : Fin n) (c : Nat) :
    sumFin n (fun i => if i = k then c else 0) = c := by
  unfold sumFin
  have hmem : k ∈ List.finRange n := List.mem_finRange k
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  suffices ∀ (l : List (Fin n)), l.Nodup →
      (l.map (fun i => if i = k then c else 0)).sum = if k ∈ l then c else 0 by
    rw [this (List.finRange n) hnodup]
    simp [hmem]
  intro l hnd
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    rw [ih hnd.2]
    by_cases hak : a = k
    · subst hak
      simp [hnd.1]
    · have hka : k ≠ a := fun h => hak h.symm
      by_cases hkt : k ∈ t
      · simp [hak, hkt]
      · simp [hak, hka, hkt]

theorem sumFin_single_le {n : Nat} (f : Fin n → Nat) (k : Fin n) :
    f k ≤ sumFin n f := by
  calc f k = sumFin n (fun i => if i = k then f k else 0) := (sumFin_ite_eq k (f k)).symm
    _ ≤ sumFin n f := sumFin_le (fun i => by
        by_cases h : i = k
        · subst h; simp
        · simp [h])

theorem sumFin_update {n : Nat} (f : Fin n → Nat) (k : Fin n) (v : Nat) :
    sumFin n (fun i => if i = k then v else f i) + f k = sumFin n f + v := by
  have h1 : sumFin n (fun i => (if i = k then v else f i) + (if i = k then f k else 0)) =
            sumFin n (fun i => f i + (if i = k then v else 0)) := by
    apply sumFin_congr
    intro i
    by_cases h : i = k
    · subst h; simp; omega
    · simp [h]
  rw [sumFin_add, sumFin_add, sumFin_ite_eq, sumFin_ite_eq] at h1
  exact h1

theorem sumFin_split_bool {n : Nat} (P : Fin n → Bool) (f : Fin n → Nat) :
    sumFin n f =
    sumFin n (fun i => if P i then f i else 0) +
    sumFin n (fun i => if !P i then f i else 0) := by
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  cases P i <;> simp

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f :=
  sum_map_mul_left (List.finRange n) c f

theorem sumFin_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    sumFin n (fun i => f i * c) = sumFin n f * c :=
  sum_map_mul_right (List.finRange n) f c

theorem countFin_congr {n : Nat} {P Q : Fin n → Bool} (h : ∀ i, P i = Q i) :
    countFin n P = countFin n Q :=
  sumFin_congr (fun i => by rw [h i])

theorem countFin_le {n : Nat} {P Q : Fin n → Bool} (h : ∀ i, P i = true → Q i = true) :
    countFin n P ≤ countFin n Q :=
  sumFin_le (fun i => by
    cases hp : P i
    · exact Nat.zero_le _
    · rw [h i hp]; exact Nat.le_refl 1)

theorem countFin_split {n : Nat} (P Q : Fin n → Bool) :
    countFin n P =
    countFin n (fun i => P i && Q i) + countFin n (fun i => P i && !Q i) := by
  unfold countFin
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  dsimp only
  cases P i <;> cases Q i <;> rfl

theorem countFin_pos_of_exists {n : Nat} (P : Fin n → Bool) (k : Fin n) (hk : P k = true) :
    1 ≤ countFin n P := by
  have h := sumFin_single_le (fun i => b2n (P i)) k
  rw [hk] at h
  exact h

theorem exists_of_countFin_pos {n : Nat} (P : Fin n → Bool) (h : 0 < countFin n P) :
    ∃ k : Fin n, P k = true := by
  apply Classical.byContradiction
  intro hnone
  have hall : ∀ i : Fin n, P i = false := by
    intro i
    cases hp : P i
    · rfl
    · exact False.elim (hnone ⟨i, hp⟩)
  have hzero : countFin n P = 0 := by
    unfold countFin
    have h0 : sumFin n (fun i => b2n (P i)) = sumFin n (fun _ => 0) :=
      sumFin_congr (fun i => by rw [hall i]; rfl)
    rw [h0]
    exact sumFin_zero
  omega

theorem countFin_eq_zero_iff {n : Nat} (P : Fin n → Bool) :
    countFin n P = 0 ↔ ∀ i : Fin n, P i = false := by
  constructor
  · intro h i
    cases hp : P i
    · rfl
    · have := countFin_pos_of_exists P i hp; omega
  · intro hall
    unfold countFin
    have h0 : sumFin n (fun i => b2n (P i)) = sumFin n (fun _ => 0) :=
      sumFin_congr (fun i => by rw [hall i]; rfl)
    rw [h0]
    exact sumFin_zero

theorem countFin_ite_eq {n : Nat} (k : Fin n) :
    countFin n (fun i => decide (i = k)) = 1 := by
  unfold countFin
  have h : sumFin n (fun i => b2n (decide (i = k))) = sumFin n (fun i => if i = k then 1 else 0) :=
    sumFin_congr (fun i => by by_cases hi : i = k <;> simp [hi, b2n])
  rw [h]
  exact sumFin_ite_eq k 1

theorem countFin_ite_ne_le {n : Nat} (P : Fin n → Bool) (k : Fin n) (hk : P k = true) :
    countFin n (fun i => decide (i ≠ k) && P i) + 1 = countFin n P := by
  have h := countFin_split P (fun i => decide (i = k))
  have h1 : countFin n (fun i => P i && decide (i = k)) = 1 := by
    have heq : countFin n (fun i => P i && decide (i = k)) = countFin n (fun i => decide (i = k)) :=
      countFin_congr (fun i => by
        by_cases hi : i = k
        · subst hi; simp [hk]
        · simp [hi])
    rw [heq]
    exact countFin_ite_eq k
  have h2 : countFin n (fun i => P i && !decide (i = k)) =
            countFin n (fun i => decide (i ≠ k) && P i) := by
    apply countFin_congr
    intro i
    by_cases hi : i = k <;> simp [hi]
  omega

theorem sumFin_countFin_const {n : Nat} (P : Fin n → Bool) (c : Nat) :
    sumFin n (fun i => if P i then c else 0) = countFin n P * c := by
  unfold countFin
  rw [← sumFin_mul_right]
  apply sumFin_congr
  intro i
  cases P i <;> simp [b2n]

theorem sumFin_sumFin_prod {n : Nat} (P Q : Fin n → Bool) :
    sumFin n (fun i => if P i then countFin n Q else 0) = countFin n P * countFin n Q :=
  sumFin_countFin_const P (countFin n Q)

theorem exists_min_fin {n : Nat} (P : Fin n → Prop) (h : ∃ k : Fin n, P k) :
    ∃ k : Fin n, P k ∧ ∀ j : Fin n, j.val < k.val → ¬ P j := by
  suffices ∀ (b : Nat), (∃ k : Fin n, k.val < b ∧ P k) →
      ∃ k : Fin n, P k ∧ ∀ j : Fin n, j.val < k.val → ¬ P j by
    rcases h with ⟨k, hk⟩
    exact this n ⟨k, k.isLt, hk⟩
  intro b
  induction b with
  | zero => intro ⟨k, hk, _⟩; omega
  | succ m ih =>
    intro ⟨k, hkb, hk⟩
    by_cases hprev : ∃ j : Fin n, j.val < m ∧ P j
    · exact ih hprev
    · refine ⟨k, hk, fun j hjk hpj => ?_⟩
      apply hprev
      exact ⟨j, by omega, hpj⟩

theorem sumFin_fin_partition {n m : Nat} (f : Fin n → Option (Fin m)) (P : Fin n → Bool)
    (hsome : ∀ j : Fin n, P j = true → (f j).isSome = true) :
    sumFin m (fun a => countFin n (fun j => P j && decide (f j = some a))) = countFin n P := by
  unfold countFin
  rw [sumFin_swap]
  apply sumFin_congr
  intro j
  cases hp : P j
  · have h0 : sumFin m (fun a => b2n (P j && decide (f j = some a))) = sumFin m (fun _ => 0) :=
      sumFin_congr (fun a => by simp [hp, b2n])
    rw [h0, sumFin_zero]; rfl
  · have hs := hsome j hp
    cases hfj : f j with
    | none => rw [hfj] at hs; simp at hs
    | some a0 =>
      have h : sumFin m (fun a => b2n (P j && decide (f j = some a))) =
               sumFin m (fun a => if a = a0 then 1 else 0) :=
        sumFin_congr (fun a => by
          by_cases ha : a = a0
          · subst ha; simp [hp, hfj, b2n]
          · have hne : some a0 ≠ some a := fun h => ha (Option.some.inj h).symm
            simp [hp, hfj, ha, hne, b2n])
      rw [h, sumFin_ite_eq]; rfl

-- ============================================================================
-- Section 2: Binary AS-GASP Model and Pair-Minimizing Optimal Mechanism M*
-- ============================================================================

structure Valuation (n m : Nat) where
  p : Fin m → Bool
  w : Fin n → Bool

abbrev Profile (n m : Nat) := Fin n → Valuation n m
abbrev Assign (n m : Nat) := Fin n → Option (Fin m)

def updateProfile {n m : Nat} (d : Profile n m) (i : Fin n) (v : Valuation n m) : Profile n m :=
  fun j => if j = i then v else d j

def util {n m : Nat} (v : Valuation n m) (i : Fin n) (z : Assign n m) : Nat :=
  match z i with
  | none => 0
  | some a => b2n (v.p a) + countFin n (fun j => decide (j ≠ i ∧ z j = some a) && v.w j)

def SW {n m : Nat} (d : Profile n m) (z : Assign n m) : Nat :=
  sumFin n (fun i => util (d i) i z)

def doublePairs {n m : Nat} (z : Assign n m) : Nat :=
  sumFin n (fun i => countFin n (fun j => decide (j ≠ i ∧ (z i).isSome = true ∧ z j = z i)))

def actRank {m : Nat} : Option (Fin m) → Nat
  | some a => a.val
  | none => m

def lexLt {n m : Nat} (z1 z2 : Assign n m) : Prop :=
  ∃ k : Fin n, (∀ j : Fin n, j.val < k.val → z1 j = z2 j) ∧ actRank (z1 k) < actRank (z2 k)

def better {n m : Nat} (d : Profile n m) (z1 z2 : Assign n m) : Prop :=
  SW d z1 > SW d z2 ∨
  (SW d z1 = SW d z2 ∧ doublePairs z1 < doublePairs z2) ∨
  (SW d z1 = SW d z2 ∧ doublePairs z1 = doublePairs z2 ∧ lexLt z1 z2)

theorem actRank_inj {m : Nat} {x y : Option (Fin m)} (h : actRank x = actRank y) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => simp [actRank] at h; omega
  | some a =>
    cases y with
    | none => simp [actRank] at h; omega
    | some b =>
      simp [actRank] at h
      exact congrArg some (Fin.ext h)

theorem lexLt_irrefl {n m : Nat} (z : Assign n m) : ¬ lexLt z z := by
  intro ⟨k, _, hlt⟩
  exact Nat.lt_irrefl _ hlt

theorem lexLt_trans {n m : Nat} {z1 z2 z3 : Assign n m}
    (h12 : lexLt z1 z2) (h23 : lexLt z2 z3) : lexLt z1 z3 := by
  rcases h12 with ⟨k1, heq1, hlt1⟩
  rcases h23 with ⟨k2, heq2, hlt2⟩
  by_cases h : k1.val < k2.val
  · refine ⟨k1, fun j hj => ?_, ?_⟩
    · rw [heq1 j hj, heq2 j (Nat.lt_trans hj h)]
    · rw [← heq2 k1 h]; exact hlt1
  · by_cases h' : k2.val < k1.val
    · refine ⟨k2, fun j hj => ?_, ?_⟩
      · rw [heq1 j (Nat.lt_trans hj h'), heq2 j hj]
      · rw [heq1 k2 h']; exact hlt2
    · have hk : k1 = k2 := Fin.ext (by omega)
      subst hk
      exact ⟨k1, fun j hj => by rw [heq1 j hj, heq2 j hj], Nat.lt_trans hlt1 hlt2⟩

theorem lexLt_trichotomy {n m : Nat} (z1 z2 : Assign n m) :
    z1 = z2 ∨ lexLt z1 z2 ∨ lexLt z2 z1 := by
  by_cases heq : ∀ k : Fin n, z1 k = z2 k
  · exact Or.inl (funext heq)
  · have hex : ∃ k : Fin n, z1 k ≠ z2 k :=
      Classical.byContradiction (fun h => heq (fun k => Classical.byContradiction (fun hne => h ⟨k, hne⟩)))
    rcases exists_min_fin (fun k => z1 k ≠ z2 k) hex with ⟨k, hne, hmin⟩
    have hmin' : ∀ j : Fin n, j.val < k.val → z1 j = z2 j :=
      fun j hj => Classical.byContradiction (hmin j hj)
    have hrne : actRank (z1 k) ≠ actRank (z2 k) := fun h => hne (actRank_inj h)
    by_cases hlt : actRank (z1 k) < actRank (z2 k)
    · exact Or.inr (Or.inl ⟨k, hmin', hlt⟩)
    · have hgt : actRank (z2 k) < actRank (z1 k) := by omega
      exact Or.inr (Or.inr ⟨k, fun j hj => (hmin' j hj).symm, hgt⟩)

theorem better_irrefl {n m : Nat} (d : Profile n m) (z : Assign n m) : ¬ better d z z := by
  intro h
  rcases h with h | ⟨_, h⟩ | ⟨_, _, h⟩
  · exact Nat.lt_irrefl _ h
  · exact Nat.lt_irrefl _ h
  · exact lexLt_irrefl z h

theorem better_trans {n m : Nat} (d : Profile n m) {z1 z2 z3 : Assign n m}
    (h12 : better d z1 z2) (h23 : better d z2 z3) : better d z1 z3 := by
  rcases h12 with h12 | ⟨hsw12, hp12⟩ | ⟨hsw12, hp12, hl12⟩
  · rcases h23 with h23 | ⟨hsw23, _⟩ | ⟨hsw23, _, _⟩
    · exact Or.inl (Nat.lt_trans h23 h12)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · rcases h23 with h23 | ⟨hsw23, hp23⟩ | ⟨hsw23, hp23, _⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega, Nat.lt_trans hp12 hp23⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · rcases h23 with h23 | ⟨hsw23, hp23⟩ | ⟨hsw23, hp23, hl23⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, lexLt_trans hl12 hl23⟩)

theorem better_trichotomy {n m : Nat} (d : Profile n m) (z1 z2 : Assign n m) :
    z1 = z2 ∨ better d z1 z2 ∨ better d z2 z1 := by
  by_cases hsw1 : SW d z1 > SW d z2
  · exact Or.inr (Or.inl (Or.inl hsw1))
  · by_cases hsw2 : SW d z2 > SW d z1
    · exact Or.inr (Or.inr (Or.inl hsw2))
    · have hsw : SW d z1 = SW d z2 := by omega
      by_cases hp1 : doublePairs z1 < doublePairs z2
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hsw, hp1⟩)))
      · by_cases hp2 : doublePairs z2 < doublePairs z1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hsw.symm, hp2⟩)))
        · have hp : doublePairs z1 = doublePairs z2 := by omega
          rcases lexLt_trichotomy z1 z2 with heq | hl1 | hl2
          · exact Or.inl heq
          · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hsw, hp, hl1⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hsw.symm, hp.symm, hl2⟩)))

def allOpts (m : Nat) : List (Option (Fin m)) :=
  none :: (List.finRange m).map some

theorem mem_allOpts {m : Nat} (x : Option (Fin m)) : x ∈ allOpts m := by
  cases x with
  | none => exact List.Mem.head _
  | some a =>
    exact List.Mem.tail _ (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)

def extendAssign {n m : Nat} (a : Option (Fin m)) (f : Assign n m) : Assign (n + 1) m :=
  fun i => if h : i.val < n then f ⟨i.val, h⟩ else a

def allAssigns : (n m : Nat) → List (Assign n m)
  | 0, _ => [fun i => i.elim0]
  | n + 1, m =>
    (allOpts m).flatMap (fun a => (allAssigns n m).map (fun f => extendAssign a f))

theorem mem_allAssigns {n m : Nat} (z : Assign n m) : z ∈ allAssigns n m := by
  induction n with
  | zero =>
    simp only [allAssigns, List.mem_singleton]
    funext i; exact i.elim0
  | succ k ih =>
    simp only [allAssigns, List.mem_flatMap, List.mem_map]
    refine ⟨z ⟨k, Nat.lt_succ_self k⟩, mem_allOpts _, fun i => z ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ih _, ?_⟩
    funext i
    unfold extendAssign
    by_cases h : i.val < k
    · simp [h]
    · have hval : i.val = k := by
        have := i.isLt
        omega
      have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hval
      simp [hik]

theorem exists_best_in_list {n m : Nat} (d : Profile n m) (l : List (Assign n m)) (hne : l ≠ []) :
    ∃ z ∈ l, ∀ w ∈ l, w ≠ z → better d z w := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨a, List.Mem.head _, fun w hw hne => ?_⟩
      simp at hw
      exact False.elim (hne hw)
    | cons b t' =>
      rcases ih (List.cons_ne_nil b t') with ⟨z, hz, hbest⟩
      rcases better_trichotomy d a z with rfl | hab | hba
      · refine ⟨a, List.Mem.head _, fun w hw hne => ?_⟩
        cases hw with
        | head => exact False.elim (hne rfl)
        | tail _ hwt => exact hbest w hwt hne
      · refine ⟨a, List.Mem.head _, fun w hw hne => ?_⟩
        cases hw with
        | head => exact False.elim (hne rfl)
        | tail _ hwt =>
          by_cases hwz : w = z
          · subst hwz; exact hab
          · exact better_trans d hab (hbest w hwt hwz)
      · refine ⟨z, List.Mem.tail a hz, fun w hw hne => ?_⟩
        cases hw with
        | head => exact hba
        | tail _ hwt => exact hbest w hwt hne

theorem exists_Mstar {n m : Nat} (d : Profile n m) :
    ∃ z : Assign n m, ∀ w : Assign n m, w ≠ z → better d z w := by
  have hne : allAssigns n m ≠ [] := by
    intro h
    have hmem := mem_allAssigns (fun (_ : Fin n) => (none : Option (Fin m)))
    rw [h] at hmem
    cases hmem
  rcases exists_best_in_list d (allAssigns n m) hne with ⟨z, _, hbest⟩
  exact ⟨z, fun w hne => hbest w (mem_allAssigns w) hne⟩

noncomputable def Mstar {n m : Nat} (d : Profile n m) : Assign n m :=
  Classical.choose (exists_Mstar d)

theorem Mstar_best {n m : Nat} (d : Profile n m) (w : Assign n m) (hne : w ≠ Mstar d) :
    better d (Mstar d) w :=
  Classical.choose_spec (exists_Mstar d) w hne

theorem Mstar_optimal {n m : Nat} (d : Profile n m) (z : Assign n m) :
    SW d z ≤ SW d (Mstar d) := by
  by_cases h : z = Mstar d
  · subst h; exact Nat.le_refl _
  · rcases Mstar_best d z h with hsw | ⟨hsw, _⟩ | ⟨hsw, _, _⟩
    · exact Nat.le_of_lt hsw
    · exact Nat.le_of_eq hsw.symm
    · exact Nat.le_of_eq hsw.symm

theorem Mstar_not_better {n m : Nat} (d : Profile n m) (z : Assign n m) :
    ¬ better d z (Mstar d) := by
  intro h
  by_cases heq : z = Mstar d
  · rw [heq] at h; exact better_irrefl d _ h
  · exact better_irrefl d z (better_trans d h (Mstar_best d z heq))

-- ============================================================================
-- Section 3: NOM Definition and Condition 1 (Best-Case)
-- ============================================================================

def IsOptimal {n m : Nat} (M : Profile n m → Assign n m) : Prop :=
  ∀ d z, SW d z ≤ SW d (M d)

def IsNOM {n m : Nat} (M : Profile n m → Assign n m) : Prop :=
  (∀ (i : Fin n) (v_t d_i : Valuation n m) (d_minus : Profile n m),
    ∃ d_minus' : Profile n m,
      util v_t i (M (updateProfile d_minus i d_i)) ≤
      util v_t i (M (updateProfile d_minus' i v_t))) ∧
  (∀ (i : Fin n) (v_t d_i : Valuation n m) (d_minus : Profile n m),
    ∃ d_minus' : Profile n m,
      util v_t i (M (updateProfile d_minus' i d_i)) ≤
      util v_t i (M (updateProfile d_minus i v_t)))

def zeroVal (n m : Nat) : Valuation n m :=
  ⟨fun _ => false, fun _ => false⟩

theorem util_zeroVal {n m : Nat} (i : Fin n) (z : Assign n m) :
    util (zeroVal n m) i z = 0 := by
  unfold util zeroVal
  cases z i with
  | none => rfl
  | some a =>
    simp only [b2n_false, Nat.zero_add]
    unfold countFin
    have h : sumFin n (fun j => b2n (decide (j ≠ i ∧ z j = some a) && false)) =
             sumFin n (fun _ => 0) :=
      sumFin_congr (fun j => by simp [b2n])
    rw [h, sumFin_zero]

theorem SW_update_zero {n m : Nat} (i : Fin n) (v : Valuation n m) (z : Assign n m) :
    SW (updateProfile (fun _ => zeroVal n m) i v) z = util v i z := by
  unfold SW
  have h := sumFin_congr (n := n)
    (f := fun j => util (updateProfile (fun _ => zeroVal n m) i v j) j z)
    (g := fun j => if j = i then util v i z else 0) (fun j => by
      unfold updateProfile
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, util_zeroVal])
  rw [h, sumFin_ite_eq]

theorem optimal_nom_cond1 {n m : Nat} (M : Profile n m → Assign n m) (hopt : IsOptimal M) :
    ∀ (i : Fin n) (v_t d_i : Valuation n m) (d_minus : Profile n m),
      ∃ d_minus' : Profile n m,
        util v_t i (M (updateProfile d_minus i d_i)) ≤
        util v_t i (M (updateProfile d_minus' i v_t)) := by
  intro i v_t d_i d_minus
  refine ⟨fun _ => zeroVal n m, ?_⟩
  have h := hopt (updateProfile (fun _ => zeroVal n m) i v_t) (M (updateProfile d_minus i d_i))
  rw [SW_update_zero, SW_update_zero] at h
  exact h

-- ============================================================================
-- Section 4: Coalition Counts, Move Lemmas, and Optimal Outcome Bounds
-- ============================================================================

def countOther {n m : Nat} (z : Assign n m) (i : Fin n) (a : Fin m) : Nat :=
  countFin n (fun j => decide (j ≠ i ∧ z j = some a))

def countFriends {n m : Nat} (v : Valuation n m) (z : Assign n m) (i : Fin n) (a : Fin m) : Nat :=
  countFin n (fun j => decide (j ≠ i ∧ z j = some a) && v.w j)

def countEnemies {n m : Nat} (v : Valuation n m) (i : Fin n) : Nat :=
  countFin n (fun j => decide (j ≠ i) && !v.w j)

def countAllFriends {n m : Nat} (v : Valuation n m) (i : Fin n) : Nat :=
  countFin n (fun j => decide (j ≠ i) && v.w j)

def moveOne {n m : Nat} (z : Assign n m) (i : Fin n) (x : Option (Fin m)) : Assign n m :=
  fun j => if j = i then x else z j

def moveCoalition {n m : Nat} (z : Assign n m) (a0 b : Fin m) : Assign n m :=
  fun j => if z j = some a0 then some b else z j

theorem void_implies_zero_val {n m : Nat} (hm : 0 < m) (d : Profile n m) (i : Fin n)
    (z : Assign n m) (hopt : ∀ w, SW d w ≤ SW d z) (hzi : z i = none) :
    (∀ a : Fin m, (d i).p a = false) ∧ (∀ j : Fin n, j ≠ i → (d i).w j = false) := by
  have hp : ∀ a : Fin m, (d i).p a = false := by
    intro a
    cases hpa : (d i).p a
    · rfl
    · let z' := moveOne z i (some a)
      have hle := hopt z'
      have hge : SW d z + 1 ≤ SW d z' := by
        unfold SW
        have hstep : ∀ k : Fin n, util (d k) k z + (if k = i then 1 else 0) ≤ util (d k) k z' := by
          intro k
          by_cases hki : k = i
          · subst k
            simp only [util, hzi, z', moveOne, ite_true, hpa, b2n_true]
            omega
          · simp only [hki, ite_false, Nat.add_zero]
            unfold util z' moveOne
            simp only [hki, ite_false]
            cases hzk : z k with
            | none => exact Nat.le_refl 0
            | some ak =>
              apply Nat.add_le_add_left
              apply countFin_le
              intro j hj
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
              rcases hj with ⟨⟨hjk, hzj⟩, hw⟩
              have hji : j ≠ i := by
                intro hji'; subst j; rw [hzi] at hzj; cases hzj
              exact ⟨⟨hjk, by simp [hji, hzj]⟩, hw⟩
        have hsum := sumFin_le hstep
        rw [sumFin_add, sumFin_ite_eq] at hsum
        exact hsum
      omega
  have hw : ∀ j : Fin n, j ≠ i → (d i).w j = false := by
    intro j hji
    cases hwj : (d i).w j
    · rfl
    · let a0 : Fin m := ⟨0, hm⟩
      cases hzj : z j with
      | some aj =>
        let z' := moveOne z i (some aj)
        have hle := hopt z'
        have hge : SW d z + 1 ≤ SW d z' := by
          unfold SW
          have hstep : ∀ k : Fin n, util (d k) k z + (if k = i then 1 else 0) ≤ util (d k) k z' := by
            intro k
            by_cases hki : k = i
            · subst k
              simp only [util, hzi, z', moveOne, ite_true]
              have hpos : 1 ≤ countFin n (fun l => decide (l ≠ i ∧ (if l = i then some aj else z l) = some aj) && (d i).w l) := by
                apply countFin_pos_of_exists _ j
                simp [hji, hzj, hwj]
              omega
            · simp only [hki, ite_false, Nat.add_zero]
              unfold util z' moveOne
              simp only [hki, ite_false]
              cases hzk : z k with
              | none => exact Nat.le_refl 0
              | some ak =>
                apply Nat.add_le_add_left
                apply countFin_le
                intro l hl
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hl ⊢
                rcases hl with ⟨⟨hlk, hzl⟩, hwl⟩
                have hli : l ≠ i := by intro h; subst l; rw [hzi] at hzl; cases hzl
                exact ⟨⟨hlk, by simp [hli, hzl]⟩, hwl⟩
          have hsum := sumFin_le hstep
          rw [sumFin_add, sumFin_ite_eq] at hsum
          exact hsum
        omega
      | none =>
        let z' : Assign n m := fun k => if k = i ∨ k = j then some a0 else z k
        have hle := hopt z'
        have hge : SW d z + 1 ≤ SW d z' := by
          unfold SW
          have hstep : ∀ k : Fin n, util (d k) k z + (if k = i then 1 else 0) ≤ util (d k) k z' := by
            intro k
            by_cases hki : k = i
            · subst k
              simp only [util, hzi, z', true_or, ite_true]
              have hpos : 1 ≤ countFin n (fun l => decide (l ≠ i ∧ (if l = i ∨ l = j then some a0 else z l) = some a0) && (d i).w l) := by
                apply countFin_pos_of_exists _ j
                simp [hji, hwj]
              omega
            · simp only [hki, ite_false, Nat.add_zero]
              by_cases hkj : k = j
              · subst k
                simp only [util, hzj]
                exact Nat.zero_le _
              · unfold util z'
                simp only [hki, hkj, or_self, ite_false]
                cases hzk : z k with
                | none => exact Nat.le_refl 0
                | some ak =>
                  apply Nat.add_le_add_left
                  apply countFin_le
                  intro l hl
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl ⊢
                  rcases hl with ⟨⟨hlk, hzl⟩, hwl⟩
                  have hli : l ≠ i := by intro h; subst l; rw [hzi] at hzl; cases hzl
                  have hlj : l ≠ j := by intro h; subst l; rw [hzj] at hzl; cases hzl
                  exact ⟨⟨hlk, by simp [hli, hlj, hzl]⟩, hwl⟩
          have hsum := sumFin_le hstep
          rw [sumFin_add, sumFin_ite_eq] at hsum
          exact hsum
        omega
  exact ⟨hp, hw⟩

theorem friend_not_void {n m : Nat} (d : Profile n m) (i : Fin n) (a0 : Fin m)
    (z : Assign n m) (hopt : ∀ w, SW d w ≤ SW d z) (hzi : z i = some a0)
    (j : Fin n) (hji : j ≠ i) (hw : (d i).w j = true) :
    (z j).isSome = true := by
  cases hzj : z j with
  | some _ => rfl
  | none =>
    let z' := moveOne z j (some a0)
    have hle := hopt z'
    have hge : SW d z + 1 ≤ SW d z' := by
      unfold SW
      have hstep : ∀ k : Fin n, util (d k) k z + (if k = i then 1 else 0) ≤ util (d k) k z' := by
        intro k
        by_cases hki : k = i
        · subst k
          have hij : i ≠ j := fun h => hji h.symm
          simp only [util, hzi, z', moveOne, hij, ite_false, ite_true]
          have hsplit := countFin_ite_ne_le
            (fun l => decide (l ≠ i ∧ (if l = j then some a0 else z l) = some a0) && (d i).w l) j
            (by simp [hji, hw])
          have hsub : countFin n (fun l => decide (l ≠ i ∧ z l = some a0) && (d i).w l) ≤
                      countFin n (fun l => decide (l ≠ j) && (decide (l ≠ i ∧ (if l = j then some a0 else z l) = some a0) && (d i).w l)) := by
            apply countFin_le
            intro l hl
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hl ⊢
            rcases hl with ⟨⟨hli, hzl⟩, hwl⟩
            have hlj : l ≠ j := by intro h; subst l; rw [hzj] at hzl; cases hzl
            exact ⟨hlj, ⟨hli, by simp [hlj, hzl]⟩, hwl⟩
          omega
        · simp only [hki, ite_false, Nat.add_zero]
          by_cases hkj : k = j
          · subst k
            simp only [util, hzj]
            exact Nat.zero_le _
          · unfold util z' moveOne
            simp only [hkj, ite_false]
            cases hzk : z k with
            | none => exact Nat.le_refl 0
            | some ak =>
              apply Nat.add_le_add_left
              apply countFin_le
              intro l hl
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hl ⊢
              rcases hl with ⟨⟨hlk, hzl⟩, hwl⟩
              have hlj : l ≠ j := by intro h; subst l; rw [hzj] at hzl; cases hzl
              exact ⟨⟨hlk, by simp [hlj, hzl]⟩, hwl⟩
      have hsum := sumFin_le hstep
      rw [sumFin_add, sumFin_ite_eq] at hsum
      exact hsum
    omega

theorem coalition_merge_bound {n m : Nat} (d : Profile n m) (i : Fin n) (a0 b : Fin m)
    (z : Assign n m) (hopt : ∀ w, SW d w ≤ SW d z) (hzi : z i = some a0) (hb : b ≠ a0) :
    b2n ((d i).p b) + countFriends (d i) z i b ≤ util (d i) i z + countEnemies (d i) i := by
  let z' := moveCoalition z a0 b
  have hle := hopt z'
  have hstep : ∀ k : Fin n,
      util (d k) k z + (if k = i then b2n ((d i).p b) + countFriends (d i) z i b else 0) ≤
      util (d k) k z' + (if k = i then b2n ((d i).p a0) else 0) +
      b2n (decide (k ≠ i ∧ z k = some a0)) := by
    intro k
    by_cases hki : k = i
    · subst k
      simp only [ite_true, ne_eq, not_true_eq_false, false_and, decide_false, b2n_false, Nat.add_zero]
      unfold util z' moveCoalition countFriends
      simp only [hzi, ite_true]
      have hdisj : countFin n (fun j => decide (j ≠ i ∧ z j = some a0) && (d i).w j) +
                   countFin n (fun j => decide (j ≠ i ∧ z j = some b) && (d i).w j) ≤
                   countFin n (fun j => decide (j ≠ i ∧ (if z j = some a0 then some b else z j) = some b) && (d i).w j) := by
        unfold countFin
        rw [← sumFin_add]
        apply sumFin_le
        intro j
        by_cases hja0 : z j = some a0
        · simp [hja0, Ne.symm hb, b2n]
        · by_cases hjb : z j = some b
          · simp [hjb, hb, b2n]
          · simp [hja0, hjb, b2n]
      omega
    · simp only [hki, ite_false, Nat.add_zero]
      by_cases hzka0 : z k = some a0
      · simp only [hki, hzka0, ne_eq, not_false_eq_true, and_self, decide_true, b2n_true]
        unfold util z' moveCoalition
        simp only [hzka0, ite_true]
        have hp1 : b2n ((d k).p a0) ≤ 1 := b2n_le_one _
        have hcnt : countFin n (fun j => decide (j ≠ k ∧ z j = some a0) && (d k).w j) ≤
                    countFin n (fun j => decide (j ≠ k ∧ (if z j = some a0 then some b else z j) = some b) && (d k).w j) := by
          apply countFin_le
          intro j hj
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
          exact ⟨⟨hj.1.1, by simp [hj.1.2]⟩, hj.2⟩
        omega
      · simp only [hki, hzka0, ne_eq, not_false_eq_true, and_false, decide_false, b2n_false, Nat.add_zero]
        unfold util z' moveCoalition
        simp only [hzka0, ite_false]
        cases hzk : z k with
        | none => exact Nat.le_refl 0
        | some ak =>
          apply Nat.add_le_add_left
          apply countFin_le
          intro j hj
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
          rcases hj with ⟨⟨hjk, hzj⟩, hw⟩
          have haka0 : ak ≠ a0 := by intro h; subst h; exact hzka0 hzk
          exact ⟨⟨hjk, by simp [hzj, haka0]⟩, hw⟩
  have hsum := sumFin_le hstep
  rw [sumFin_add, sumFin_ite_eq, sumFin_add, sumFin_add, sumFin_ite_eq] at hsum
  have hsplit : countOther z i a0 ≤ countFriends (d i) z i a0 + countEnemies (d i) i := by
    unfold countOther countFriends countEnemies
    rw [countFin_split (fun j => decide (j ≠ i ∧ z j = some a0)) (fun j => (d i).w j)]
    apply Nat.add_le_add_left
    apply countFin_le
    intro j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
    exact ⟨hj.1.1, hj.2⟩
  have hutil : util (d i) i z = b2n ((d i).p a0) + countFriends (d i) z i a0 := by
    unfold util countFriends; rw [hzi]
  change SW d z + (b2n ((d i).p b) + countFriends (d i) z i b) ≤
         SW d z' + b2n ((d i).p a0) + countOther z i a0 at hsum
  omega

theorem doublePairs_moveOne {n m : Nat} (z : Assign n m) (i : Fin n) (a0 b : Fin m)
    (hzi : z i = some a0) (hb : b ≠ a0) :
    doublePairs (moveOne z i (some b)) + 2 * countOther z i a0 =
    doublePairs z + 2 * countOther z i b := by
  let z' := moveOne z i (some b)
  have hstep : ∀ k : Fin n,
      countFin n (fun j => decide (j ≠ k ∧ (z' k).isSome = true ∧ z' j = z' k)) +
      (if k = i then countOther z i a0 else 0) +
      b2n (decide (k ≠ i ∧ z k = some a0)) =
      countFin n (fun j => decide (j ≠ k ∧ (z k).isSome = true ∧ z j = z k)) +
      (if k = i then countOther z i b else 0) +
      b2n (decide (k ≠ i ∧ z k = some b)) := by
    intro k
    by_cases hki : k = i
    · subst k
      simp only [ite_true, ne_eq, not_true_eq_false, false_and, decide_false, b2n_false, Nat.add_zero]
      have h1 : countFin n (fun j => decide (j ≠ i ∧ (z' i).isSome = true ∧ z' j = z' i)) = countOther z i b := by
        unfold countOther z' moveOne
        apply countFin_congr; intro j
        by_cases hji : j = i <;> simp [hji]
      have h2 : countFin n (fun j => decide (j ≠ i ∧ (z i).isSome = true ∧ z j = z i)) = countOther z i a0 := by
        unfold countOther
        apply countFin_congr; intro j
        by_cases hji : j = i <;> simp [hji, hzi]
      rw [h1, h2]; omega
    · simp only [hki, ite_false, Nat.add_zero]
      by_cases hka0 : z k = some a0
      · have hkb : z k ≠ some b := by rw [hka0]; intro h; exact hb (Option.some.inj h).symm
        have hb1 : b2n (decide (k ≠ i ∧ z k = some a0)) = 1 := by simp [hki, hka0, b2n]
        have hb2 : b2n (decide (k ≠ i ∧ z k = some b)) = 0 := by simp [hkb, b2n]
        rw [hb1, hb2, Nat.add_zero]
        have hsp := countFin_ite_ne_le
          (fun j => decide (j ≠ k ∧ (z k).isSome = true ∧ z j = z k)) i
          (by simp [Ne.symm hki, hka0, hzi])
        have heq : countFin n (fun j => decide (j ≠ k ∧ (z' k).isSome = true ∧ z' j = z' k)) =
                   countFin n (fun j => decide (j ≠ i) && decide (j ≠ k ∧ (z k).isSome = true ∧ z j = z k)) := by
          unfold z' moveOne
          apply countFin_congr; intro j
          by_cases hji : j = i
          · subst j; simp [hki, hka0, hb]
          · simp [hji, hki, hka0]
        rw [heq, hsp]
        omega
      · by_cases hkb : z k = some b
        · have hb1 : b2n (decide (k ≠ i ∧ z k = some a0)) = 0 := by simp [hka0, b2n]
          have hb2 : b2n (decide (k ≠ i ∧ z k = some b)) = 1 := by simp [hki, hkb, b2n]
          rw [hb1, hb2, Nat.add_zero]
          have hsp := countFin_ite_ne_le
            (fun j => decide (j ≠ k ∧ (z' k).isSome = true ∧ z' j = z' k)) i
            (by unfold z' moveOne; simp [Ne.symm hki, hki, hkb])
          have heq : countFin n (fun j => decide (j ≠ k ∧ (z k).isSome = true ∧ z j = z k)) =
                     countFin n (fun j => decide (j ≠ i) && decide (j ≠ k ∧ (z' k).isSome = true ∧ z' j = z' k)) := by
            unfold z' moveOne
            apply countFin_congr; intro j
            by_cases hji : j = i
            · subst j; simp [hki, hkb, hzi, Ne.symm hb]
            · simp [hji, hki, hkb]
          rw [heq, hsp]
        · have hb1 : b2n (decide (k ≠ i ∧ z k = some a0)) = 0 := by simp [hka0, b2n]
          have hb2 : b2n (decide (k ≠ i ∧ z k = some b)) = 0 := by simp [hkb, b2n]
          rw [hb1, hb2, Nat.add_zero, Nat.add_zero]
          unfold z' moveOne
          apply countFin_congr; intro j
          by_cases hji : j = i
          · subst j; simp [hki, hzi, Ne.symm hka0, Ne.symm hkb]
          · simp [hji, hki]
  have hsum := sumFin_congr hstep
  rw [sumFin_add, sumFin_add, sumFin_ite_eq, sumFin_add, sumFin_add, sumFin_ite_eq] at hsum
  change doublePairs (moveOne z i (some b)) + countOther z i a0 + countOther z i a0 =
         doublePairs z + countOther z i b + countOther z i b at hsum
  omega

theorem zero_util_strict_bound {n m : Nat} (d : Profile n m) (i : Fin n) (a0 b : Fin m)
    (hzi : Mstar d i = some a0) (hu0 : util (d i) i (Mstar d) = 0) (hpb : (d i).p b = true) :
    countFriends (d i) (Mstar d) i b + 2 ≤ countEnemies (d i) i := by
  have hpa0 : (d i).p a0 = false := by
    cases hp : (d i).p a0
    · rfl
    · unfold util at hu0; rw [hzi] at hu0; simp [hp, b2n] at hu0
  have hb : b ≠ a0 := by intro h; subst h; rw [hpa0] at hpb; cases hpb
  have hfa0 : countFriends (d i) (Mstar d) i a0 = 0 := by
    unfold util at hu0; rw [hzi] at hu0; unfold countFriends; dsimp only at hu0; omega
  have hcb_le_e : countOther (Mstar d) i a0 ≤ countEnemies (d i) i := by
    unfold countOther countEnemies
    rw [countFin_split (fun j => decide (j ≠ i ∧ Mstar d j = some a0)) (fun j => (d i).w j)]
    change countFriends (d i) (Mstar d) i a0 + _ ≤ _
    rw [hfa0, Nat.zero_add]
    apply countFin_le
    intro j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
    exact ⟨hj.1.1, hj.2⟩
  let z' := moveOne (Mstar d) i (some b)
  have hsw : SW d (Mstar d) + 1 + countFriends (d i) (Mstar d) i b ≤ SW d z' + countOther (Mstar d) i a0 := by
    have hstep : ∀ k : Fin n,
        util (d k) k (Mstar d) + (if k = i then 1 + countFriends (d i) (Mstar d) i b else 0) ≤
        util (d k) k z' + b2n (decide (k ≠ i ∧ Mstar d k = some a0)) := by
      intro k
      by_cases hki : k = i
      · subst k
        simp only [ite_true, ne_eq, not_true_eq_false, false_and, decide_false, b2n_false, Nat.add_zero]
        have hu' : util (d i) i z' = 1 + countFriends (d i) (Mstar d) i b := by
          unfold util z' moveOne countFriends
          simp only [ite_true, hpb, b2n_true]
          congr 1
          apply countFin_congr; intro j
          by_cases hji : j = i <;> simp [hji]
        omega
      · simp only [hki, ite_false, Nat.add_zero]
        by_cases hka0 : Mstar d k = some a0
        · simp only [hki, hka0, ne_eq, not_false_eq_true, and_self, decide_true, b2n_true]
          unfold util z' moveOne
          simp only [hki, ite_false, hka0]
          have hsp := countFin_split
            (fun j => decide (j ≠ k ∧ Mstar d j = some a0) && (d k).w j)
            (fun j => decide (j = i))
          have h1 : countFin n (fun j => (decide (j ≠ k ∧ Mstar d j = some a0) && (d k).w j) && decide (j = i)) ≤ 1 := by
            have := countFin_le (n := n)
              (P := fun j => (decide (j ≠ k ∧ Mstar d j = some a0) && (d k).w j) && decide (j = i))
              (Q := fun j => decide (j = i))
              (fun j hj => by simp at hj; exact decide_eq_true hj.2)
            rw [countFin_ite_eq i] at this
            exact this
          have h2 : countFin n (fun j => (decide (j ≠ k ∧ Mstar d j = some a0) && (d k).w j) && !decide (j = i)) ≤
                    countFin n (fun j => decide (j ≠ k ∧ (if j = i then some b else Mstar d j) = some a0) && (d k).w j) := by
            apply countFin_le
            intro j hj
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hj ⊢
            exact ⟨⟨hj.1.1.1, by simp [hj.2, hj.1.1.2]⟩, hj.1.2⟩
          omega
        · simp only [hki, hka0, ne_eq, not_false_eq_true, and_false, decide_false, b2n_false, Nat.add_zero]
          unfold util z' moveOne
          simp only [hki, ite_false]
          cases hzk : Mstar d k with
          | none => exact Nat.le_refl 0
          | some ak =>
            apply Nat.add_le_add_left
            apply countFin_le
            intro j hj
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
            have hji : j ≠ i := by
              intro h; subst j; rw [hzi] at hj; exact hka0 (hzk.trans hj.1.2.symm)
            exact ⟨⟨hj.1.1, by simp [hji, hj.1.2]⟩, hj.2⟩
    have hsum := sumFin_le hstep
    rw [sumFin_add, sumFin_ite_eq, sumFin_add] at hsum
    change SW d (Mstar d) + (1 + countFriends (d i) (Mstar d) i b) ≤
           SW d z' + countOther (Mstar d) i a0 at hsum
    omega
  have hopt := Mstar_optimal d z'
  by_cases hgt : countFriends (d i) (Mstar d) i b + 2 ≤ countEnemies (d i) i
  · exact hgt
  · have heq1 : countOther (Mstar d) i a0 = countEnemies (d i) i := by omega
    have heq2 : countFriends (d i) (Mstar d) i b + 1 = countOther (Mstar d) i a0 := by omega
    have hsw_eq : SW d z' = SW d (Mstar d) := by omega
    have hcb_eq : countOther (Mstar d) i b = countFriends (d i) (Mstar d) i b := by
      have hEa0 : countFin n (fun j => decide (j ≠ i ∧ Mstar d j = some a0) && !(d i).w j) = countEnemies (d i) i := by
        have hsp := countFin_split (fun j => decide (j ≠ i ∧ Mstar d j = some a0)) (fun j => (d i).w j)
        change countOther (Mstar d) i a0 = countFriends (d i) (Mstar d) i a0 + _ at hsp
        omega
      have hEb0 : countFin n (fun j => decide (j ≠ i ∧ Mstar d j = some b) && !(d i).w j) = 0 := by
        have hle2 : countFin n (fun j => decide (j ≠ i ∧ Mstar d j = some a0) && !(d i).w j) +
                    countFin n (fun j => decide (j ≠ i ∧ Mstar d j = some b) && !(d i).w j) ≤
                    countEnemies (d i) i := by
          unfold countEnemies countFin
          rw [← sumFin_add]
          apply sumFin_le
          intro j
          by_cases hja0 : Mstar d j = some a0
          · have hjb : Mstar d j ≠ some b := by rw [hja0]; intro h; exact hb (Option.some.inj h).symm
            by_cases hji : j ≠ i <;> cases hwj : (d i).w j <;> simp [hja0, hji, hwj, Ne.symm hb, b2n]
          · by_cases hjb : Mstar d j = some b
            · by_cases hji : j ≠ i <;> cases hwj : (d i).w j <;> simp [hjb, hji, hwj, hb, b2n]
            · by_cases hji : j ≠ i <;> cases hwj : (d i).w j <;> simp [hja0, hjb, hji, hwj, b2n]
        omega
      have hspb := countFin_split (fun j => decide (j ≠ i ∧ Mstar d j = some b)) (fun j => (d i).w j)
      change countOther (Mstar d) i b = countFriends (d i) (Mstar d) i b + _ at hspb
      omega
    have hdp : doublePairs z' + 2 * countOther (Mstar d) i a0 =
               doublePairs (Mstar d) + 2 * countOther (Mstar d) i b :=
      doublePairs_moveOne (Mstar d) i a0 b hzi hb
    have hdp_lt : doublePairs z' < doublePairs (Mstar d) := by omega
    have hbet : better d z' (Mstar d) := Or.inr (Or.inl ⟨hsw_eq, hdp_lt⟩)
    exact False.elim (Mstar_not_better d z' hbet)


-- ============================================================================
-- Section 5: Partition-Clique Profiles and Universal Locking Lemmas
-- ============================================================================

def cliqueVal {n m : Nat} (i : Fin n) (assign : Fin n → Fin m) (pull : Fin m → Bool)
    (j : Fin n) : Valuation n m :=
  ⟨fun a => decide (a = assign j),
   fun k => if k = i then pull (assign j) else decide (assign k = assign j)⟩

def cliqueProfile {n m : Nat} (i : Fin n) (assign : Fin n → Fin m) (pull : Fin m → Bool) :
    Profile n m :=
  fun j => cliqueVal i assign pull j

def cliqueSize {n m : Nat} (i : Fin n) (assign : Fin n → Fin m) (c : Fin m) : Nat :=
  countFin n (fun j => decide (j ≠ i ∧ assign j = c))

-- Helper: SW gain when moving all of C_c (with pull c = false) back to some c
theorem nonpulling_restore_SW {n m : Nat} (i : Fin n) (assign : Fin n → Fin m)
    (pull : Fin m → Bool) (d_i : Valuation n m) (c : Fin m) (hnp : pull c = false)
    (z : Assign n m) :
    let d := updateProfile (cliqueProfile i assign pull) i d_i
    let z' : Assign n m := fun j => if j ≠ i ∧ assign j = c then some c else z j
    let S : Fin n → Bool := fun j => decide (j ≠ i ∧ assign j = c ∧ z j ≠ some c)
    let T : Fin n → Bool := fun j => decide (j ≠ i ∧ assign j = c ∧ z j = some c)
    SW d z + countFin n S + 2 * countFin n S * countFin n T ≤
    SW d z' + countFin n (fun j => S j && decide (z j = z i)) := by
  intro d z' S T
  have hstep : ∀ k : Fin n,
      util (d k) k z + b2n (S k) +
      (if S k then countFin n T else 0) +
      (if T k then countFin n S else 0) ≤
      util (d k) k z' + (if k = i then countFin n (fun j => S j && decide (z j = z i)) else 0) := by
    intro k
    by_cases hki : k = i
    · subst k
      have hSk : S i = false := by simp [S]
      have hTk : T i = false := by simp [T]
      simp only [hSk, hTk, b2n_false, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]
      unfold util
      have hz'i : z' i = z i := by simp [z']
      rw [hz'i]
      cases hzi : z i with
      | none => exact Nat.zero_le _
      | some a =>
        dsimp only
        have hsp := countFin_split (fun j => decide (j ≠ i ∧ z j = some a) && (d i).w j) S
        have h1 : countFin n (fun j => (decide (j ≠ i ∧ z j = some a) && (d i).w j) && S j) ≤
                  countFin n (fun j => S j && decide (z j = some a)) := by
          apply countFin_le; intro j hj
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
          exact ⟨hj.2, hj.1.1.2⟩
        have h2 : countFin n (fun j => (decide (j ≠ i ∧ z j = some a) && (d i).w j) && !S j) ≤
                  countFin n (fun j => decide (j ≠ i ∧ z' j = some a) && (d i).w j) := by
          apply countFin_le; intro j hj
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hj ⊢
          rcases hj with ⟨⟨⟨hji, hzj⟩, hw⟩, hnS⟩
          have hz'j : z' j = some a := by
            unfold z'
            by_cases hjc : assign j = c
            · have hzj_c : z j = some c := by
                apply Classical.byContradiction; intro hne
                have : S j = true := by simp [S, hji, hjc, hne]
                rw [this] at hnS; cases hnS
              simp [hji, hjc, ← hzj_c, hzj]
            · simp [hji, hjc, hzj]
          exact ⟨⟨hji, hz'j⟩, hw⟩
        omega
    · simp only [hki, ite_false, Nat.add_zero]
      have hdk : d k = cliqueVal i assign pull k := by simp [d, updateProfile, cliqueProfile, hki]
      by_cases hkc : assign k = c
      · by_cases hzkc : z k = some c
        · -- k ∈ T
          have hSk : S k = false := by simp [S, hzkc]
          have hTk : T k = true := by simp [T, hki, hkc, hzkc]
          simp only [hSk, hTk, b2n_false, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]
          rw [hdk]
          unfold util cliqueVal
          have hz'k : z' k = some c := by simp [z', hki, hkc]
          rw [hzkc, hz'k]
          simp only [hkc, decide_true, b2n_true]
          -- In z', k sees all of (T \ {k}) and all of S (disjoint!)
          have hdisj :
              countFin n (fun j => decide (j ≠ k ∧ z j = some c) && (if j = i then pull c else decide (assign j = c))) +
              countFin n S ≤
              countFin n (fun j => decide (j ≠ k ∧ z' j = some c) && (if j = i then pull c else decide (assign j = c))) := by
            unfold countFin
            rw [← sumFin_add]
            apply sumFin_le; intro j
            by_cases hSj : S j = true
            · have hSj' : j ≠ i ∧ assign j = c ∧ z j ≠ some c := by simpa [S] using hSj
              have hjk : j ≠ k := by intro h; subst h; exact hSj'.2.2 hzkc
              have hz'j : z' j = some c := by simp [z', hSj'.1, hSj'.2.1]
              simp [hSj, hSj'.1, hSj'.2.1, hSj'.2.2, hjk, hz'j, b2n]
            · have hSjf : S j = false := Bool.eq_false_iff.mpr hSj
              simp only [hSjf, b2n_false, Nat.add_zero]
              by_cases hj : (decide (j ≠ k ∧ z j = some c) && (if j = i then pull c else decide (assign j = c))) = true
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
                have hji : j ≠ i := by intro h; subst h; simp [hnp] at hj
                have hjc : assign j = c := by simpa [hji] using hj.2
                have hz'j : z' j = some c := by simp [z', hji, hjc]
                simp [hj.1.1, hj.1.2, hji, hjc, hz'j, b2n]
              · have hjf : (decide (j ≠ k ∧ z j = some c) && (if j = i then pull c else decide (assign j = c))) = false :=
                  Bool.eq_false_iff.mpr hj
                rw [hjf]; exact Nat.zero_le _
          omega
        · -- k ∈ S
          have hSk : S k = true := by simp [S, hki, hkc, hzkc]
          have hTk : T k = false := by simp [T, hzkc]
          simp only [hSk, hTk, b2n_true, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]
          rw [hdk]
          unfold util cliqueVal
          have hz'k : z' k = some c := by simp [z', hki, hkc]
          rw [hz'k]
          simp only [hkc, decide_true, b2n_true]
          -- In z', k gets 1 + (|S| - 1) + |T|. In z, k gets 0 + at most (|S| - 1)!
          have hle_z' :
              countFin n (fun j => decide (j ≠ k) && S j) + countFin n T ≤
              countFin n (fun j => decide (j ≠ k ∧ z' j = some c) && (if j = i then pull c else decide (assign j = c))) := by
            unfold countFin
            rw [← sumFin_add]
            apply sumFin_le; intro j
            by_cases hTj : T j = true
            · have hTj' : j ≠ i ∧ assign j = c ∧ z j = some c := by simpa [T] using hTj
              have hjk : j ≠ k := by intro h; subst h; exact hzkc hTj'.2.2
              have hSj : S j = false := by simp [S, hTj'.2.2]
              have hz'j : z' j = some c := by simp [z', hTj'.1, hTj'.2.1]
              simp [hTj, hSj, hTj'.1, hTj'.2.1, hjk, hz'j, b2n]
            · have hTjf : T j = false := Bool.eq_false_iff.mpr hTj
              simp only [hTjf, b2n_false, Nat.add_zero]
              by_cases hj : (decide (j ≠ k) && S j) = true
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
                have hSj' : j ≠ i ∧ assign j = c ∧ z j ≠ some c := by simpa [S] using hj.2
                have hz'j : z' j = some c := by simp [z', hSj'.1, hSj'.2.1]
                simp [hj.1, hj.2, hSj'.1, hSj'.2.1, hz'j, b2n]
              · have hjf : (decide (j ≠ k) && S j) = false := Bool.eq_false_iff.mpr hj
                rw [hjf]; exact Nat.zero_le _
          cases hzk : z k with
          | none => dsimp only; omega
          | some ak =>
            dsimp only
            have hakc : ak ≠ c := by intro h; subst h; exact hzkc hzk
            have hp0 : decide (ak = c) = false := decide_eq_false hakc
            rw [hp0, b2n_false, Nat.zero_add]
            have hle_z :
                countFin n (fun j => decide (j ≠ k ∧ z j = some ak) && (if j = i then pull c else decide (assign j = c))) ≤
                countFin n (fun j => decide (j ≠ k) && S j) := by
              apply countFin_le; intro j hj
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
              have hji : j ≠ i := by intro h; subst h; simp [hnp] at hj
              have hjc : assign j = c := by simpa [hji] using hj.2
              have hzjc : z j ≠ some c := by rw [hj.1.2]; intro h; exact hakc (Option.some.inj h)
              exact ⟨hj.1.1, by simp [S, hji, hjc, hzjc]⟩
            omega
      · -- assign k ≠ c: util unchanged!
        have hSk : S k = false := by simp [S, hkc]
        have hTk : T k = false := by simp [T, hkc]
        simp only [hSk, hTk, b2n_false, Bool.false_eq_true, ite_false, Nat.add_zero]
        rw [hdk]
        unfold util cliqueVal
        have hz'k : z' k = z k := by simp [z', hkc]
        rw [hz'k]
        cases hzk : z k with
        | none => exact Nat.le_refl 0
        | some ak =>
          apply Nat.add_le_add_left
          apply countFin_le; intro j hj
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
          have hz'j : z' j = some ak := by
            unfold z'
            by_cases hj' : j ≠ i ∧ assign j = c
            · have hji : j ≠ i := hj'.1
              have hjc : assign j = c := hj'.2
              have hkc' : assign j = assign k := by simpa [hji] using hj.2
              exact False.elim (hkc (hjc.symm.trans hkc').symm)
            · simp [hj', hj.1.2]
          exact ⟨⟨hj.1.1, hz'j⟩, hj.2⟩
  have hsum := sumFin_le hstep
  rw [sumFin_add, sumFin_add, sumFin_add, sumFin_add, sumFin_ite_eq] at hsum
  rw [sumFin_sumFin_prod S T, sumFin_sumFin_prod T S] at hsum
  have hcomm : countFin n T * countFin n S = countFin n S * countFin n T := Nat.mul_comm _ _
  have h2mul : 2 * countFin n S * countFin n T = countFin n S * countFin n T + countFin n S * countFin n T := by
    rw [Nat.two_mul, Nat.add_mul]
  change SW d z + countFin n S + countFin n S * countFin n T + countFin n T * countFin n S ≤
         SW d z' + countFin n (fun j => S j && decide (z j = z i)) at hsum
  omega

-- Lemma 5.1: In any SW-optimal z of (cliqueProfile, d_i), a non-pulling clique C_c is either
-- completely at c, or completely at z i = some b (with b ≠ c).
theorem nonpulling_displaced_all_at_zi {n m : Nat} (i : Fin n) (assign : Fin n → Fin m)
    (pull : Fin m → Bool) (d_i : Valuation n m) (c : Fin m) (hnp : pull c = false) :
    let d := updateProfile (cliqueProfile i assign pull) i d_i
    let z := Mstar d
    (∀ j : Fin n, j ≠ i → assign j = c → z j = some c) ∨
    (∃ b : Fin m, b ≠ c ∧ z i = some b ∧ ∀ j : Fin n, j ≠ i → assign j = c → z j = some b) := by
  intro d z
  let z' : Assign n m := fun j => if j ≠ i ∧ assign j = c then some c else z j
  let S : Fin n → Bool := fun j => decide (j ≠ i ∧ assign j = c ∧ z j ≠ some c)
  let T : Fin n → Bool := fun j => decide (j ≠ i ∧ assign j = c ∧ z j = some c)
  have hsw : SW d z + countFin n S + 2 * countFin n S * countFin n T ≤
             SW d z' + countFin n (fun j => S j && decide (z j = z i)) :=
    nonpulling_restore_SW i assign pull d_i c hnp z
  have h2mul : 2 * countFin n S * countFin n T = countFin n S * countFin n T + countFin n S * countFin n T := by
    rw [Nat.two_mul, Nat.add_mul]
  have hopt : SW d z' ≤ SW d z := Mstar_optimal d z'
  have hleS : countFin n (fun j => S j && decide (z j = z i)) ≤ countFin n S :=
    countFin_le (fun j hj => by simp at hj; exact hj.1)
  by_cases hS0 : countFin n S = 0
  · left
    intro j hji hjc
    have hSf := (countFin_eq_zero_iff S).mp hS0 j
    apply Classical.byContradiction; intro hne
    have : S j = true := by simp [S, hji, hjc, hne]
    rw [this] at hSf; cases hSf
  · right
    have hSpos : 0 < countFin n S := Nat.pos_of_ne_zero hS0
    have hT0 : countFin n T = 0 := by
      apply Classical.byContradiction; intro hTne
      have hTpos : 0 < countFin n T := Nat.pos_of_ne_zero hTne
      have hprod : 0 < countFin n S * countFin n T := Nat.mul_pos hSpos hTpos
      omega
    have heqS : countFin n (fun j => S j && decide (z j = z i)) = countFin n S := by omega
    -- Every j with S j = true has z j = z i
    have hS_zi : ∀ j : Fin n, S j = true → z j = z i := by
      intro j hSj
      apply Classical.byContradiction; intro hne
      have hsp := countFin_split S (fun k => decide (z k = z i))
      have hpos : 1 ≤ countFin n (fun k => S k && !decide (z k = z i)) := by
        apply countFin_pos_of_exists _ j
        simp [hSj, hne]
      omega
    -- Every j ≠ i with assign j = c has S j = true (since T = 0)
    have hallS : ∀ j : Fin n, j ≠ i → assign j = c → S j = true := by
      intro j hji hjc
      have hTf := (countFin_eq_zero_iff T).mp hT0 j
      have hne : z j ≠ some c := by
        intro h
        have hTt : T j = true := by simp [T, hji, hjc, h]
        rw [hTt] at hTf; cases hTf
      simp [S, hji, hjc, hne]
    -- Also z i cannot be none! (If z i = none, then in nonpulling_restore_SW, i loses 0, so SW(z') ≥ SW(z) + |S|!)
    -- Actually, wait: if z i = none, then S j && decide (z j = none) COULD be true!
    -- Let's check: if z i = none, util d_i i z = 0, so SW d z + |S| ≤ SW d z' directly!
    -- Wait: in hstep for k = i when z i = none, util d_i i z = 0 ≤ util d_i i z', so we didn't even need countFin!
    cases hzi : z i with
    | none =>
      -- Direct check: if z i = none, SW d z + |S| ≤ SW d z' directly!
      exfalso
      have hstep0 : ∀ k : Fin n, util (d k) k z + b2n (S k) ≤ util (d k) k z' := by
        intro k
        by_cases hki : k = i
        · subst k
          have hSk : S i = false := by simp [S]
          simp only [hSk, b2n_false, Nat.add_zero]
          unfold util; rw [hzi]; exact Nat.zero_le _
        · have hdk : d k = cliqueVal i assign pull k := by simp [d, updateProfile, cliqueProfile, hki]
          by_cases hkc : assign k = c
          · have hSk : S k = true := hallS k hki hkc
            have hzk : z k = none := (hS_zi k hSk).trans hzi
            rw [hSk, b2n_true, hdk]
            unfold util cliqueVal
            have hz'k : z' k = some c := by simp [z', hki, hkc]
            rw [hzk, hz'k]
            simp [hkc, b2n]
          · have hSk : S k = false := by simp [S, hkc]
            rw [hSk, b2n_false, Nat.add_zero, hdk]
            unfold util cliqueVal
            have hz'k : z' k = z k := by simp [z', hkc]
            rw [hz'k]
            cases hzk : z k with
            | none => exact Nat.le_refl 0
            | some ak =>
              apply Nat.add_le_add_left
              apply countFin_le; intro j hj
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
              have hz'j : z' j = some ak := by
                unfold z'
                by_cases hj' : j ≠ i ∧ assign j = c
                · have hkc' : assign j = assign k := by simpa [hj'.1] using hj.2
                  exact False.elim (hkc (hj'.2.symm.trans hkc').symm)
                · simp [hj', hj.1.2]
              exact ⟨⟨hj.1.1, hz'j⟩, hj.2⟩
      have hsum0 := sumFin_le hstep0
      rw [sumFin_add] at hsum0
      change SW d z + countFin n S ≤ SW d z' at hsum0
      omega
    | some b =>
      rcases exists_of_countFin_pos S hSpos with ⟨j0, hj0⟩
      have hbc : b ≠ c := by
        have h1 := hS_zi j0 hj0
        have h2 : z j0 ≠ some c := (by simpa [S] using hj0 : j0 ≠ i ∧ assign j0 = c ∧ z j0 ≠ some c).2.2
        intro h; subst h; exact h2 (h1.trans hzi)
      refine ⟨b, hbc, rfl, fun j hji hjc => (hS_zi j (hallS j hji hjc)).trans hzi⟩

-- Lemma 5.2a: For ANY clique C_a (even pulling!), no agent j ∈ C_a can be at a third activity
-- (neither some a nor z i), nor at none.
theorem clique_no_third_act {n m : Nat} (i : Fin n) (assign : Fin n → Fin m)
    (pull : Fin m → Bool) (d_i : Valuation n m) (a : Fin m) :
    let d := updateProfile (cliqueProfile i assign pull) i d_i
    let z := Mstar d
    ∀ j : Fin n, j ≠ i → assign j = a → z j = some a ∨ (z j = z i ∧ (z i).isSome = true) := by
  intro d z
  let R : Fin n → Bool := fun j =>
    decide (j ≠ i ∧ assign j = a ∧ z j ≠ some a ∧ ¬(z j = z i ∧ (z i).isSome = true))
  have hR0 : countFin n R = 0 := by
    apply Classical.byContradiction; intro hRne
    have hRpos : 0 < countFin n R := Nat.pos_of_ne_zero hRne
    let z' : Assign n m := fun j => if R j then some a else z j
    have hstep : ∀ k : Fin n, util (d k) k z + b2n (R k) ≤ util (d k) k z' := by
      intro k
      by_cases hki : k = i
      · subst k
        have hRi : R i = false := by simp [R]
        rw [hRi, b2n_false, Nat.add_zero]
        unfold util
        have hz'i : z' i = z i := by simp [z', hRi]
        rw [hz'i]
        cases hzi : z i with
        | none => exact Nat.le_refl 0
        | some b =>
          apply Nat.add_le_add_left
          apply countFin_le; intro j hj
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
          have hRj : R j = false := by simp [R, hj.1.2, hzi]
          exact ⟨⟨hj.1.1, by simp [z', hRj, hj.1.2]⟩, hj.2⟩
      · have hdk : d k = cliqueVal i assign pull k := by simp [d, updateProfile, cliqueProfile, hki]
        by_cases hRk : R k = true
        · have hRk' : k ≠ i ∧ assign k = a ∧ z k ≠ some a ∧ ¬(z k = z i ∧ (z i).isSome = true) :=
            of_decide_eq_true hRk
          rw [hRk, b2n_true, hdk]
          unfold util cliqueVal
          have hz'k : z' k = some a := by simp [z', hRk]
          rw [hz'k]
          simp only [hRk'.2.1, decide_true, b2n_true]
          cases hzk : z k with
          | none => dsimp only; omega
          | some ak =>
            dsimp only
            have haka : ak ≠ a := by intro h; subst h; exact hRk'.2.2.1 hzk
            have hp0 : decide (ak = a) = false := decide_eq_false haka
            rw [hp0, b2n_false, Nat.zero_add]
            have hcnt :
                countFin n (fun j => decide (j ≠ k ∧ z j = some ak) && (if j = i then pull a else decide (assign j = a))) ≤
                countFin n (fun j => decide (j ≠ k ∧ z' j = some a) && (if j = i then pull a else decide (assign j = a))) := by
              apply countFin_le; intro j hj
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
              have hji : j ≠ i := by
                intro h; subst j
                apply hRk'.2.2.2
                exact ⟨hzk.trans hj.1.2.symm, by rw [hj.1.2]; rfl⟩
              have hja : assign j = a := by simpa [hji] using hj.2
              have hRj : R j = true := by
                simp only [R, decide_eq_true_eq]
                refine ⟨hji, hja, ?_, ?_⟩
                · rw [hj.1.2]; intro h; exact haka (Option.some.inj h)
                · intro h; apply hRk'.2.2.2; exact ⟨hzk.trans (hj.1.2.symm.trans h.1), h.2⟩
              exact ⟨⟨hj.1.1, by simp [z', hRj]⟩, hj.2⟩
            omega
        · have hRkf : R k = false := Bool.eq_false_iff.mpr hRk
          rw [hRkf, b2n_false, Nat.add_zero, hdk]
          unfold util cliqueVal
          have hz'k : z' k = z k := by simp [z', hRkf]
          rw [hz'k]
          cases hzk : z k with
          | none => exact Nat.le_refl 0
          | some ak =>
            apply Nat.add_le_add_left
            apply countFin_le; intro j hj
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
            have hz'j : z' j = some ak := by
              unfold z'
              by_cases hRj : R j = true
              · have hRj' : j ≠ i ∧ assign j = a ∧ z j ≠ some a ∧ ¬(z j = z i ∧ (z i).isSome = true) :=
                  of_decide_eq_true hRj
                have hja : assign j = assign k := by simpa [hRj'.1] using hj.2
                have hka : assign k = a := hja.symm.trans hRj'.2.1
                -- Since R k = false, k ≠ i, assign k = a, z k = some ak:
                -- either ak = a (contradicting z j = some ak ≠ some a) or (z k = z i ∧ (z i).isSome) (contradicting R j)!
                by_cases haka : ak = a
                · subst haka; exact False.elim (hRj'.2.2.1 hj.1.2)
                · exfalso
                  apply hRj'.2.2.2
                  have hkz : z k = z i ∧ (z i).isSome = true := by
                    apply Classical.byContradiction; intro hnot
                    have : R k = true := by
                      simp only [R, decide_eq_true_eq]
                      exact ⟨hki, hka, by rw [hzk]; intro h; exact haka (Option.some.inj h), hnot⟩
                    rw [this] at hRkf; cases hRkf
                  exact ⟨hj.1.2.trans (hzk.symm.trans hkz.1), hkz.2⟩
              · simp [hRj, hj.1.2]
            exact ⟨⟨hj.1.1, hz'j⟩, hj.2⟩
    have hsum := sumFin_le hstep
    rw [sumFin_add] at hsum
    change SW d z + countFin n R ≤ SW d z' at hsum
    have hopt : SW d z' ≤ SW d z := Mstar_optimal d z'
    omega
  intro j hji hja
  have hRf := (countFin_eq_zero_iff R).mp hR0 j
  apply Classical.byContradiction; intro hnot
  have h1 : z j ≠ some a := fun h => hnot (Or.inl h)
  have h2 : ¬(z j = z i ∧ (z i).isSome = true) := fun h => hnot (Or.inr h)
  have : R j = true := decide_eq_true ⟨hji, hja, h1, h2⟩
  rw [this] at hRf; cases hRf

-- Lemma 5.2b: For a pulling clique C_a (pull a = true) when z i = some b (b ≠ a),
-- C_a cannot split between some a and some b!
theorem pulling_no_split {n m : Nat} (i : Fin n) (assign : Fin n → Fin m)
    (pull : Fin m → Bool) (d_i : Valuation n m) (a b : Fin m)
    (hpull : pull a = true) (hba : b ≠ a)
    (hzi : Mstar (updateProfile (cliqueProfile i assign pull) i d_i) i = some b) :
    let z := Mstar (updateProfile (cliqueProfile i assign pull) i d_i)
    (∀ j : Fin n, j ≠ i → assign j = a → z j = some a) ∨
    (∀ j : Fin n, j ≠ i → assign j = a → z j = some b) := by
  intro z
  let d := updateProfile (cliqueProfile i assign pull) i d_i
  have hzi' : z i = some b := hzi
  let A : Fin n → Bool := fun j => decide (j ≠ i ∧ assign j = a ∧ z j = some a)
  let B : Fin n → Bool := fun j => decide (j ≠ i ∧ assign j = a ∧ z j = some b)
  have hall : ∀ j : Fin n, j ≠ i → assign j = a → z j = some a ∨ z j = some b := by
    intro j hji hja
    rcases clique_no_third_act i assign pull d_i a j hji hja with h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (h.trans hzi)
  by_cases hA0 : countFin n A = 0
  · right; intro j hji hja
    rcases hall j hji hja with h | h
    · exfalso
      have hAf := (countFin_eq_zero_iff A).mp hA0 j
      have : A j = true := by simp [A, hji, hja, h]
      rw [this] at hAf; cases hAf
    · exact h
  · by_cases hB0 : countFin n B = 0
    · left; intro j hji hja
      rcases hall j hji hja with h | h
      · exact h
      · exfalso
        have hBf := (countFin_eq_zero_iff B).mp hB0 j
        have : B j = true := by simp [B, hji, hja, h]
        rw [this] at hBf; cases hBf
    · exfalso
      have hApos : 0 < countFin n A := Nat.pos_of_ne_zero hA0
      have hBpos : 0 < countFin n B := Nat.pos_of_ne_zero hB0
      -- Move all of A from some a to some b!
      let z' : Assign n m := fun j => if A j then some b else z j
      have hstep : ∀ k : Fin n,
          util (d k) k z + (if A k then countFin n B else 0) + (if B k then countFin n A else 0) ≤
          util (d k) k z' := by
        intro k
        by_cases hki : k = i
        · subst k
          have hAi : A i = false := by simp [A]
          have hBi : B i = false := by simp [B]
          simp only [hAi, hBi, Bool.false_eq_true, ite_false, Nat.add_zero]
          unfold util
          have hz'i : z' i = some b := by simp [z', hAi, hzi']
          rw [hzi', hz'i]
          apply Nat.add_le_add_left
          apply countFin_le; intro j hj
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
          have hAj : A j = false := by simp [A, hj.1.2, hba]
          exact ⟨⟨hj.1.1, by simp [z', hAj, hj.1.2]⟩, hj.2⟩
        · have hdk : d k = cliqueVal i assign pull k := by simp [d, updateProfile, cliqueProfile, hki]
          by_cases hAk : A k = true
          · have hAk' : k ≠ i ∧ assign k = a ∧ z k = some a := by simpa [A] using hAk
            have hBk : B k = false := by simp [B, hAk'.2.2, Ne.symm hba]
            simp only [hAk, hBk, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]
            rw [hdk]
            unfold util cliqueVal
            have hz'k : z' k = some b := by simp [z', hAk]
            rw [hAk'.2.2, hz'k]
            simp only [hAk'.2.1, decide_true, b2n_true]
            -- In z, k got 1 + (|A| - 1). In z', k gets 0 + 1 (from i!) + (|A| - 1) + |B|!
            -- Wait: let's split z' count into i, A\{k}, and B!
            have hle_z' :
                1 + countFin n (fun j => decide (j ≠ k ∧ z j = some a) && (if j = i then pull a else decide (assign j = a))) +
                countFin n B ≤
                countFin n (fun j => decide (j ≠ k ∧ z' j = some b) && (if j = i then pull a else decide (assign j = a))) := by
              have hsp_i := countFin_ite_ne_le
                (fun j => decide (j ≠ k ∧ z' j = some b) && (if j = i then pull a else decide (assign j = a))) i
                (by simp [Ne.symm hki, z', A, hzi', hpull])
              have hdisj :
                  countFin n (fun j => decide (j ≠ k ∧ z j = some a) && (if j = i then pull a else decide (assign j = a))) +
                  countFin n B ≤
                  countFin n (fun j => decide (j ≠ i) && (decide (j ≠ k ∧ z' j = some b) && (if j = i then pull a else decide (assign j = a)))) := by
                unfold countFin
                rw [← sumFin_add]
                apply sumFin_le; intro j
                by_cases hBj : B j = true
                · have hBj' : j ≠ i ∧ assign j = a ∧ z j = some b := by simpa [B] using hBj
                  have hjk : j ≠ k := by intro h; subst h; rw [hAk'.2.2] at hBj'; exact hba (Option.some.inj hBj'.2.2).symm
                  have hAj : A j = false := by simp [A, hBj'.2.2, hba]
                  have hz'j : z' j = some b := by simp [z', hAj, hBj'.2.2]
                  simp [hBj, hBj'.1, hBj'.2.1, hBj'.2.2, hjk, hz'j, hba, b2n]
                · have hBjf : B j = false := Bool.eq_false_iff.mpr hBj
                  simp only [hBjf, b2n_false, Nat.add_zero]
                  by_cases hj : (decide (j ≠ k ∧ z j = some a) && (if j = i then pull a else decide (assign j = a))) = true
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
                    have hji : j ≠ i := by intro h; subst j; rw [hzi'] at hj; exact hba (Option.some.inj hj.1.2)
                    have hja : assign j = a := by simpa [hji] using hj.2
                    have hAj : A j = true := by simp [A, hji, hja, hj.1.2]
                    have hz'j : z' j = some b := by simp [z', hAj]
                    simp [hji, hj.1.1, hj.1.2, hja, hz'j, b2n]
                  · have hjf : (decide (j ≠ k ∧ z j = some a) && (if j = i then pull a else decide (assign j = a))) = false :=
                      Bool.eq_false_iff.mpr hj
                    rw [hjf]; exact Nat.zero_le _
              omega
            omega
          · by_cases hBk : B k = true
            · have hBk' : k ≠ i ∧ assign k = a ∧ z k = some b := by simpa [B] using hBk
              have hAkf : A k = false := Bool.eq_false_iff.mpr hAk
              simp only [hAkf, hBk, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero]
              rw [hdk]
              unfold util cliqueVal
              have hz'k : z' k = some b := by simp [z', hAkf, hBk'.2.2]
              rw [hBk'.2.2, hz'k]
              simp only [hBk'.2.1]
              suffices countFin n (fun j => decide (j ≠ k ∧ z j = some b) && (if j = i then pull a else decide (assign j = a))) +
                       countFin n A ≤
                       countFin n (fun j => decide (j ≠ k ∧ z' j = some b) && (if j = i then pull a else decide (assign j = a))) by omega
              unfold countFin
              rw [← sumFin_add]
              apply sumFin_le; intro j
              by_cases hAj : A j = true
              · have hAj' : j ≠ i ∧ assign j = a ∧ z j = some a := by simpa [A] using hAj
                have hjk : j ≠ k := by intro h; subst h; rw [hBk'.2.2] at hAj'; exact hba (Option.some.inj hAj'.2.2)
                have hz'j : z' j = some b := by simp [z', hAj]
                simp [hAj, hAj'.1, hAj'.2.1, hAj'.2.2, hjk, hz'j, Ne.symm hba, b2n]
              · have hAjf : A j = false := Bool.eq_false_iff.mpr hAj
                simp only [hAjf, b2n_false, Nat.add_zero]
                by_cases hj : (decide (j ≠ k ∧ z j = some b) && (if j = i then pull a else decide (assign j = a))) = true
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
                  have hz'j : z' j = some b := by simp [z', hAjf, hj.1.2]
                  simp [hj.1.1, hj.1.2, hz'j, hj.2, b2n]
                · have hjf : (decide (j ≠ k ∧ z j = some b) && (if j = i then pull a else decide (assign j = a))) = false :=
                    Bool.eq_false_iff.mpr hj
                  rw [hjf]; exact Nat.zero_le _
            · have hAkf : A k = false := Bool.eq_false_iff.mpr hAk
              have hBkf : B k = false := Bool.eq_false_iff.mpr hBk
              simp only [hAkf, hBkf, Bool.false_eq_true, ite_false, Nat.add_zero]
              rw [hdk]
              unfold util cliqueVal
              have hz'k : z' k = z k := by simp [z', hAkf]
              rw [hz'k]
              cases hzk : z k with
              | none => exact Nat.le_refl 0
              | some ak =>
                apply Nat.add_le_add_left
                apply countFin_le; intro j hj
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
                have hAj : A j = false := by
                  apply Bool.eq_false_iff.mpr; intro hAjt
                  have hAj' : j ≠ i ∧ assign j = a ∧ z j = some a := by simpa [A] using hAjt
                  have hka : assign k = a := (by simpa [hAj'.1] using hj.2 : assign j = assign k).symm.trans hAj'.2.1
                  have haka : ak = a := Option.some.inj (hj.1.2.symm.trans hAj'.2.2)
                  have : A k = true := by simp [A, hki, hka, hzk, haka]
                  rw [this] at hAkf; cases hAkf
                exact ⟨⟨hj.1.1, by simp [z', hAj, hj.1.2]⟩, hj.2⟩
      have hsum := sumFin_le hstep
      rw [sumFin_add, sumFin_add, sumFin_sumFin_prod A B, sumFin_sumFin_prod B A] at hsum
      have hopt : SW d z' ≤ SW d z := Mstar_optimal d z'
      have hprod : 0 < countFin n A * countFin n B := Nat.mul_pos hApos hBpos
      change SW d z + countFin n A * countFin n B + countFin n B * countFin n A ≤ SW d z' at hsum
      omega

-- Lemma 5.3: Every non-pulling clique C_c (pull c = false) is 100% LOCKED at some c!
theorem nonpulling_clique_locked {n m : Nat} (i : Fin n) (assign : Fin n → Fin m)
    (pull : Fin m → Bool) (d_i : Valuation n m) (c : Fin m) (hnp : pull c = false) :
    let z := Mstar (updateProfile (cliqueProfile i assign pull) i d_i)
    ∀ j : Fin n, j ≠ i → assign j = c → z j = some c := by
  intro z
  let d := updateProfile (cliqueProfile i assign pull) i d_i
  rcases nonpulling_displaced_all_at_zi i assign pull d_i c hnp with hok | ⟨b, hbc, hzi, hallb⟩
  · exact hok
  · -- Suppose C_c is non-empty and all at some b ≠ c. Moving C_c back to some c keeps SW ≥ and strictly lowers doublePairs!
    intro j0 hj0i hj0c
    exfalso
    let z' : Assign n m := fun j => if j ≠ i ∧ assign j = c then some c else z j
    let S : Fin n → Bool := fun j => decide (j ≠ i ∧ assign j = c ∧ z j ≠ some c)
    let T : Fin n → Bool := fun j => decide (j ≠ i ∧ assign j = c ∧ z j = some c)
    have hzi' : z i = some b := hzi
    have hallb' : ∀ j : Fin n, j ≠ i → assign j = c → z j = some b := hallb
    have hsw_raw : SW d z + countFin n S + 2 * countFin n S * countFin n T ≤
                   SW d z' + countFin n (fun j => S j && decide (z j = z i)) :=
      nonpulling_restore_SW i assign pull d_i c hnp z
    have hleS : countFin n (fun j => S j && decide (z j = z i)) ≤ countFin n S :=
      countFin_le (fun j hj => by simp at hj; exact hj.1)
    have hsw_ge : SW d z ≤ SW d z' := by omega
    have hnone_c : ∀ k : Fin n, ¬(k ≠ i ∧ assign k = c) → z k ≠ some c := by
      intro k hnot
      by_cases hki : k = i
      · subst k; rw [hzi']; intro h; exact hbc (Option.some.inj h)
      · have hkc : assign k ≠ c := fun h => hnot ⟨hki, h⟩
        rcases clique_no_third_act i assign pull d_i (assign k) k hki rfl with h | ⟨h, _⟩
        · change z k = some (assign k) at h
          rw [h]; intro heq; exact hkc (Option.some.inj heq)
        · change z k = z i at h
          rw [h, hzi']; intro heq; exact hbc (Option.some.inj heq)
    -- Compute doublePairs drop: for every k ∈ C_c, k loses at least i (who is at b!);
    -- for i, i loses at least j0 (who is in C_c)! And nobody gains any pairs because c was empty!
    have hdp_lt : doublePairs z' < doublePairs z := by
      have hstep : ∀ k : Fin n,
          countFin n (fun j => decide (j ≠ k ∧ (z' k).isSome = true ∧ z' j = z' k)) +
          (if k = i then 1 else 0) ≤
          countFin n (fun j => decide (j ≠ k ∧ (z k).isSome = true ∧ z j = z k)) := by
        intro k
        by_cases hki : k = i
        · subst k
          simp only [ite_true]
          have hz'i : z' i = some b := by simp [z', hzi']
          have hsp := countFin_ite_ne_le
            (fun j => decide (j ≠ i ∧ (z i).isSome = true ∧ z j = z i)) j0
            (by simp [hj0i, hzi', hallb' j0 hj0i hj0c])
          have hle : countFin n (fun j => decide (j ≠ i ∧ (z' i).isSome = true ∧ z' j = z' i)) ≤
                     countFin n (fun j => decide (j ≠ j0) && decide (j ≠ i ∧ (z i).isSome = true ∧ z j = z i)) := by
            apply countFin_le; intro j hj
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
            have hnotCc : ¬(j ≠ i ∧ assign j = c) := by
              intro hc
              have hz'j : z' j = some c := by simp [z', hc.1, hc.2]
              rw [hz'j, hz'i] at hj; exact hbc (Option.some.inj hj.2.2).symm
            have hjj0 : j ≠ j0 := by intro h; subst h; exact hnotCc ⟨hj0i, hj0c⟩
            have hzj : z j = some b := by
              have : z' j = z j := by simp [z', hnotCc]
              rw [← this, hj.2.2, hz'i]
            exact ⟨hjj0, hj.1, by simp [hzi'], hzj.trans hzi'.symm⟩
          omega
        · simp only [hki, ite_false, Nat.add_zero]
          by_cases hkc : assign k = c
          · have hz'k : z' k = some c := by simp [z', hki, hkc]
            have hzk : z k = some b := hallb' k hki hkc
            apply countFin_le; intro j hj
            simp only [decide_eq_true_eq] at hj ⊢
            have hjCc : j ≠ i ∧ assign j = c := by
              apply Classical.byContradiction; intro hnot
              have : z' j = z j := by simp [z', hnot]
              rw [this, hz'k] at hj
              exact hnone_c j hnot hj.2.2
            exact ⟨hj.1, by simp [hzk], (hallb' j hjCc.1 hjCc.2).trans hzk.symm⟩
          · have hz'k : z' k = z k := by simp [z', hkc]
            apply countFin_le; intro j hj
            simp only [decide_eq_true_eq] at hj ⊢
            rw [hz'k] at hj
            have hnotCc : ¬(j ≠ i ∧ assign j = c) := by
              intro hc
              have hz'j : z' j = some c := by simp [z', hc.1, hc.2]
              rw [hz'j] at hj
              exact hnone_c k (fun h => hkc h.2) hj.2.2.symm
            have hz'j : z' j = z j := by simp [z', hnotCc]
            rw [hz'j] at hj
            exact hj
      have hsum := sumFin_le hstep
      rw [sumFin_add, sumFin_ite_eq] at hsum
      change doublePairs z' + 1 ≤ doublePairs z at hsum
      omega
    have hopt : SW d z' ≤ SW d z := Mstar_optimal d z'
    have hsw_eq : SW d z' = SW d z := by omega
    have hbet : better d z' (Mstar d) := Or.inr (Or.inl ⟨hsw_eq, hdp_lt⟩)
    exact Mstar_not_better d z' hbet

-- ============================================================================
-- Section 6: Capacity Assignment, Deviation Bounds, Condition 2, and Main Theorem
-- ============================================================================

def repAct {m : Nat} (a : Fin m) : Nat → List (Fin m)
  | 0 => []
  | k + 1 => a :: repAct a k

theorem length_repAct {m : Nat} (a : Fin m) (k : Nat) :
    (repAct a k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repAct, ih]

theorem count_repAct {m : Nat} (a b : Fin m) (k : Nat) :
    (repAct a k).countP (fun x => decide (x = b)) = if a = b then k else 0 := by
  induction k with
  | zero => simp [repAct]
  | succ k ih =>
    simp only [repAct, List.countP_cons, ih]
    by_cases h : a = b <;> simp [h]

theorem mem_repAct {m : Nat} {a x : Fin m} {k : Nat} (h : x ∈ repAct a k) : x = a := by
  induction k with
  | zero => simp [repAct] at h
  | succ k ih =>
    simp [repAct] at h
    rcases h with rfl | h'
    · rfl
    · exact ih h'

def buildSlots {m : Nat} (a_star : Fin m) (T : Fin m → Nat) : List (Fin m) :=
  repAct a_star (T a_star) ++
  ((List.finRange m).filter (fun b => decide (b ≠ a_star))).flatMap (fun b => repAct b (T b))

theorem length_flatMap_sum {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun x => (f x).length)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.length_append, ih]

theorem countP_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = (l.map (fun x => (f x).countP p)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.countP_append, ih]

theorem sum_map_filter_ite {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum = (l.map (fun x => if p x then f x else 0)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hpx : p x <;> simp [hpx, ih]

theorem length_buildSlots {m : Nat} (a_star : Fin m) (T : Fin m → Nat) :
    (buildSlots a_star T).length = sumFin m T := by
  unfold buildSlots sumFin
  rw [List.length_append, length_repAct, length_flatMap_sum]
  have h1 : (((List.finRange m).filter (fun b => decide (b ≠ a_star))).map
      (fun b => (repAct b (T b)).length)).sum =
      ((List.finRange m).map (fun b => if decide (b ≠ a_star) then T b else 0)).sum := by
    rw [sum_map_filter_ite]
    apply sum_map_congr; intro x _
    by_cases hx : x ≠ a_star <;> simp [hx, length_repAct]
  rw [h1]
  have hsplit := sumFin_split_bool (fun b : Fin m => decide (b = a_star)) T
  unfold sumFin at hsplit
  have heq1 : ((List.finRange m).map (fun b => if decide (b = a_star) = true then T b else 0)).sum = T a_star := by
    have := sumFin_ite_eq a_star (T a_star)
    unfold sumFin at this
    rw [← this]
    apply sum_map_congr; intro x _
    by_cases h : x = a_star
    · subst x; simp
    · simp [h]
  have heq2 : ((List.finRange m).map (fun b => if (!decide (b = a_star)) = true then T b else 0)).sum =
      ((List.finRange m).map (fun b => if decide (b ≠ a_star) = true then T b else 0)).sum := by
    apply sum_map_congr; intro x _
    by_cases h : x = a_star <;> simp [h]
  omega

theorem countP_buildSlots {m : Nat} (a_star b : Fin m) (T : Fin m → Nat) :
    (buildSlots a_star T).countP (fun x => decide (x = b)) = T b := by
  unfold buildSlots
  rw [List.countP_append, count_repAct, countP_flatMap]
  have h1 : (((List.finRange m).filter (fun x => decide (x ≠ a_star))).map
      (fun x => (repAct x (T x)).countP (fun y => decide (y = b)))).sum =
      ((List.finRange m).map (fun x => if decide (x ≠ a_star) then (if x = b then T x else 0) else 0)).sum := by
    rw [sum_map_filter_ite]
    apply sum_map_congr; intro x _
    by_cases h : x ≠ a_star <;> simp [h, count_repAct]
  rw [h1]
  by_cases hba : a_star = b
  · subst hba
    have h0 : ((List.finRange m).map (fun x => if decide (x ≠ a_star) then (if x = a_star then T x else 0) else 0)).sum = 0 := by
      have hz := sumFin_zero (n := m)
      unfold sumFin at hz
      calc ((List.finRange m).map (fun x => if decide (x ≠ a_star) then (if x = a_star then T x else 0) else 0)).sum
          = ((List.finRange m).map (fun _ => 0)).sum := by
            apply sum_map_congr; intro x _; by_cases h : x = a_star <;> simp [h]
        _ = 0 := hz
    rw [h0]; simp
  · have h2 : ((List.finRange m).map (fun x => if decide (x ≠ a_star) then (if x = b then T x else 0) else 0)).sum = T b := by
      have := sumFin_ite_eq b (T b)
      unfold sumFin at this
      rw [← this]
      apply sum_map_congr; intro x _
      by_cases hx : x = b
      · subst x; simp [Ne.symm hba]
      · by_cases hxa : x ≠ a_star <;> simp [hx, hxa]
    rw [h2]; simp [hba]

def lookupPair {n m : Nat} (pairs : List (Fin n × Fin m)) (default : Fin m) (j : Fin n) : Fin m :=
  match pairs.find? (fun p => decide (p.1 = j)) with
  | some p => p.2
  | none => default

theorem lookupPair_of_nodup {n m : Nat} (xs : List (Fin n)) (ys : List (Fin m)) (default : Fin m)
    (hnodup : xs.Nodup) (hlen : xs.length ≤ ys.length) :
    (∀ k (hk : k < xs.length),
      lookupPair (xs.zip ys) default (xs[k]'hk) = ys[k]'(Nat.lt_of_lt_of_le hk hlen)) ∧
    (∀ j : Fin n, j ∉ xs → lookupPair (xs.zip ys) default j = default) := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro k hk; cases hk
    · intro j _; rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hnodup' : x ∉ xs ∧ xs.Nodup := List.nodup_cons.mp hnodup
      have hlen' : xs.length ≤ ys.length := by simp at hlen; omega
      have ⟨ih1, ih2⟩ := ih ys hnodup'.2 hlen'
      constructor
      · intro k hk
        cases k with
        | zero => simp [lookupPair, List.zip_cons_cons]
        | succ k' =>
          have hk' : k' < xs.length := by simp at hk; omega
          have hne : xs[k']'hk' ≠ x := by
            intro heq
            exact hnodup'.1 (heq ▸ List.getElem_mem hk')
          have hne' : decide (x = xs[k']'hk') = false := by simp [Ne.symm hne]
          simp only [List.getElem_cons_succ, lookupPair, List.zip_cons_cons, List.find?_cons, hne']
          exact ih1 k' hk'
      · intro j hj
        have hj' : j ≠ x ∧ j ∉ xs := by simp at hj; exact hj
        have hne' : decide (x = j) = false := by simp [Ne.symm hj'.1]
        simp only [lookupPair, List.zip_cons_cons, List.find?_cons, hne']
        exact ih2 j hj'.2

theorem countFin_eq_countP_filter {n : Nat} (F : Fin n → Bool) (Q : Fin n → Bool) :
    countFin n (fun j => F j && Q j) = ((List.finRange n).filter F).countP Q := by
  unfold countFin sumFin
  have hgen : ∀ l : List (Fin n),
      (l.map (fun j => b2n (F j && Q j))).sum = (l.filter F).countP Q := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons]
      cases hFx : F x
      · simp only [Bool.false_and, b2n_false, Nat.zero_add, Bool.false_eq_true, ite_false, ih]
      · simp only [Bool.true_and, ite_true, List.countP_cons]
        cases hQx : Q x
        · simp only [b2n_false, Nat.zero_add, Bool.false_eq_true, ite_false, ih]; omega
        · simp only [b2n_true, ite_true, ih]; omega
  exact hgen (List.finRange n)

theorem countP_map_zip_le {n m : Nat} (xs : List (Fin n)) (ys : List (Fin m))
    (default : Fin m) (hnodup : xs.Nodup) (hlen : xs.length ≤ ys.length) (b : Fin m) :
    xs.countP (fun j => decide (lookupPair (xs.zip ys) default j = b)) ≤
    ys.countP (fun y => decide (y = b)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hnodup' : x ∉ xs ∧ xs.Nodup := List.nodup_cons.mp hnodup
      have hlen' : xs.length ≤ ys.length := by simp at hlen; omega
      have h0 : lookupPair ((x :: xs).zip (y :: ys)) default x = y := by
        simp [lookupPair, List.zip_cons_cons]
      have hrest : xs.countP (fun j => decide (lookupPair ((x :: xs).zip (y :: ys)) default j = b)) =
                   xs.countP (fun j => decide (lookupPair (xs.zip ys) default j = b)) := by
        apply List.countP_congr
        intro j hj
        have hjx : j ≠ x := fun h => hnodup'.1 (h ▸ hj)
        have hne : decide (x = j) = false := by simp [Ne.symm hjx]
        simp only [lookupPair, List.zip_cons_cons, List.find?_cons, hne]; exact Iff.rfl
      have hsub := ih ys hnodup'.2 hlen'
      simp only [List.countP_cons, h0, hrest]
      cases decide (y = b) <;> simp <;> omega

theorem nodup_filter_aux {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    cases hpx : p x
    · simp only [List.filter_cons, hpx]; exact ih hxs
    · simp only [List.filter_cons, hpx]
      exact List.nodup_cons.mpr ⟨fun hm => hx (List.mem_filter.mp hm).1, ih hxs⟩

theorem exists_cap_assign {n m : Nat} (a_star : Fin m) (T : Fin m → Nat)
    (F P : Fin n → Bool) (hcap : countFin n F ≤ sumFin m T) :
    ∃ assign : Fin n → Fin m,
      (∀ j : Fin n, F j = false → assign j = a_star) ∧
      (∀ b : Fin m, countFin n (fun j => F j && decide (assign j = b)) ≤ T b) ∧
      ((∀ j : Fin n, F j = true → assign j = a_star) ∨
        countFin n (fun j => F j && decide (assign j = a_star)) = T a_star) ∧
      ((∀ j : Fin n, F j = true → assign j ≠ a_star → P j = false) ∨
        countFin n (fun j => F j && P j && decide (assign j = a_star)) = T a_star) := by
  let xs1 := (List.finRange n).filter (fun j => F j && P j)
  let xs2 := (List.finRange n).filter (fun j => F j && !P j)
  let xs := xs1 ++ xs2
  let ys := buildSlots a_star T
  have hnodup_fr : (List.finRange n).Nodup := List.nodup_finRange n
  have hnodup1 : xs1.Nodup := nodup_filter_aux _ hnodup_fr
  have hnodup2 : xs2.Nodup := nodup_filter_aux _ hnodup_fr
  have hdisj : ∀ j, j ∈ xs1 → j ∉ xs2 := by
    intro j h1 h2
    simp [xs1, xs2] at h1 h2
    rw [h1.2] at h2; cases h2.2
  have hnodup : xs.Nodup := List.nodup_append.mpr ⟨hnodup1, hnodup2, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  have hmem_xs : ∀ j : Fin n, j ∈ xs ↔ F j = true := by
    intro j
    simp only [xs, xs1, xs2, List.mem_append, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true, Bool.not_eq_true']
    cases hPj : P j <;> simp
  have hlen_xs : xs.length = countFin n F := by
    rw [List.length_append]
    have h1 : xs1.length = countFin n (fun j => F j && P j) := by
      have := countFin_eq_countP_filter (fun j => F j && P j) (fun _ => true)
      simp only [Bool.and_true] at this
      rw [this, List.countP_true]
    have h2 : xs2.length = countFin n (fun j => F j && !P j) := by
      have := countFin_eq_countP_filter (fun j => F j && !P j) (fun _ => true)
      simp only [Bool.and_true] at this
      rw [this, List.countP_true]
    rw [h1, h2, countFin_split F P]
  have hlen_ys : ys.length = sumFin m T := length_buildSlots a_star T
  have hlen : xs.length ≤ ys.length := by omega
  let assign : Fin n → Fin m := lookupPair (xs.zip ys) a_star
  have ⟨hlook, hnotmem⟩ := lookupPair_of_nodup xs ys a_star hnodup hlen
  have hys_prefix : ∀ k (hk : k < ys.length), k < T a_star → ys[k]'hk = a_star := by
    intro k hk hlt
    have hk' : k < (repAct a_star (T a_star)).length := by rw [length_repAct]; exact hlt
    have heq : ys[k]'hk = (repAct a_star (T a_star))[k]'hk' := by
      unfold ys buildSlots
      exact List.getElem_append_left hk'
    rw [heq]
    exact mem_repAct (List.getElem_mem hk')
  have hcount_xs : ∀ Q : Fin n → Bool,
      xs.countP Q = countFin n (fun j => F j && Q j) := by
    intro Q
    rw [List.countP_append]
    have hc1 : xs1.countP Q = countFin n (fun j => F j && P j && Q j) := by
      rw [← countFin_eq_countP_filter (fun j => F j && P j) Q]
    have hc2 : xs2.countP Q = countFin n (fun j => F j && !P j && Q j) := by
      rw [← countFin_eq_countP_filter (fun j => F j && !P j) Q]
    rw [hc1, hc2]
    have hsp := countFin_split (fun j => F j && Q j) P
    rw [hsp]
    have e1 : countFin n (fun j => F j && P j && Q j) = countFin n (fun j => (F j && Q j) && P j) := by
      apply countFin_congr; intro j; cases F j <;> cases P j <;> cases Q j <;> rfl
    have e2 : countFin n (fun j => F j && !P j && Q j) = countFin n (fun j => (F j && Q j) && !P j) := by
      apply countFin_congr; intro j; cases F j <;> cases P j <;> cases Q j <;> rfl
    rw [e1, e2]
  refine ⟨assign, ?_, ?_, ?_, ?_⟩
  · intro j hFj
    apply hnotmem
    intro hmem
    have := (hmem_xs j).mp hmem
    rw [hFj] at this; cases this
  · intro b
    rw [← hcount_xs (fun j => decide (assign j = b))]
    have hle := countP_map_zip_le xs ys a_star hnodup hlen b
    rw [countP_buildSlots] at hle
    exact hle
  · by_cases hlt : xs.length ≤ T a_star
    · left
      intro j hFj
      have hmem : j ∈ xs := (hmem_xs j).mpr hFj
      obtain ⟨k, hk, hkj⟩ := List.getElem_of_mem hmem
      rw [← hkj]
      change lookupPair (xs.zip ys) a_star (xs[k]'hk) = a_star
      rw [hlook k hk]
      exact hys_prefix k (Nat.lt_of_lt_of_le hk hlen) (Nat.lt_of_lt_of_le hk hlt)
    · right
      have hge : T a_star ≤ xs.length := by omega
      have hle_T : countFin n (fun j => F j && decide (assign j = a_star)) ≤ T a_star := by
        rw [← hcount_xs (fun j => decide (assign j = a_star))]
        have := countP_map_zip_le xs ys a_star hnodup hlen a_star
        rw [countP_buildSlots] at this; exact this
      have hge_T : T a_star ≤ xs.countP (fun j => decide (assign j = a_star)) := by
        have htake : (xs.take (T a_star)).countP (fun j => decide (assign j = a_star)) ≤
                     xs.countP (fun j => decide (assign j = a_star)) := by
          have htd := congrArg (List.countP (fun j => decide (assign j = a_star))) (List.take_append_drop (T a_star) xs)
          rw [List.countP_append] at htd; omega
        have hall : ∀ x ∈ xs.take (T a_star), decide (assign x = a_star) = true := by
          intro x hx
          obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
          have hk_lt_T : k < T a_star := by
            have := List.length_take (i := T a_star) (l := xs); omega
          have hk_lt_xs : k < xs.length := Nat.lt_of_lt_of_le hk_lt_T hge
          have hkx' : xs[k]'hk_lt_xs = x := by
            rw [← hkx]; exact (List.getElem_take).symm
          have ha_eq : assign x = a_star := by
            rw [← hkx']
            change lookupPair (xs.zip ys) a_star (xs[k]'hk_lt_xs) = a_star
            rw [hlook k hk_lt_xs]
            exact hys_prefix k (Nat.lt_of_lt_of_le hk_lt_xs hlen) hk_lt_T
          simp [ha_eq]
        have hlen_take : (xs.take (T a_star)).length = T a_star := by
          rw [List.length_take]; omega
        have hcp_eq : (xs.take (T a_star)).countP (fun j => decide (assign j = a_star)) =
                      (xs.take (T a_star)).length :=
          List.countP_eq_length.mpr hall
        omega
      rw [hcount_xs] at hge_T
      omega
  · by_cases hlt : xs1.length ≤ T a_star
    · left
      intro j hFj hne
      cases hPj : P j
      · rfl
      · exfalso
        have hmem1 : j ∈ xs1 := by simp [xs1, hFj, hPj]
        obtain ⟨k, hk, hkj⟩ := List.getElem_of_mem hmem1
        have hk_xs : k < xs.length := by
          have : xs.length = xs1.length + xs2.length := List.length_append
          omega
        have hkx : xs[k]'hk_xs = j := by
          unfold xs; rw [List.getElem_append_left hk]; exact hkj
        have h1 : assign j = ys[k]'(Nat.lt_of_lt_of_le hk_xs hlen) := by
          rw [← hkx]; exact hlook k hk_xs
        have h2 : ys[k]'(Nat.lt_of_lt_of_le hk_xs hlen) = a_star :=
          hys_prefix k (Nat.lt_of_lt_of_le hk_xs hlen) (Nat.lt_of_lt_of_le hk hlt)
        exact hne (h1.trans h2)
    · right
      have hge : T a_star ≤ xs1.length := by omega
      have hle_T : countFin n (fun j => F j && P j && decide (assign j = a_star)) ≤ T a_star := by
        have h1 : countFin n (fun j => F j && P j && decide (assign j = a_star)) ≤
                  countFin n (fun j => F j && decide (assign j = a_star)) := by
          apply countFin_le; intro j hj; simp at hj ⊢; exact ⟨hj.1.1, hj.2⟩
        have h2 : countFin n (fun j => F j && decide (assign j = a_star)) ≤ T a_star := by
          rw [← hcount_xs (fun j => decide (assign j = a_star))]
          have := countP_map_zip_le xs ys a_star hnodup hlen a_star
          rw [countP_buildSlots] at this; exact this
        omega
      have hge_T : T a_star ≤ xs1.countP (fun j => decide (assign j = a_star)) := by
        have htake : (xs1.take (T a_star)).countP (fun j => decide (assign j = a_star)) ≤
                     xs1.countP (fun j => decide (assign j = a_star)) := by
          have htd := congrArg (List.countP (fun j => decide (assign j = a_star))) (List.take_append_drop (T a_star) xs1)
          rw [List.countP_append] at htd; omega
        have hall : ∀ x ∈ xs1.take (T a_star), decide (assign x = a_star) = true := by
          intro x hx
          obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
          have hk_lt_T : k < T a_star := by
            have := List.length_take (i := T a_star) (l := xs1); omega
          have hk_lt_xs1 : k < xs1.length := Nat.lt_of_lt_of_le hk_lt_T hge
          have hk_lt_xs : k < xs.length := by
            have : xs.length = xs1.length + xs2.length := List.length_append; omega
          have hkx1 : xs1[k]'hk_lt_xs1 = x := by
            rw [← hkx]; exact (List.getElem_take).symm
          have hkx' : xs[k]'hk_lt_xs = x := by
            unfold xs; rw [List.getElem_append_left hk_lt_xs1]; exact hkx1
          have ha_eq : assign x = a_star := by
            rw [← hkx']
            change lookupPair (xs.zip ys) a_star (xs[k]'hk_lt_xs) = a_star
            rw [hlook k hk_lt_xs]
            exact hys_prefix k (Nat.lt_of_lt_of_le hk_lt_xs hlen) hk_lt_T
          simp [ha_eq]
        have hlen_take : (xs1.take (T a_star)).length = T a_star := by
          rw [List.length_take]; omega
        have hcp_eq : (xs1.take (T a_star)).countP (fun j => decide (assign j = a_star)) =
                      (xs1.take (T a_star)).length :=
          List.countP_eq_length.mpr hall
        omega
      have hc1 : xs1.countP (fun j => decide (assign j = a_star)) =
                 countFin n (fun j => F j && P j && decide (assign j = a_star)) := by
        rw [← countFin_eq_countP_filter (fun j => F j && P j) (fun j => decide (assign j = a_star))]
      omega

theorem exists_best_act {m : Nat} (hm : 0 < m) (v_p d_p : Fin m → Bool) :
    ∃ a_star : Fin m,
      (∀ b : Fin m, b2n (v_p a_star) ≤ b2n (v_p b)) ∧
      (∀ b : Fin m, v_p b = v_p a_star → b2n (d_p b) ≤ b2n (d_p a_star)) ∧
      (∀ b : Fin m, v_p b = v_p a_star → d_p b = d_p a_star → a_star.val ≤ b.val) := by
  by_cases h0 : ∃ a : Fin m, v_p a = false
  · by_cases h01 : ∃ a : Fin m, v_p a = false ∧ d_p a = true
    · obtain ⟨a_star, ⟨hva, hda⟩, hmin⟩ := exists_min_fin (fun a => v_p a = false ∧ d_p a = true) h01
      refine ⟨a_star, ?_, ?_, ?_⟩
      · intro b; rw [hva]; simp [b2n]
      · intro b _; rw [hda]; exact b2n_le_one _
      · intro b hvb hdb
        exact Classical.byContradiction (fun h => hmin b (Nat.lt_of_not_ge h) ⟨hvb.trans hva, hdb.trans hda⟩)
    · obtain ⟨a_star, hva, hmin⟩ := exists_min_fin (fun a => v_p a = false) h0
      have hall_false : ∀ b : Fin m, v_p b = false → d_p b = false := by
        intro b hvb
        cases hdb : d_p b
        · rfl
        · exfalso; exact h01 ⟨b, hvb, hdb⟩
      refine ⟨a_star, ?_, ?_, ?_⟩
      · intro b; rw [hva]; simp [b2n]
      · intro b hvb
        rw [hall_false b (hvb.trans hva), hall_false a_star hva]; exact Nat.le_refl _
      · intro b hvb _
        exact Classical.byContradiction (fun h => hmin b (Nat.lt_of_not_ge h) (hvb.trans hva))
  · have hall_true : ∀ b : Fin m, v_p b = true := by
      intro b; cases hvb : v_p b
      · exfalso; exact h0 ⟨b, hvb⟩
      · rfl
    by_cases h11 : ∃ a : Fin m, d_p a = true
    · obtain ⟨a_star, hda, hmin⟩ := exists_min_fin (fun a => d_p a = true) h11
      refine ⟨a_star, ?_, ?_, ?_⟩
      · intro b; rw [hall_true a_star, hall_true b]; exact Nat.le_refl _
      · intro b _; rw [hda]; exact b2n_le_one _
      · intro b _ hdb
        exact Classical.byContradiction (fun h => hmin b (Nat.lt_of_not_ge h) (hdb.trans hda))
    · have hall_dfalse : ∀ b : Fin m, d_p b = false := by
        intro b; cases hdb : d_p b
        · rfl
        · exfalso; exact h11 ⟨b, hdb⟩
      refine ⟨⟨0, hm⟩, ?_, ?_, ?_⟩
      · intro b; rw [hall_true ⟨0, hm⟩, hall_true b]; exact Nat.le_refl _
      · intro b _; rw [hall_dfalse b, hall_dfalse ⟨0, hm⟩]; exact Nat.le_refl _
      · intro b _ _; exact Nat.zero_le _

theorem deviation1_SW {n m : Nat} (i : Fin n) (assign : Fin n → Fin m) (d_i : Valuation n m)
    (a_star b : Fin m) (hba : b ≠ a_star)
    (z : Assign n m) (hzi : z i = some b)
    (hCa : ∀ j : Fin n, j ≠ i → assign j = a_star → z j = some a_star)
    (hother : ∀ j : Fin n, j ≠ i → assign j ≠ a_star → z j = some (assign j)) :
    let d := updateProfile (cliqueProfile i assign (fun c => decide (c = a_star))) i d_i
    let z1 := moveOne z i (some a_star)
    SW d z + cliqueSize i assign a_star + b2n (d_i.p a_star) +
      countFin n (fun j => decide (j ≠ i ∧ assign j = a_star) && d_i.w j) =
    SW d z1 + b2n (d_i.p b) +
      countFin n (fun j => decide (j ≠ i ∧ assign j = b) && d_i.w j) := by
  intro d z1
  have hz_at_a : ∀ j : Fin n, j ≠ i → (z j = some a_star ↔ assign j = a_star) := by
    intro j hji
    constructor
    · intro hzj
      by_cases hja : assign j = a_star
      · exact hja
      · rw [hother j hji hja] at hzj
        exact absurd (Option.some.inj hzj) hja
    · exact hCa j hji
  have hz_at_b : ∀ j : Fin n, j ≠ i → (z j = some b ↔ assign j = b) := by
    intro j hji
    constructor
    · intro hzj
      by_cases hja : assign j = a_star
      · rw [hCa j hji hja] at hzj
        exact absurd (Option.some.inj hzj).symm hba
      · rw [hother j hji hja] at hzj
        exact Option.some.inj hzj
    · intro hjb
      have hja : assign j ≠ a_star := by rw [hjb]; exact hba
      rw [hother j hji hja, hjb]
  have hstep : ∀ k : Fin n,
      util (d k) k z +
      (if k ≠ i ∧ assign k = a_star then 1 else 0) +
      (if k = i then b2n (d_i.p a_star) + countFin n (fun j => decide (j ≠ i ∧ assign j = a_star) && d_i.w j) else 0) =
      util (d k) k z1 +
      (if k = i then b2n (d_i.p b) + countFin n (fun j => decide (j ≠ i ∧ assign j = b) && d_i.w j) else 0) := by
    intro k
    by_cases hki : k = i
    · subst k
      have hnot : ¬(i ≠ i ∧ assign i = a_star) := fun h => h.1 rfl
      simp only [hnot, ite_false, ite_true, Nat.add_zero]
      have hdi : d i = d_i := by simp [d, updateProfile]
      have hz1i : z1 i = some a_star := by simp [z1, moveOne]
      have hu_z : util (d i) i z = b2n (d_i.p b) + countFin n (fun j => decide (j ≠ i ∧ assign j = b) && d_i.w j) := by
        unfold util; rw [hdi, hzi]; dsimp only
        congr 1; apply countFin_congr; intro j
        by_cases hji : j = i
        · simp [hji]
        · simp [hji, hz_at_b j hji]
      have hu_z1 : util (d i) i z1 = b2n (d_i.p a_star) + countFin n (fun j => decide (j ≠ i ∧ assign j = a_star) && d_i.w j) := by
        unfold util; rw [hdi, hz1i]; dsimp only
        congr 1; apply countFin_congr; intro j
        by_cases hji : j = i
        · simp [hji]
        · have hz1j : z1 j = z j := by simp [z1, moveOne, hji]
          simp [hji, hz1j, hz_at_a j hji]
      rw [hu_z, hu_z1]; omega
    · simp only [hki, ite_false, Nat.add_zero]
      have hdk : d k = cliqueVal i assign (fun c => decide (c = a_star)) k := by
        simp [d, updateProfile, cliqueProfile, hki]
      have hz1k : z1 k = z k := by simp [z1, moveOne, hki]
      by_cases hka : assign k = a_star
      · have hite : (if k ≠ i ∧ assign k = a_star then 1 else 0) = 1 := by simp [hki, hka]
        rw [hite]
        have hzk : z k = some a_star := hCa k hki hka
        unfold util; rw [hdk, hz1k, hzk]; dsimp only
        have hdiff : ∀ j : Fin n,
            b2n (decide (j ≠ k ∧ z j = some a_star) && (cliqueVal i assign (fun c => decide (c = a_star)) k).w j) +
            (if j = i then 1 else 0) =
            b2n (decide (j ≠ k ∧ z1 j = some a_star) && (cliqueVal i assign (fun c => decide (c = a_star)) k).w j) := by
          intro j
          by_cases hji : j = i
          · subst j
            have hik : i ≠ k := fun h => hki h.symm
            simp [hik, hzi, hba, z1, moveOne, cliqueVal, hka, b2n]
          · have hz1j : z1 j = z j := by simp [z1, moveOne, hji]
            simp [hji, hz1j]
        have hsum := sumFin_congr hdiff
        rw [sumFin_add, sumFin_ite_eq] at hsum
        unfold countFin; dsimp only at hsum ⊢
        omega
      · have hite : (if k ≠ i ∧ assign k = a_star then 1 else 0) = 0 := by simp [hka]
        rw [hite, Nat.add_zero]
        have hzk : z k = some (assign k) := hother k hki hka
        unfold util; rw [hdk, hz1k, hzk]; dsimp only
        congr 1; apply countFin_congr; intro j
        by_cases hji : j = i
        · subst j; simp [cliqueVal, hka]
        · have hz1j : z1 j = z j := by simp [z1, moveOne, hji]
          simp [hz1j]
  have hsum := sumFin_congr hstep
  simp only [sumFin_add, sumFin_ite_eq] at hsum
  have hcs : sumFin n (fun k => if k ≠ i ∧ assign k = a_star then 1 else 0) = cliqueSize i assign a_star := by
    unfold cliqueSize countFin
    apply sumFin_congr; intro k
    by_cases h : k ≠ i ∧ assign k = a_star <;> simp [h, b2n]
  rw [hcs] at hsum
  unfold SW
  omega

theorem deviation2_SW {n m : Nat} (i : Fin n) (assign : Fin n → Fin m) (d_i : Valuation n m)
    (a_star b : Fin m) (hba : b ≠ a_star)
    (z : Assign n m) (hzi : z i = some b)
    (hCa : ∀ j : Fin n, j ≠ i → assign j = a_star → z j = some b)
    (hother : ∀ j : Fin n, j ≠ i → assign j ≠ a_star → z j = some (assign j)) :
    let d := updateProfile (cliqueProfile i assign (fun c => decide (c = a_star))) i d_i
    let z2 : Assign n m := fun j => if j = i ∨ assign j = a_star then some a_star else z j
    SW d z + cliqueSize i assign a_star + b2n (d_i.p a_star) =
    SW d z2 + b2n (d_i.p b) +
      countFin n (fun j => decide (j ≠ i ∧ assign j = b) && d_i.w j) := by
  intro d z2
  have hstep : ∀ k : Fin n,
      util (d k) k z +
      (if k ≠ i ∧ assign k = a_star then 1 else 0) +
      (if k = i then b2n (d_i.p a_star) else 0) =
      util (d k) k z2 +
      (if k = i then b2n (d_i.p b) + countFin n (fun j => decide (j ≠ i ∧ assign j = b) && d_i.w j) else 0) := by
    intro k
    by_cases hki : k = i
    · subst k
      have hnot : ¬(i ≠ i ∧ assign i = a_star) := fun h => h.1 rfl
      simp only [hnot, ite_false, ite_true, Nat.add_zero]
      have hdi : d i = d_i := by simp [d, updateProfile]
      have hz2i : z2 i = some a_star := by simp [z2]
      have hz_at_b : ∀ j : Fin n, j ≠ i → (z j = some b ↔ assign j = a_star ∨ assign j = b) := by
        intro j hji
        constructor
        · intro hzj
          by_cases hja : assign j = a_star
          · exact Or.inl hja
          · rw [hother j hji hja] at hzj
            exact Or.inr (Option.some.inj hzj)
        · intro h
          rcases h with hja | hjb
          · exact hCa j hji hja
          · have hja : assign j ≠ a_star := by rw [hjb]; exact hba
            rw [hother j hji hja, hjb]
      have hz2_at_a : ∀ j : Fin n, j ≠ i → (z2 j = some a_star ↔ assign j = a_star) := by
        intro j hji
        constructor
        · intro hz2j
          by_cases hja : assign j = a_star
          · exact hja
          · have : z2 j = z j := by simp [z2, hji, hja]
            rw [this, hother j hji hja] at hz2j
            exact absurd (Option.some.inj hz2j) hja
        · intro hja; simp [z2, hja]
      have hsplit_i : countFin n (fun j => decide (j ≠ i ∧ z j = some b) && d_i.w j) =
          countFin n (fun j => decide (j ≠ i ∧ assign j = a_star) && d_i.w j) +
          countFin n (fun j => decide (j ≠ i ∧ assign j = b) && d_i.w j) := by
        rw [countFin_split (fun j => decide (j ≠ i ∧ z j = some b) && d_i.w j) (fun j => decide (assign j = a_star))]
        congr 1
        · apply countFin_congr; intro j
          by_cases hji : j = i
          · simp [hji]
          · by_cases hja : assign j = a_star
            · simp [hji, hja, hCa j hji hja]
            · simp [hji, hja]
        · apply countFin_congr; intro j
          by_cases hji : j = i
          · simp [hji]
          · by_cases hja : assign j = a_star
            · simp [hji, hja, Ne.symm hba]
            · simp [hji, hja, hz_at_b j hji]
      have hu_z2 : countFin n (fun j => decide (j ≠ i ∧ z2 j = some a_star) && d_i.w j) =
          countFin n (fun j => decide (j ≠ i ∧ assign j = a_star) && d_i.w j) := by
        apply countFin_congr; intro j
        by_cases hji : j = i
        · simp [hji]
        · simp [hji, hz2_at_a j hji]
      unfold util; rw [hdi, hzi, hz2i]; dsimp only
      rw [hsplit_i, hu_z2]; omega
    · simp only [hki, ite_false, Nat.add_zero]
      have hdk : d k = cliqueVal i assign (fun c => decide (c = a_star)) k := by
        simp [d, updateProfile, cliqueProfile, hki]
      by_cases hka : assign k = a_star
      · have hite : (if k ≠ i ∧ assign k = a_star then 1 else 0) = 1 := by simp [hki, hka]
        rw [hite]
        have hzk : z k = some b := hCa k hki hka
        have hz2k : z2 k = some a_star := by simp [z2, hka]
        unfold util; rw [hdk, hzk, hz2k]; dsimp only
        have hp_z : (cliqueVal i assign (fun c => decide (c = a_star)) k).p b = false := by
          simp [cliqueVal, hka, hba]
        have hp_z2 : (cliqueVal i assign (fun c => decide (c = a_star)) k).p a_star = true := by
          simp [cliqueVal, hka]
        rw [hp_z, hp_z2, b2n_false, b2n_true]
        have hcf : countFin n (fun j => decide (j ≠ k ∧ z j = some b) && (cliqueVal i assign (fun c => decide (c = a_star)) k).w j) =
            countFin n (fun j => decide (j ≠ k ∧ z2 j = some a_star) && (cliqueVal i assign (fun c => decide (c = a_star)) k).w j) := by
          apply countFin_congr; intro j
          by_cases hji : j = i
          · subst j; simp [hzi, z2, cliqueVal, hka]
          · by_cases hja : assign j = a_star
            · simp [hCa j hji hja, z2, hja, cliqueVal, hka]
            · simp [cliqueVal, hji, hka, hja]
        rw [hcf]; omega
      · have hite : (if k ≠ i ∧ assign k = a_star then 1 else 0) = 0 := by simp [hka]
        rw [hite, Nat.add_zero]
        have hzk : z k = some (assign k) := hother k hki hka
        have hz2k : z2 k = some (assign k) := by simp [z2, hki, hka, hzk]
        unfold util; rw [hdk, hzk, hz2k]; dsimp only
        congr 1; apply countFin_congr; intro j
        by_cases hji : j = i
        · subst j; simp [cliqueVal, hka]
        · by_cases hja : assign j = a_star
          · have hneq : assign j ≠ assign k := by rw [hja]; exact fun h => hka h.symm
            simp [cliqueVal, hji, hneq]
          · have hz2j : z2 j = z j := by simp [z2, hji, hja]
            simp [hz2j]
  have hsum := sumFin_congr hstep
  simp only [sumFin_add, sumFin_ite_eq] at hsum
  have hcs : sumFin n (fun k => if k ≠ i ∧ assign k = a_star then 1 else 0) = cliqueSize i assign a_star := by
    unfold cliqueSize countFin
    apply sumFin_congr; intro k
    by_cases h : k ≠ i ∧ assign k = a_star <;> simp [h, b2n]
  rw [hcs] at hsum
  unfold SW
  omega

theorem deviation2_doublePairs_lt {n m : Nat} (i : Fin n) (assign : Fin n → Fin m)
    (a_star b : Fin m) (hba : b ≠ a_star)
    (z : Assign n m) (hzi : z i = some b)
    (hCa : ∀ j : Fin n, j ≠ i → assign j = a_star → z j = some b)
    (hother : ∀ j : Fin n, j ≠ i → assign j ≠ a_star → z j = some (assign j))
    (j0 : Fin n) (hj0i : j0 ≠ i) (hj0b : assign j0 = b) :
    let z2 : Assign n m := fun j => if j = i ∨ assign j = a_star then some a_star else z j
    doublePairs z2 < doublePairs z := by
  intro z2
  have hstep : ∀ k : Fin n,
      countFin n (fun j => decide (j ≠ k ∧ (z2 k).isSome = true ∧ z2 j = z2 k)) +
      (if k = i then 1 else 0) ≤
      countFin n (fun j => decide (j ≠ k ∧ (z k).isSome = true ∧ z j = z k)) := by
    intro k
    by_cases hki : k = i
    · subst k
      simp only [ite_true]
      have hz2i : z2 i = some a_star := by simp [z2]
      have hzj0 : z j0 = some b := by
        have hja : assign j0 ≠ a_star := by rw [hj0b]; exact hba
        rw [hother j0 hj0i hja, hj0b]
      have hsp := countFin_ite_ne_le
        (fun j => decide (j ≠ i ∧ (z i).isSome = true ∧ z j = z i)) j0
        (by simp [hj0i, hzi, hzj0])
      have hle : countFin n (fun j => decide (j ≠ i ∧ (z2 i).isSome = true ∧ z2 j = z2 i)) ≤
                 countFin n (fun j => decide (j ≠ j0) && decide (j ≠ i ∧ (z i).isSome = true ∧ z j = z i)) := by
        apply countFin_le; intro j hj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
        have hja : assign j = a_star := by
          apply Classical.byContradiction; intro hna
          have : z2 j = z j := by simp [z2, hj.1, hna]
          rw [this, hother j hj.1 hna, hz2i] at hj
          exact hna (Option.some.inj hj.2.2)
        have hjj0 : j ≠ j0 := by intro h; subst h; rw [hj0b] at hja; exact hba hja
        exact ⟨hjj0, hj.1, by simp [hzi], (hCa j hj.1 hja).trans hzi.symm⟩
      omega
    · simp only [hki, ite_false, Nat.add_zero]
      by_cases hka : assign k = a_star
      · have hz2k : z2 k = some a_star := by simp [z2, hka]
        have hzk : z k = some b := hCa k hki hka
        apply countFin_le; intro j hj
        simp only [decide_eq_true_eq] at hj ⊢
        have hcond : j = i ∨ assign j = a_star := by
          apply Classical.byContradiction; intro hnot
          have hji : j ≠ i := fun h => hnot (Or.inl h)
          have hja : assign j ≠ a_star := fun h => hnot (Or.inr h)
          have : z2 j = z j := by simp [z2, hji, hja]
          rw [this, hother j hji hja, hz2k] at hj
          exact hja (Option.some.inj hj.2.2)
        have hzj : z j = some b := by
          rcases hcond with rfl | hja
          · exact hzi
          · by_cases hji : j = i
            · subst hji; exact hzi
            · exact hCa j hji hja
        exact ⟨hj.1, by simp [hzk], hzj.trans hzk.symm⟩
      · have hzk : z k = some (assign k) := hother k hki hka
        have hz2k : z2 k = some (assign k) := by simp [z2, hki, hka, hzk]
        apply countFin_le; intro j hj
        simp only [decide_eq_true_eq] at hj ⊢
        have hnot : ¬(j = i ∨ assign j = a_star) := by
          intro hc
          have : z2 j = some a_star := by simp [z2, hc]
          rw [this, hz2k] at hj
          exact hka (Option.some.inj hj.2.2).symm
        have : z2 j = z j := by simp [z2, hnot]
        rw [this, hz2k, ← hzk] at hj
        exact hj
  have hsum := sumFin_le hstep
  rw [sumFin_add, sumFin_ite_eq] at hsum
  change doublePairs z2 + 1 ≤ doublePairs z at hsum
  omega

theorem lexLt_moveOne_lt {n m : Nat} (z : Assign n m) (i : Fin n) (a_star b : Fin m)
    (hzi : z i = some b) (hlt : a_star.val < b.val) :
    lexLt (moveOne z i (some a_star)) z := by
  refine ⟨i, ?_, ?_⟩
  · intro j hj
    have hne : j ≠ i := fun h => Nat.ne_of_lt hj (congrArg Fin.val h)
    simp [moveOne, hne]
  · simp [moveOne, hzi, actRank, hlt]

-- Main Condition 2 Theorem for Mstar
theorem Mstar_nom_cond2 {n m : Nat} (hm : 0 < m)
    (i : Fin n) (v_t d_i : Valuation n m) (d_minus : Profile n m) :
    ∃ d_minus' : Profile n m,
      util v_t i (Mstar (updateProfile d_minus' i d_i)) ≤
      util v_t i (Mstar (updateProfile d_minus i v_t)) := by
  let d := updateProfile d_minus i v_t
  let z := Mstar d
  let u_star := util v_t i z
  have hdi_d : d i = v_t := by simp [d, updateProfile]
  have hopt_d : ∀ w, SW d w ≤ SW d z := fun w => Mstar_optimal d w
  cases hzi : z i with
  | none =>
    have ⟨hp, hw⟩ := void_implies_zero_val hm d i z hopt_d hzi
    rw [hdi_d] at hp hw
    refine ⟨d_minus, ?_⟩
    have h0 : util v_t i (Mstar (updateProfile d_minus i d_i)) = 0 := by
      unfold util
      cases Mstar (updateProfile d_minus i d_i) i with
      | none => rfl
      | some a =>
        dsimp only
        rw [hp a, b2n_false, Nat.zero_add]
        rw [countFin_eq_zero_iff]
        intro j
        by_cases hji : j = i
        · simp [hji]
        · simp [hji, hw j hji]
    rw [h0]; exact Nat.zero_le _
  | some a0 =>
    let e := countEnemies v_t i
    let f := countAllFriends v_t i
    by_cases he0 : e = 0
    · have hall_fr : ∀ j : Fin n, j ≠ i → v_t.w j = true := by
        intro j hji
        cases hwj : v_t.w j
        · exfalso
          have hpos : 0 < e := countFin_pos_of_exists _ j (by simp [hji, hwj])
          omega
        · rfl
      have hall_some : ∀ j : Fin n, j ≠ i → (z j).isSome = true := by
        intro j hji
        exact friend_not_void d i a0 z hopt_d hzi j hji (by rw [hdi_d]; exact hall_fr j hji)
      let assign : Fin n → Fin m := fun j => (z j).getD a0
      let pull : Fin m → Bool := fun _ => false
      refine ⟨cliqueProfile i assign pull, ?_⟩
      let d' := updateProfile (cliqueProfile i assign pull) i d_i
      let z' := Mstar d'
      cases hz'i : z' i with
      | none =>
        change util v_t i z' ≤ u_star
        unfold util; rw [hz'i]; exact Nat.zero_le _
      | some b =>
        have hlock : ∀ j : Fin n, j ≠ i → z' j = some (assign j) := by
          intro j hji
          exact nonpulling_clique_locked i assign pull d_i (assign j) rfl j hji rfl
        have hcf_eq : countFin n (fun j => decide (j ≠ i ∧ z' j = some b) && v_t.w j) =
                      countFriends v_t z i b := by
          unfold countFriends
          apply countFin_congr; intro j
          by_cases hji : j = i
          · simp [hji]
          · rw [hlock j hji]
            have hs := hall_some j hji
            cases hzj : z j with
            | none => rw [hzj] at hs; cases hs
            | some c => simp [assign, hzj, hji]
        have hu' : util v_t i z' = b2n (v_t.p b) + countFriends v_t z i b := by
          unfold util; rw [hz'i]; dsimp only; rw [hcf_eq]
        change util v_t i z' ≤ u_star
        rw [hu']
        by_cases hba0 : b = a0
        · subst hba0
          unfold u_star util countFriends; rw [hzi]; exact Nat.le_refl _
        · have hcm := coalition_merge_bound d i a0 b z hopt_d hzi hba0
          rw [hdi_d] at hcm
          change b2n (v_t.p b) + countFriends v_t z i b ≤ u_star + e at hcm
          omega
    · have he_pos : 1 ≤ e := by omega
      by_cases hf0u : f = 0 ∧ 1 ≤ u_star
      · refine ⟨d_minus, ?_⟩
        have hno_fr : ∀ j : Fin n, j ≠ i → v_t.w j = false := by
          intro j hji
          cases hwj : v_t.w j
          · rfl
          · exfalso
            have hpos : 0 < f := countFin_pos_of_exists _ j (by simp [hji, hwj])
            omega
        have hle1 : util v_t i (Mstar (updateProfile d_minus i d_i)) ≤ 1 := by
          unfold util
          cases Mstar (updateProfile d_minus i d_i) i with
          | none => exact Nat.zero_le _
          | some b =>
            dsimp only
            have hc0 : countFin n (fun j => decide (j ≠ i ∧ Mstar (updateProfile d_minus i d_i) j = some b) && v_t.w j) = 0 := by
              rw [countFin_eq_zero_iff]; intro j
              by_cases hji : j = i
              · simp [hji]
              · simp [hji, hno_fr j hji]
            rw [hc0, Nat.add_zero]; exact b2n_le_one _
        change util v_t i (Mstar (updateProfile d_minus i d_i)) ≤ u_star
        omega
      · obtain ⟨a_star, hmin_vp, hmax_dp, hmin_idx⟩ := exists_best_act hm v_t.p d_i.p
        let T : Fin m → Nat := fun b =>
          if b = a_star then u_star - b2n (v_t.p a_star)
          else if v_t.p b = false then u_star + e
          else if u_star = 0 then e - 2
          else u_star + e - 1
        have hga0 : b2n (v_t.p a0) + countFriends v_t z i a0 = u_star := by
          unfold u_star util countFriends; rw [hzi]
        have hf_sum : f = sumFin m (fun b => countFriends v_t z i b) := by
          unfold f countAllFriends countFriends
          have hpart := sumFin_fin_partition z (fun j => decide (j ≠ i) && v_t.w j) (by
            intro j hj
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
            exact friend_not_void d i a0 z hopt_d hzi j hj.1 (by rw [hdi_d]; exact hj.2))
          rw [← hpart]
          apply sumFin_congr; intro b
          apply countFin_congr; intro j
          by_cases hji : j = i
          · simp [hji]
          · cases v_t.w j <;> cases z j <;> simp [hji]
        have hg_le_T_other : ∀ b : Fin m, b ≠ a0 → b ≠ a_star → countFriends v_t z i b ≤ T b := by
          intro b hba0 hbas
          have hcm := coalition_merge_bound d i a0 b z hopt_d hzi hba0
          rw [hdi_d] at hcm
          change b2n (v_t.p b) + countFriends v_t z i b ≤ u_star + e at hcm
          simp only [T, hbas, ite_false]
          cases hpb : v_t.p b
          · simp [hpb, b2n] at hcm ⊢; omega
          · simp only [Bool.true_eq_false, ite_false]
            by_cases hu0 : u_star = 0
            · simp only [hu0, ite_true]
              have hzs := zero_util_strict_bound d i a0 b hzi (by rw [hdi_d]; exact hu0) (by rw [hdi_d]; exact hpb)
              rw [hdi_d] at hzs
              change countFriends v_t z i b + 2 ≤ e at hzs
              omega
            · simp only [hu0, ite_false]
              simp [hpb, b2n] at hcm; omega
        have hf_le_sumT : f ≤ sumFin m T := by
          rw [hf_sum]
          by_cases ha0s : a0 = a_star
          · subst ha0s
            apply sumFin_le; intro b
            by_cases hba : b = a0
            · subst b; simp only [T, ite_true]; omega
            · exact hg_le_T_other b hba hba
          · have hpair : countFriends v_t z i a0 + countFriends v_t z i a_star ≤ T a0 + T a_star := by
              have hcm := coalition_merge_bound d i a0 a_star z hopt_d hzi (Ne.symm ha0s)
              rw [hdi_d] at hcm
              change b2n (v_t.p a_star) + countFriends v_t z i a_star ≤ u_star + e at hcm
              have hvp_le : b2n (v_t.p a_star) ≤ b2n (v_t.p a0) := hmin_vp a0
              have hTa0 : T a0 = if v_t.p a0 = false then u_star + e else if u_star = 0 then e - 2 else u_star + e - 1 := by
                simp [T, ha0s]
              have hTas : T a_star = u_star - b2n (v_t.p a_star) := by simp [T]
              rw [hTa0, hTas]
              cases hpa0 : v_t.p a0 <;> cases hpas : v_t.p a_star
              · simp [hpa0, hpas, b2n] at hga0 hcm ⊢; omega
              · simp [hpa0, hpas, b2n] at hvp_le
              · simp [hpa0, hpas, b2n] at hga0 hcm ⊢
                have hu_pos : u_star ≠ 0 := by omega
                simp [hu_pos]; omega
              · simp [hpa0, hpas, b2n] at hga0 hcm ⊢
                have hu_pos : u_star ≠ 0 := by omega
                simp [hu_pos]; omega
            have hsplit_two : ∀ g : Fin m → Nat,
                sumFin m g = g a0 + g a_star +
                  sumFin m (fun b => if b ≠ a0 ∧ b ≠ a_star then g b else 0) := by
              intro g
              have h1 := sumFin_split_bool (fun b : Fin m => decide (b = a0)) g
              have h2 := sumFin_split_bool (fun b : Fin m => decide (b = a_star))
                (fun b => if (!decide (b = a0)) = true then g b else 0)
              have e1 : sumFin m (fun b => if decide (b = a0) = true then g b else 0) = g a0 := by
                rw [← sumFin_ite_eq a0 (g a0)]
                apply sumFin_congr; intro b; by_cases h : b = a0
                · subst b; simp
                · simp [h]
              have e2 : sumFin m (fun b => if decide (b = a_star) = true then (if (!decide (b = a0)) = true then g b else 0) else 0) = g a_star := by
                rw [← sumFin_ite_eq a_star (g a_star)]
                apply sumFin_congr; intro b; by_cases h : b = a_star
                · subst b; simp [Ne.symm ha0s]
                · simp [h]
              have e3 : sumFin m (fun b => if (!decide (b = a_star)) = true then (if (!decide (b = a0)) = true then g b else 0) else 0) =
                  sumFin m (fun b => if b ≠ a0 ∧ b ≠ a_star then g b else 0) := by
                apply sumFin_congr; intro b
                by_cases h1 : b = a0 <;> by_cases h2 : b = a_star <;> simp [h1, h2]
              omega
            have hsg := hsplit_two (fun b => countFriends v_t z i b)
            have hsT := hsplit_two T
            have hrest : sumFin m (fun b => if b ≠ a0 ∧ b ≠ a_star then countFriends v_t z i b else 0) ≤
                         sumFin m (fun b => if b ≠ a0 ∧ b ≠ a_star then T b else 0) := by
              apply sumFin_le; intro b
              by_cases h : b ≠ a0 ∧ b ≠ a_star
              · simp [h, hg_le_T_other b h.1 h.2]
              · simp [h]
            omega
        let F : Fin n → Bool := fun j => decide (j ≠ i) && v_t.w j
        obtain ⟨assign, hnonF, hcap_b, hfill_a, hprio_a⟩ := exists_cap_assign a_star T F d_i.w hf_le_sumT
        let pull : Fin m → Bool := fun c => decide (c = a_star)
        refine ⟨cliqueProfile i assign pull, ?_⟩
        let d' := updateProfile (cliqueProfile i assign pull) i d_i
        let z' := Mstar d'
        have hopt' : ∀ w, SW d' w ≤ SW d' z' := fun w => Mstar_optimal d' w
        have henemy_a : ∀ j : Fin n, j ≠ i → v_t.w j = false → assign j = a_star := by
          intro j hji hwj
          exact hnonF j (by simp [F, hji, hwj])
        have hcs_other : ∀ b : Fin m, b ≠ a_star →
            cliqueSize i assign b = countFin n (fun j => F j && decide (assign j = b)) := by
          intro b hba
          unfold cliqueSize
          apply countFin_congr; intro j
          by_cases hji : j = i
          · simp [F, hji]
          · cases hwj : v_t.w j
            · have hja := henemy_a j hji hwj
              have : assign j ≠ b := by rw [hja]; exact hba.symm
              simp [F, hji, hwj, this]
            · simp [F, hji, hwj]
        have hcs_astar : cliqueSize i assign a_star =
            e + countFin n (fun j => F j && decide (assign j = a_star)) := by
          unfold cliqueSize e countEnemies
          rw [countFin_split (fun j => decide (j ≠ i ∧ assign j = a_star)) (fun j => v_t.w j)]
          have e1 : countFin n (fun j => decide (j ≠ i ∧ assign j = a_star) && v_t.w j) =
              countFin n (fun j => F j && decide (assign j = a_star)) := by
            apply countFin_congr; intro j
            by_cases hji : j = i
            · simp [F, hji]
            · by_cases hja : assign j = a_star <;> cases hvw : v_t.w j <;> simp [F, hji, hja, hvw]
          have e2 : countFin n (fun j => decide (j ≠ i ∧ assign j = a_star) && !v_t.w j) =
              countFin n (fun j => decide (j ≠ i) && !v_t.w j) := by
            apply countFin_congr; intro j
            by_cases hji : j = i
            · simp [hji]
            · cases hwj : v_t.w j
              · simp [hji, henemy_a j hji hwj]
              · simp [hji]
          omega
        have hlock : ∀ j : Fin n, j ≠ i → assign j ≠ a_star → z' j = some (assign j) := by
          intro j hji hja
          exact nonpulling_clique_locked i assign pull d_i (assign j) (by simp [pull, hja]) j hji rfl
        have hu_ge_vp : b2n (v_t.p a_star) ≤ u_star := by
          have := hmin_vp a0; omega
        change util v_t i z' ≤ u_star
        cases hz'i : z' i with
        | none =>
          unfold util; rw [hz'i]; exact Nat.zero_le _
        | some b =>
          by_cases hba : b = a_star
          · subst b
            unfold util; rw [hz'i]; dsimp only
            have hle : countFin n (fun j => decide (j ≠ i ∧ z' j = some a_star) && v_t.w j) ≤
                       countFin n (fun j => F j && decide (assign j = a_star)) := by
              apply countFin_le; intro j hj
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
              have hja : assign j = a_star := by
                apply Classical.byContradiction; intro hna
                rw [hlock j hj.1.1 hna] at hj
                exact hna (Option.some.inj hj.1.2)
              simp [F, hj.1.1, hj.2, hja]
            have hcap_a := hcap_b a_star
            simp [T] at hcap_a
            omega
          · have hcb_le_T : cliqueSize i assign b ≤ T b := by
              rw [hcs_other b hba]; exact hcap_b b
            by_cases hcb0 : cliqueSize i assign b = 0
            · have hno_b : ∀ j : Fin n, j ≠ i → assign j ≠ b := by
                intro j hji hjb
                have hpos : 0 < cliqueSize i assign b := countFin_pos_of_exists _ j (by simp [hji, hjb])
                omega
              rcases pulling_no_split i assign pull d_i a_star b (by simp [pull]) hba hz'i with hCa_a | hCa_b
              · change ∀ j : Fin n, j ≠ i → assign j = a_star → z' j = some a_star at hCa_a
                have hno_at_b : countFin n (fun j => decide (j ≠ i ∧ z' j = some b) && v_t.w j) = 0 := by
                  rw [countFin_eq_zero_iff]; intro j
                  by_cases hji : j = i
                  · simp [hji]
                  · by_cases hja : assign j = a_star
                    · have hzj : z' j = some a_star := hCa_a j hji hja
                      simp [hji, hzj, Ne.symm hba]
                    · have hzj : z' j = some (assign j) := hlock j hji hja
                      simp [hji, hzj, hno_b j hji]
                unfold util; rw [hz'i]; dsimp only; rw [hno_at_b, Nat.add_zero]
                by_cases hle : b2n (v_t.p b) ≤ u_star
                · exact hle
                · exfalso
                  have hu0 : u_star = 0 := by have := b2n_le_one (v_t.p b); omega
                  have hpb : v_t.p b = true := by cases h : v_t.p b <;> simp [h, b2n] at hle ⊢
                  have hzs := zero_util_strict_bound d i a0 b hzi (by rw [hdi_d]; exact hu0) (by rw [hdi_d]; exact hpb)
                  rw [hdi_d] at hzs
                  change countFriends v_t z i b + 2 ≤ e at hzs
                  have hsw1 := deviation1_SW i assign d_i a_star b hba z' hz'i hCa_a hlock
                  change SW d' z' + cliqueSize i assign a_star + b2n (d_i.p a_star) +
                    countFin n (fun j => decide (j ≠ i ∧ assign j = a_star) && d_i.w j) =
                    SW d' (moveOne z' i (some a_star)) + b2n (d_i.p b) +
                    countFin n (fun j => decide (j ≠ i ∧ assign j = b) && d_i.w j) at hsw1
                  have hcb_di0 : countFin n (fun j => decide (j ≠ i ∧ assign j = b) && d_i.w j) = 0 := by
                    rw [countFin_eq_zero_iff]; intro j
                    by_cases hji : j = i
                    · simp [hji]
                    · simp [hji, hno_b j hji]
                  have hopt1 := hopt' (moveOne z' i (some a_star))
                  have hpb_le := b2n_le_one (d_i.p b)
                  omega
              · change ∀ j : Fin n, j ≠ i → assign j = a_star → z' j = some b at hCa_b
                have hfb_le : countFin n (fun j => decide (j ≠ i ∧ z' j = some b) && v_t.w j) ≤
                    countFin n (fun j => F j && decide (assign j = a_star)) := by
                  apply countFin_le; intro j hj
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
                  have hja : assign j = a_star := by
                    apply Classical.byContradiction; intro hna
                    rw [hlock j hj.1.1 hna] at hj
                    exact hno_b j hj.1.1 (Option.some.inj hj.1.2)
                  simp [F, hj.1.1, hj.2, hja]
                unfold util; rw [hz'i]; dsimp only
                by_cases hle : b2n (v_t.p b) + countFin n (fun j => F j && decide (assign j = a_star)) ≤ u_star
                · omega
                · exfalso
                  have hcap_a := hcap_b a_star
                  simp [T] at hcap_a
                  have hCa_ge2 : 2 ≤ cliqueSize i assign a_star := by
                    by_cases hu0 : u_star = 0
                    · have hpb : v_t.p b = true := by
                        cases h : v_t.p b <;> simp [h, b2n] at hle ⊢; omega
                      have hzs := zero_util_strict_bound d i a0 b hzi (by rw [hdi_d]; exact hu0) (by rw [hdi_d]; exact hpb)
                      rw [hdi_d] at hzs
                      change countFriends v_t z i b + 2 ≤ e at hzs
                      omega
                    · have hpb_le := b2n_le_one (v_t.p b)
                      have hfa_ge1 : 1 ≤ countFin n (fun j => F j && decide (assign j = a_star)) := by omega
                      omega
                  let z2 : Assign n m := fun j => if j = i ∨ assign j = a_star then some a_star else z' j
                  have hsw2 := deviation2_SW i assign d_i a_star b hba z' hz'i hCa_b hlock
                  change SW d' z' + cliqueSize i assign a_star + b2n (d_i.p a_star) =
                    SW d' z2 + b2n (d_i.p b) +
                    countFin n (fun j => decide (j ≠ i ∧ assign j = b) && d_i.w j) at hsw2
                  have hcb_di0 : countFin n (fun j => decide (j ≠ i ∧ assign j = b) && d_i.w j) = 0 := by
                    rw [countFin_eq_zero_iff]; intro j
                    by_cases hji : j = i
                    · simp [hji]
                    · simp [hji, hno_b j hji]
                  have hopt2 := hopt' z2
                  have hpb_le := b2n_le_one (d_i.p b)
                  omega
            · exfalso
              have hcb_pos : 0 < cliqueSize i assign b := Nat.pos_of_ne_zero hcb0
              obtain ⟨j0, hj0⟩ := exists_of_countFin_pos _ hcb_pos
              simp only [decide_eq_true_eq] at hj0
              have hj0i : j0 ≠ i := hj0.1
              have hj0b : assign j0 = b := hj0.2
              have hj0F : F j0 = true := by
                cases hw0 : v_t.w j0
                · exfalso; exact hba (hj0b.symm.trans (henemy_a j0 hj0i hw0))
                · simp [F, hj0i, hw0]
              have hfa_full : countFin n (fun j => F j && decide (assign j = a_star)) = T a_star := by
                rcases hfill_a with hall | hfull
                · exact absurd (hj0b.symm.trans (hall j0 hj0F)) hba
                · exact hfull
              have hCa_size : cliqueSize i assign a_star = e + (u_star - b2n (v_t.p a_star)) := by
                rw [hcs_astar, hfa_full]; simp [T]
              let cbP := countFin n (fun j => decide (j ≠ i ∧ assign j = b) && d_i.w j)
              let kaP := countFin n (fun j => decide (j ≠ i ∧ assign j = a_star) && d_i.w j)
              have hcbP_le : cbP ≤ cliqueSize i assign b := by
                unfold cbP cliqueSize
                apply countFin_le; intro j hj; simp at hj ⊢; exact hj.1
              have hkaP_ge : countFin n (fun j => F j && d_i.w j && decide (assign j = a_star)) ≤ kaP := by
                unfold kaP
                apply countFin_le; intro j hj; simp [F] at hj ⊢; exact ⟨⟨hj.1.1.1, hj.2⟩, hj.1.2⟩
              have hprio_cons : cbP = 0 ∨ u_star - b2n (v_t.p a_star) ≤ kaP := by
                rcases hprio_a with hnoP | hfullP
                · left
                  unfold cbP
                  rw [countFin_eq_zero_iff]; intro j
                  by_cases hji : j = i
                  · simp [hji]
                  · by_cases hjb : assign j = b
                    · have hjF : F j = true := by
                        cases hwj : v_t.w j
                        · exfalso; exact hba (hjb.symm.trans (henemy_a j hji hwj))
                        · simp [F, hji, hwj]
                      have hja : assign j ≠ a_star := by rw [hjb]; exact hba
                      simp [hji, hjb, hnoP j hjF hja]
                    · simp [hji, hjb]
                · right
                  simp [T] at hfullP
                  omega
              rcases pulling_no_split i assign pull d_i a_star b (by simp [pull]) hba hz'i with hCa_a | hCa_b
              · change ∀ j : Fin n, j ≠ i → assign j = a_star → z' j = some a_star at hCa_a
                have hsw1 := deviation1_SW i assign d_i a_star b hba z' hz'i hCa_a hlock
                change SW d' z' + cliqueSize i assign a_star + b2n (d_i.p a_star) + kaP =
                       SW d' (moveOne z' i (some a_star)) + b2n (d_i.p b) + cbP at hsw1
                have hopt1 := hopt' (moveOne z' i (some a_star))
                cases hpas : v_t.p a_star <;> cases hpb : v_t.p b
                · have hdp_le : b2n (d_i.p b) ≤ b2n (d_i.p a_star) := hmax_dp b (hpb.trans hpas.symm)
                  have hTb : T b = u_star + e := by simp [T, hba, hpb]
                  have hCa_eq : cliqueSize i assign a_star = e + u_star := by rw [hCa_size, hpas, b2n_false]; omega
                  by_cases hstrict : b2n (d_i.p b) + cbP < cliqueSize i assign a_star + b2n (d_i.p a_star) + kaP
                  · omega
                  · have hcb_eq : cliqueSize i assign b = cliqueSize i assign a_star := by omega
                    have hdp_eq : d_i.p b = d_i.p a_star := by
                      cases h1 : d_i.p b <;> cases h2 : d_i.p a_star <;> simp [h1, h2, b2n] at hstrict hdp_le ⊢ <;> omega
                    have hlt_ab : a_star.val < b.val := by
                      have hle := hmin_idx b (hpb.trans hpas.symm) hdp_eq
                      have hne : a_star.val ≠ b.val := fun h => hba (Fin.ext h).symm
                      omega
                    have hsw_eq : SW d' (moveOne z' i (some a_star)) = SW d' z' := by omega
                    have hdp_move := doublePairs_moveOne z' i b a_star hz'i (Ne.symm hba)
                    have hco_b : countOther z' i b = cliqueSize i assign b := by
                      unfold countOther cliqueSize; apply countFin_congr; intro j
                      by_cases hji : j = i
                      · simp [hji]
                      · by_cases hja : assign j = a_star
                        · have hjb : assign j ≠ b := by rw [hja]; exact Ne.symm hba
                          simp [hji, hjb, hCa_a j hji hja, Ne.symm hba]
                        · simp [hji, hlock j hji hja]
                    have hco_a : countOther z' i a_star = cliqueSize i assign a_star := by
                      unfold countOther cliqueSize; apply countFin_congr; intro j
                      by_cases hji : j = i
                      · simp [hji]
                      · by_cases hja : assign j = a_star
                        · simp [hji, hja, hCa_a j hji hja]
                        · simp [hji, hja, hlock j hji hja]
                    have hdp_eq_z : doublePairs (moveOne z' i (some a_star)) = doublePairs z' := by omega
                    have hlex : lexLt (moveOne z' i (some a_star)) z' := lexLt_moveOne_lt z' i a_star b hz'i hlt_ab
                    exact Mstar_not_better d' (moveOne z' i (some a_star)) (Or.inr (Or.inr ⟨hsw_eq, hdp_eq_z, hlex⟩))
                · have hCa_eq : cliqueSize i assign a_star = e + u_star := by rw [hCa_size, hpas, b2n_false]; omega
                  have hdpb_le := b2n_le_one (d_i.p b)
                  by_cases hu0 : u_star = 0
                  · have hTb : T b = e - 2 := by simp [T, hba, hpb, hu0]
                    omega
                  · have hTb : T b = u_star + e - 1 := by simp [T, hba, hpb, hu0]
                    rcases hprio_cons with hcb0P | hka1
                    · omega
                    · rw [hpas, b2n_false] at hka1
                      omega
                · have := hmin_vp b
                  rw [hpas, hpb, b2n_true, b2n_false] at this; omega
                · have hu_ne0 : u_star ≠ 0 := by rw [hpas, b2n_true] at hu_ge_vp; omega
                  have hdp_le : b2n (d_i.p b) ≤ b2n (d_i.p a_star) := hmax_dp b (hpb.trans hpas.symm)
                  have hTb : T b = u_star + e - 1 := by simp [T, hba, hpb, hu_ne0]
                  have hCa_eq : cliqueSize i assign a_star = e + u_star - 1 := by
                    rw [hCa_size, hpas, b2n_true]; omega
                  by_cases hstrict : b2n (d_i.p b) + cbP < cliqueSize i assign a_star + b2n (d_i.p a_star) + kaP
                  · omega
                  · have hcb_eq : cliqueSize i assign b = cliqueSize i assign a_star := by omega
                    have hdp_eq : d_i.p b = d_i.p a_star := by
                      cases h1 : d_i.p b <;> cases h2 : d_i.p a_star <;> simp [h1, h2, b2n] at hstrict hdp_le ⊢ <;> omega
                    have hlt_ab : a_star.val < b.val := by
                      have hle := hmin_idx b (hpb.trans hpas.symm) hdp_eq
                      have hne : a_star.val ≠ b.val := fun h => hba (Fin.ext h).symm
                      omega
                    have hsw_eq : SW d' (moveOne z' i (some a_star)) = SW d' z' := by omega
                    have hdp_move := doublePairs_moveOne z' i b a_star hz'i (Ne.symm hba)
                    have hco_b : countOther z' i b = cliqueSize i assign b := by
                      unfold countOther cliqueSize; apply countFin_congr; intro j
                      by_cases hji : j = i
                      · simp [hji]
                      · by_cases hja : assign j = a_star
                        · have hjb : assign j ≠ b := by rw [hja]; exact Ne.symm hba
                          simp [hji, hjb, hCa_a j hji hja, Ne.symm hba]
                        · simp [hji, hlock j hji hja]
                    have hco_a : countOther z' i a_star = cliqueSize i assign a_star := by
                      unfold countOther cliqueSize; apply countFin_congr; intro j
                      by_cases hji : j = i
                      · simp [hji]
                      · by_cases hja : assign j = a_star
                        · simp [hji, hja, hCa_a j hji hja]
                        · simp [hji, hja, hlock j hji hja]
                    have hdp_eq_z : doublePairs (moveOne z' i (some a_star)) = doublePairs z' := by omega
                    have hlex : lexLt (moveOne z' i (some a_star)) z' := lexLt_moveOne_lt z' i a_star b hz'i hlt_ab
                    exact Mstar_not_better d' (moveOne z' i (some a_star)) (Or.inr (Or.inr ⟨hsw_eq, hdp_eq_z, hlex⟩))
              · change ∀ j : Fin n, j ≠ i → assign j = a_star → z' j = some b at hCa_b
                let z2 : Assign n m := fun j => if j = i ∨ assign j = a_star then some a_star else z' j
                have hsw2 := deviation2_SW i assign d_i a_star b hba z' hz'i hCa_b hlock
                change SW d' z' + cliqueSize i assign a_star + b2n (d_i.p a_star) =
                       SW d' z2 + b2n (d_i.p b) + cbP at hsw2
                have hdp_lt : doublePairs z2 < doublePairs z' :=
                  deviation2_doublePairs_lt i assign a_star b hba z' hz'i hCa_b hlock j0 hj0i hj0b
                have hopt2 := hopt' z2
                have hsw_ge : SW d' z' ≤ SW d' z2 := by
                  cases hpas : v_t.p a_star <;> cases hpb : v_t.p b
                  · have hdp_le := hmax_dp b (hpb.trans hpas.symm)
                    have hTb : T b = u_star + e := by simp [T, hba, hpb]
                    have hCa_eq : cliqueSize i assign a_star = e + u_star := by rw [hCa_size, hpas, b2n_false]; omega
                    omega
                  · have hCa_eq : cliqueSize i assign a_star = e + u_star := by rw [hCa_size, hpas, b2n_false]; omega
                    have hdpb_le := b2n_le_one (d_i.p b)
                    by_cases hu0 : u_star = 0
                    · have hTb : T b = e - 2 := by simp [T, hba, hpb, hu0]
                      omega
                    · have hTb : T b = u_star + e - 1 := by simp [T, hba, hpb, hu0]
                      omega
                  · have := hmin_vp b
                    rw [hpas, hpb, b2n_true, b2n_false] at this; omega
                  · have hu_ne0 : u_star ≠ 0 := by rw [hpas, b2n_true] at hu_ge_vp; omega
                    have hdp_le := hmax_dp b (hpb.trans hpas.symm)
                    have hTb : T b = u_star + e - 1 := by simp [T, hba, hpb, hu_ne0]
                    have hCa_eq : cliqueSize i assign a_star = e + u_star - 1 := by rw [hCa_size, hpas, b2n_true]; omega
                    omega
                have hsw_eq : SW d' z2 = SW d' z' := by omega
                exact Mstar_not_better d' z2 (Or.inr (Or.inl ⟨hsw_eq, hdp_lt⟩))

-- ============================================================================
-- Main Theorem: Affirmative Resolution of Fomenko & Varricchio's Conjecture
-- ============================================================================

theorem Mstar_is_optimal {n m : Nat} : IsOptimal (@Mstar n m) :=
  fun d z => Mstar_optimal d z

theorem Mstar_is_NOM {n m : Nat} (hm : 0 < m) : IsNOM (@Mstar n m) :=
  ⟨optimal_nom_cond1 Mstar Mstar_is_optimal, fun i v_t d_i d_minus => Mstar_nom_cond2 hm i v_t d_i d_minus⟩

theorem exists_optimal_NOM_binary_ASGASP (n m : Nat) (hm : 0 < m) :
    ∃ M : Profile n m → Assign n m, IsOptimal M ∧ IsNOM M :=
  ⟨Mstar, Mstar_is_optimal, Mstar_is_NOM hm⟩

-- ============================================================================
-- Section 7: Sharpness Counterexamples (Lexicographic & Max-Pairs Tie-Breaking)
-- ============================================================================

-- 7.1 Pure Lexicographic Tie-Breaking (Mlex) Fails NOM at n = 4, m = 2

def betterLex {n m : Nat} (d : Profile n m) (z1 z2 : Assign n m) : Prop :=
  SW d z1 > SW d z2 ∨ (SW d z1 = SW d z2 ∧ lexLt z1 z2)

theorem betterLex_irrefl {n m : Nat} (d : Profile n m) (z : Assign n m) : ¬ betterLex d z z := by
  intro h; rcases h with h1 | ⟨_, h2⟩
  · omega
  · exact lexLt_irrefl z h2

theorem betterLex_trans {n m : Nat} (d : Profile n m) {z1 z2 z3 : Assign n m}
    (h12 : betterLex d z1 z2) (h23 : betterLex d z2 z3) : betterLex d z1 z3 := by
  rcases h12 with h1 | ⟨e1, l1⟩ <;> rcases h23 with h2 | ⟨e2, l2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, lexLt_trans l1 l2⟩

theorem betterLex_trichotomy {n m : Nat} (d : Profile n m) (z1 z2 : Assign n m) :
    betterLex d z1 z2 ∨ z1 = z2 ∨ betterLex d z2 z1 := by
  by_cases h1 : SW d z1 > SW d z2
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : SW d z2 > SW d z1
    · exact Or.inr (Or.inr (Or.inl h2))
    · have heq : SW d z1 = SW d z2 := by omega
      rcases lexLt_trichotomy z1 z2 with he | hl | hr
      · exact Or.inr (Or.inl he)
      · exact Or.inl (Or.inr ⟨heq, hl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hr⟩))

theorem exists_Mlex {n m : Nat} (d : Profile n m) :
    ∃ z : Assign n m, ∀ w : Assign n m, w ≠ z → betterLex d z w := by
  have haux : ∀ l : List (Assign n m), l ≠ [] →
      ∃ z ∈ l, ∀ w ∈ l, w ≠ z → betterLex d z w := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons x xs ih =>
      intro _
      cases xs with
      | nil =>
        refine ⟨x, List.mem_cons_self, fun w hw hne => ?_⟩
        simp at hw; exact absurd hw hne
      | cons y ys =>
        obtain ⟨z, hz, hbest⟩ := ih (List.cons_ne_nil y ys)
        rcases betterLex_trichotomy d x z with hxz | rfl | hzx
        · refine ⟨x, List.mem_cons_self, fun w hw hne => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact absurd rfl hne
          · by_cases hwz : w = z
            · subst hwz; exact hxz
            · exact betterLex_trans d hxz (hbest w hw' hwz)
        · refine ⟨x, List.mem_cons_self, fun w hw hne => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact absurd rfl hne
          · exact hbest w hw' hne
        · refine ⟨z, List.mem_cons_of_mem x hz, fun w hw hne => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hzx
          · exact hbest w hw' hne
  have hne : allAssigns n m ≠ [] := by
    intro h
    have hmem : (fun _ : Fin n => (none : Option (Fin m))) ∈ allAssigns n m := mem_allAssigns _
    rw [h] at hmem; cases hmem
  obtain ⟨z, _, hbest⟩ := haux (allAssigns n m) hne
  exact ⟨z, fun w hne => hbest w (mem_allAssigns w) hne⟩

noncomputable def Mlex {n m : Nat} (d : Profile n m) : Assign n m :=
  Classical.choose (exists_Mlex d)

theorem Mlex_best {n m : Nat} (d : Profile n m) (w : Assign n m) (hne : w ≠ Mlex d) :
    betterLex d (Mlex d) w :=
  Classical.choose_spec (exists_Mlex d) w hne

theorem Mlex_optimal {n m : Nat} (d : Profile n m) (z : Assign n m) :
    SW d z ≤ SW d (Mlex d) := by
  by_cases h : z = Mlex d
  · rw [h]; exact Nat.le_refl _
  · rcases Mlex_best d z h with hgt | ⟨heq, _⟩ <;> omega

theorem Mlex_not_better {n m : Nat} (d : Profile n m) (z : Assign n m) :
    ¬ betterLex d z (Mlex d) := by
  intro h
  by_cases heq : z = Mlex d
  · rw [heq] at h; exact betterLex_irrefl d _ h
  · exact betterLex_irrefl d z (betterLex_trans d h (Mlex_best d z heq))

-- Merging coalition at src into dst when i is at dst (and likes all j ≠ i) never lowers SW
theorem SW_moveCoalition_into_allFriend {n m : Nat} (d : Profile n m) (i : Fin n)
    (src dst : Fin m) (hne : src ≠ dst)
    (hall : ∀ j : Fin n, j ≠ i → (d i).w j = true)
    (z : Assign n m) (hzi : z i = some dst) :
    SW d z ≤ SW d (moveCoalition z src dst) := by
  let z' := moveCoalition z src dst
  have hstep : ∀ k : Fin n,
      util (d k) k z + (if k = i then countFin n (fun j => decide (j ≠ i ∧ z j = some src)) else 0) ≤
      util (d k) k z' + (if z k = some src then 1 else 0) := by
    intro k
    by_cases hki : k = i
    · subst k
      have hz'i : z' i = some dst := by simp [z', moveCoalition, hzi, hne.symm]
      have hnsrc : z i ≠ some src := by rw [hzi]; intro h; exact hne (Option.some.inj h).symm
      simp only [ite_true, hnsrc, ite_false, Nat.add_zero]
      unfold util; rw [hzi, hz'i]; dsimp only
      have hge : countFin n (fun j => decide (j ≠ i ∧ z j = some dst) && (d i).w j) +
                 countFin n (fun j => decide (j ≠ i ∧ z j = some src)) ≤
                 countFin n (fun j => decide (j ≠ i ∧ z' j = some dst) && (d i).w j) := by
        rw [countFin_split (fun j => decide (j ≠ i ∧ z' j = some dst) && (d i).w j) (fun j => decide (z j = some src))]
        have h1 : countFin n (fun j => decide (j ≠ i ∧ z j = some src)) ≤
                  countFin n (fun j => (decide (j ≠ i ∧ z' j = some dst) && (d i).w j) && decide (z j = some src)) := by
          apply countFin_le; intro j hj
          simp only [decide_eq_true_eq] at hj
          simp [z', moveCoalition, hj.1, hj.2, hall j hj.1]
        have h2 : countFin n (fun j => decide (j ≠ i ∧ z j = some dst) && (d i).w j) ≤
                  countFin n (fun j => (decide (j ≠ i ∧ z' j = some dst) && (d i).w j) && !decide (z j = some src)) := by
          apply countFin_le; intro j hj
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
          simp [z', moveCoalition, hj.1.1, hj.1.2, hj.2, hne.symm]
        omega
      omega
    · simp only [hki, ite_false, Nat.add_zero]
      by_cases hks : z k = some src
      · simp only [hks, ite_true]
        have hz'k : z' k = some dst := by simp [z', moveCoalition, hks]
        unfold util; rw [hks, hz'k]; dsimp only
        have hle1 : b2n ((d k).p src) ≤ 1 := b2n_le_one _
        have hcf : countFin n (fun j => decide (j ≠ k ∧ z j = some src) && (d k).w j) ≤
                   countFin n (fun j => decide (j ≠ k ∧ z' j = some dst) && (d k).w j) := by
          apply countFin_le; intro j hj
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
          simp [z', moveCoalition, hj.1.1, hj.1.2, hj.2]
        omega
      · simp only [hks, ite_false, Nat.add_zero]
        have hz'k : z' k = z k := by simp [z', moveCoalition, hks]
        unfold util; rw [hz'k]
        cases hzk : z k with
        | none => dsimp only; exact Nat.le_refl _
        | some c =>
          dsimp only
          have hcs : c ≠ src := fun h => hks (h ▸ hzk)
          have hcf : countFin n (fun j => decide (j ≠ k ∧ z j = some c) && (d k).w j) ≤
                     countFin n (fun j => decide (j ≠ k ∧ z' j = some c) && (d k).w j) := by
            apply countFin_le; intro j hj
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
            simp [z', moveCoalition, hj.1.1, hj.1.2, hj.2, hcs]
          omega
  have hsum := sumFin_le hstep
  rw [sumFin_add, sumFin_add, sumFin_ite_eq] at hsum
  have hcnt : sumFin n (fun k => if z k = some src then 1 else 0) =
              countFin n (fun j => decide (j ≠ i ∧ z j = some src)) := by
    unfold countFin
    apply sumFin_congr; intro k
    by_cases hki : k = i
    · subst k
      have hnsrc : z i ≠ some src := by rw [hzi]; intro h; exact hne (Option.some.inj h).symm
      simp [hnsrc, b2n]
    · by_cases hks : z k = some src <;> simp [hki, hks, b2n]
  rw [hcnt] at hsum
  change SW d z + countFin n (fun j => decide (j ≠ i ∧ z j = some src)) ≤
         SW d (moveCoalition z src dst) + countFin n (fun j => decide (j ≠ i ∧ z j = some src)) at hsum
  omega

theorem lexLt_moveCoalition_1_0 {n : Nat} (z : Assign n 2)
    (hex : ∃ k : Fin n, z k = some (1 : Fin 2)) :
    lexLt (moveCoalition z 1 0) z := by
  obtain ⟨k, hk, hmin⟩ := exists_min_fin (fun j : Fin n => z j = some (1 : Fin 2)) hex
  refine ⟨k, ?_, ?_⟩
  · intro j hj
    have hne : z j ≠ some (1 : Fin 2) := hmin j hj
    simp [moveCoalition, hne]
  · simp [moveCoalition, hk, actRank]

def vtLex42 : Valuation 4 2 :=
  ⟨fun _ => false, fun j => decide (j = 3)⟩

def diLex42 : Valuation 4 2 :=
  ⟨fun a => decide (a = 0), fun j => decide (j ≠ 0)⟩

def dminusLex42 : Profile 4 2 :=
  fun k =>
    if k = 3 then ⟨fun a => decide (a = 0), fun _ => false⟩
    else ⟨fun a => decide (a = 1), fun j => decide (j = 0 ∨ j = 1 ∨ j = 2)⟩

theorem lex_not_nom_4_2 : ¬ IsNOM (@Mlex 4 2) := by
  intro ⟨_, hcond2⟩
  obtain ⟨d_minus', hle⟩ := hcond2 0 vtLex42 diLex42 dminusLex42
  let d0 := updateProfile dminusLex42 0 vtLex42
  let z0 : Assign 4 2 := fun k => if k = 3 then some 0 else some 1
  have hsw_z0 : SW d0 z0 = 7 := by decide
  let zm := Mlex d0
  have hopt_zm : 7 ≤ SW d0 zm := by rw [← hsw_z0]; exact Mlex_optimal d0 z0
  have hsw_exp : SW d0 zm = util (d0 0) 0 zm + util (d0 1) 1 zm + util (d0 2) 2 zm + util (d0 3) 3 zm := by
    unfold SW sumFin; simp [List.finRange]; omega
  -- Explicit d0 agent valuations
  have hd0_0 : d0 0 = vtLex42 := rfl
  have hd0_1 : d0 1 = ⟨fun a => decide (a = 1), fun j => decide (j = 0 ∨ j = 1 ∨ j = 2)⟩ := rfl
  have hd0_2 : d0 2 = ⟨fun a => decide (a = 1), fun j => decide (j = 0 ∨ j = 1 ∨ j = 2)⟩ := rfl
  have hd0_3 : d0 3 = ⟨fun a => decide (a = 0), fun _ => false⟩ := rfl
  have hu0_le : util (d0 0) 0 zm ≤ 1 := by
    rw [hd0_0]; unfold util; cases zm 0 with
    | none => dsimp only; omega
    | some c =>
      dsimp only; rw [show vtLex42.p c = false from rfl, b2n_false, Nat.zero_add]
      have hc : countFin 4 (fun j => decide (j ≠ 0 ∧ zm j = some c) && vtLex42.w j) ≤ countFin 4 (fun j => decide (j = 3)) := by
        apply countFin_le; intro j hj; simp [vtLex42] at hj ⊢; exact hj.2
      rw [countFin_ite_eq] at hc; exact hc
  have hu3_le : util (d0 3) 3 zm ≤ 1 := by
    rw [hd0_3]; unfold util; cases zm 3 with
    | none => dsimp only; omega
    | some c =>
      dsimp only
      have hc0 : countFin 4 (fun j => decide (j ≠ 3 ∧ zm j = some c) && false) = 0 := by
        rw [countFin_eq_zero_iff]; intro j; simp
      rw [hc0, Nat.add_zero]; exact b2n_le_one _
  have hu1_le : util (d0 1) 1 zm ≤ 3 := by
    rw [hd0_1]; unfold util; cases zm 1 with
    | none => dsimp only; omega
    | some c =>
      dsimp only; have := b2n_le_one (decide (c = 1))
      have hc : countFin 4 (fun j => decide (j ≠ 1 ∧ zm j = some c) && decide (j = 0 ∨ j = 1 ∨ j = 2)) ≤
                countFin 4 (fun j => decide (j = 0 ∨ j = 2)) := by
        apply countFin_le; intro j hj; simp at hj ⊢
        rcases hj.2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hj.1.1
        · exact Or.inr rfl
      have hcnt2 : countFin 4 (fun j => decide (j = 0 ∨ j = 2)) = 2 := by decide
      omega
  have hu2_le : util (d0 2) 2 zm ≤ 3 := by
    rw [hd0_2]; unfold util; cases zm 2 with
    | none => dsimp only; omega
    | some c =>
      dsimp only; have := b2n_le_one (decide (c = 1))
      have hc : countFin 4 (fun j => decide (j ≠ 2 ∧ zm j = some c) && decide (j = 0 ∨ j = 1 ∨ j = 2)) ≤
                countFin 4 (fun j => decide (j = 0 ∨ j = 1)) := by
        apply countFin_le; intro j hj; simp at hj ⊢
        rcases hj.2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hj.1.1
      have hcnt2 : countFin 4 (fun j => decide (j = 0 ∨ j = 1)) = 2 := by decide
      omega
  have hzm0 : zm 0 = some 1 := by
    apply Classical.byContradiction; intro hne
    have h1 : util (d0 1) 1 zm ≤ 2 := by
      rw [hd0_1]; unfold util; cases zm 1 with
      | none => dsimp only; omega
      | some c =>
        dsimp only
        by_cases hc1 : c = 1
        · subst hc1
          have hc : countFin 4 (fun j => decide (j ≠ 1 ∧ zm j = some 1) && decide (j = 0 ∨ j = 1 ∨ j = 2)) ≤
                    countFin 4 (fun j => decide (j = 2)) := by
            apply countFin_le; intro j hj; simp at hj ⊢
            rcases hj.2 with rfl | rfl | rfl
            · exact absurd hj.1.2 hne
            · exact absurd rfl hj.1.1
            · rfl
          rw [countFin_ite_eq] at hc; have := b2n_le_one (decide ((1 : Fin 2) = 1)); omega
        · simp only [hc1, decide_false, b2n_false, Nat.zero_add]
          have hc : countFin 4 (fun j => decide (j ≠ 1 ∧ zm j = some c) && decide (j = 0 ∨ j = 1 ∨ j = 2)) ≤
                    countFin 4 (fun j => decide (j = 0 ∨ j = 2)) := by
            apply countFin_le; intro j hj; simp at hj ⊢
            rcases hj.2 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd rfl hj.1.1
            · exact Or.inr rfl
          have hcnt2 : countFin 4 (fun j => decide (j = 0 ∨ j = 2)) = 2 := by decide
          omega
    have h2 : util (d0 2) 2 zm ≤ 2 := by
      rw [hd0_2]; unfold util; cases zm 2 with
      | none => dsimp only; omega
      | some c =>
        dsimp only
        by_cases hc1 : c = 1
        · subst hc1
          have hc : countFin 4 (fun j => decide (j ≠ 2 ∧ zm j = some 1) && decide (j = 0 ∨ j = 1 ∨ j = 2)) ≤
                    countFin 4 (fun j => decide (j = 1)) := by
            apply countFin_le; intro j hj; simp at hj ⊢
            rcases hj.2 with rfl | rfl | rfl
            · exact absurd hj.1.2 hne
            · rfl
            · exact absurd rfl hj.1.1
          rw [countFin_ite_eq] at hc; have := b2n_le_one (decide ((1 : Fin 2) = 1)); omega
        · simp only [hc1, decide_false, b2n_false, Nat.zero_add]
          have hc : countFin 4 (fun j => decide (j ≠ 2 ∧ zm j = some c) && decide (j = 0 ∨ j = 1 ∨ j = 2)) ≤
                    countFin 4 (fun j => decide (j = 0 ∨ j = 1)) := by
            apply countFin_le; intro j hj; simp at hj ⊢
            rcases hj.2 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hj.1.1
          have hcnt2 : countFin 4 (fun j => decide (j = 0 ∨ j = 1)) = 2 := by decide
          omega
    omega
  have hu03 : util (d0 0) 0 zm + util (d0 3) 3 zm ≤ 1 := by
    cases hzm3 : zm 3 with
    | none =>
      have h0 : util (d0 0) 0 zm = 0 := by
        rw [hd0_0]; unfold util; rw [hzm0]; dsimp only
        rw [show vtLex42.p 1 = false from rfl, b2n_false, Nat.zero_add, countFin_eq_zero_iff]; intro j
        by_cases hj3 : j = 3
        · subst hj3; simp [hzm3]
        · simp [vtLex42, hj3]
      have h3 : util (d0 3) 3 zm = 0 := by unfold util; rw [hzm3]
      omega
    | some c =>
      by_cases hc0 : c = 0
      · subst hc0
        have h0 : util (d0 0) 0 zm = 0 := by
          rw [hd0_0]; unfold util; rw [hzm0]; dsimp only
          rw [show vtLex42.p 1 = false from rfl, b2n_false, Nat.zero_add, countFin_eq_zero_iff]; intro j
          by_cases hj3 : j = 3
          · subst hj3; simp [hzm3]
          · simp [vtLex42, hj3]
        omega
      · have h3 : util (d0 3) 3 zm = 0 := by
          rw [hd0_3]; unfold util; rw [hzm3]; dsimp only
          simp only [hc0, decide_false, b2n_false, Nat.zero_add, countFin_eq_zero_iff]; intro j; simp
        omega
  have hsw_eq7 : SW d0 zm = 7 := by omega
  have hzm1 : zm 1 = some 1 := by
    apply Classical.byContradiction; intro hne
    have h1 : util (d0 1) 1 zm ≤ 2 := by
      rw [hd0_1]; unfold util; cases h : zm 1 with
      | none => dsimp only; omega
      | some c =>
        dsimp only
        have hc1 : c ≠ 1 := fun heq => hne (heq ▸ h)
        simp only [hc1, decide_false, b2n_false, Nat.zero_add]
        have hc : countFin 4 (fun j => decide (j ≠ 1 ∧ zm j = some c) && decide (j = 0 ∨ j = 1 ∨ j = 2)) ≤
                  countFin 4 (fun j => decide (j = 0 ∨ j = 2)) := by
          apply countFin_le; intro j hj; simp at hj ⊢
          rcases hj.2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd rfl hj.1.1
          · exact Or.inr rfl
        have hcnt2 : countFin 4 (fun j => decide (j = 0 ∨ j = 2)) = 2 := by decide
        omega
    omega
  have hzm2 : zm 2 = some 1 := by
    apply Classical.byContradiction; intro hne
    have h2 : util (d0 2) 2 zm ≤ 2 := by
      rw [hd0_2]; unfold util; cases h : zm 2 with
      | none => dsimp only; omega
      | some c =>
        dsimp only
        have hc1 : c ≠ 1 := fun heq => hne (heq ▸ h)
        simp only [hc1, decide_false, b2n_false, Nat.zero_add]
        have hc : countFin 4 (fun j => decide (j ≠ 2 ∧ zm j = some c) && decide (j = 0 ∨ j = 1 ∨ j = 2)) ≤
                  countFin 4 (fun j => decide (j = 0 ∨ j = 1)) := by
          apply countFin_le; intro j hj; simp at hj ⊢
          rcases hj.2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hj.1.1
        have hcnt2 : countFin 4 (fun j => decide (j = 0 ∨ j = 1)) = 2 := by decide
        omega
    omega
  have hzm3 : zm 3 = some 0 := by
    apply Classical.byContradiction; intro hne
    have hlex : lexLt z0 zm := by
      refine ⟨3, ?_, ?_⟩
      · intro j hj
        match j with
        | ⟨0, _⟩ => simp [z0, hzm0]
        | ⟨1, _⟩ => simp [z0, hzm1]
        | ⟨2, _⟩ => simp [z0, hzm2]
        | ⟨3, _⟩ => exfalso; exact Nat.lt_irrefl 3 hj
      · have hz03 : z0 3 = some 0 := rfl
        rw [hz03]
        cases h3 : zm 3 with
        | none => simp [actRank]
        | some c =>
          match c with
          | ⟨0, _⟩ => exact absurd h3 hne
          | ⟨1, _⟩ => simp [actRank]
    exact Mlex_not_better d0 z0 (Or.inr ⟨by change SW d0 z0 = SW d0 zm; omega, hlex⟩)
  have hu_truth : util vtLex42 0 zm = 0 := by
    unfold util; rw [hzm0]; dsimp only
    rw [show vtLex42.p 1 = false from rfl, b2n_false, Nat.zero_add, countFin_eq_zero_iff]; intro j
    by_cases hj3 : j = 3
    · subst hj3; simp [hzm3]
    · simp [vtLex42, hj3]
  -- Step 2: Contradict util vtLex42 0 (Mlex (updateProfile d_minus' 0 diLex42)) = 0!
  let d' := updateProfile d_minus' 0 diLex42
  let z' := Mlex d'
  have hdi' : d' 0 = diLex42 := by simp [d', updateProfile]
  have hopt' : ∀ w, SW d' w ≤ SW d' z' := fun w => Mlex_optimal d' w
  have hu'0 : util vtLex42 0 z' = 0 := by change util vtLex42 0 z' ≤ util vtLex42 0 zm at hle; omega
  have hz'0_some : (z' 0).isSome = true := by
    cases hz0' : z' 0 with
    | some _ => rfl
    | none =>
      have ⟨hp, _⟩ := void_implies_zero_val (by omega) d' 0 z' hopt' hz0'
      have := hp 0; rw [hdi'] at this; simp [diLex42] at this
  cases hz0' : z' 0 with
  | none => rw [hz0'] at hz'0_some; cases hz'0_some
  | some a =>
    have hz'3_some : (z' 3).isSome = true :=
      friend_not_void d' 0 a z' hopt' hz0' 3 (by decide) (by rw [hdi']; rfl)
    cases hz3' : z' 3 with
    | none => rw [hz3'] at hz'3_some; cases hz'3_some
    | some b =>
      have hba : b ≠ a := by
        intro heq; subst heq
        have hpos : 0 < util vtLex42 0 z' := by
          unfold util; rw [hz0']; dsimp only
          have : 0 < countFin 4 (fun j => decide (j ≠ 0 ∧ z' j = some b) && vtLex42.w j) :=
            countFin_pos_of_exists _ 3 (by simp [hz3', vtLex42])
          omega
        omega
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hba
      | ⟨0, _⟩, ⟨1, _⟩ =>
        have hsw_le : SW d' z' ≤ SW d' (moveCoalition z' 1 0) :=
          SW_moveCoalition_into_allFriend d' 0 1 0 (by decide)
            (fun j hj => by rw [hdi']; simp [diLex42, hj]) z' hz0'
        have hopt_mc := hopt' (moveCoalition z' 1 0)
        have hlex : lexLt (moveCoalition z' 1 0) z' := lexLt_moveCoalition_1_0 z' ⟨3, hz3'⟩
        exact Mlex_not_better d' (moveCoalition z' 1 0) (Or.inr ⟨by change SW d' (moveCoalition z' 1 0) = SW d' z'; omega, hlex⟩)
      | ⟨1, _⟩, ⟨0, _⟩ =>
        change z' 0 = some 1 at hz0'
        change z' 3 = some 0 at hz3'
        let z_mc := moveCoalition z' 1 0
        have hsw_le : SW d' z' ≤ SW d' z_mc := by
          have hstep : ∀ k : Fin 4,
              util (d' k) k z' + (if k = 0 then 2 else 0) ≤
              util (d' k) k z_mc + (if k ≠ 0 ∧ z' k = some 1 then 1 else 0) := by
            intro k
            by_cases hk0 : k = 0
            · subst k
              have hnot : ¬((0 : Fin 4) ≠ 0 ∧ z' 0 = some 1) := fun h => h.1 rfl
              simp only [ite_true, hnot, ite_false, Nat.add_zero]
              have hzmc0 : z_mc 0 = some 0 := by simp [z_mc, moveCoalition, hz0']
              unfold util; rw [hz0', hzmc0, hdi']; dsimp only
              rw [show diLex42.p 1 = false from rfl, show diLex42.p 0 = true from rfl, b2n_false, b2n_true]
              have hsp := countFin_ite_ne_le
                (fun j => decide (j ≠ 0 ∧ z_mc j = some 0) && diLex42.w j) 3
                (by simp [z_mc, moveCoalition, hz3', diLex42])
              have hcf : countFin 4 (fun j => decide (j ≠ 0 ∧ z' j = some 1) && diLex42.w j) ≤
                         countFin 4 (fun j => decide (j ≠ 3) && (decide (j ≠ 0 ∧ z_mc j = some 0) && diLex42.w j)) := by
                apply countFin_le; intro j hj
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
                have hj3 : j ≠ 3 := by intro h; subst h; rw [hz3'] at hj; exact absurd (Option.some.inj hj.1.2) (by decide)
                simp [z_mc, moveCoalition, hj3, hj.1.1, hj.1.2, hj.2]
              omega
            · simp only [hk0, ite_false, Nat.add_zero]
              by_cases hk1 : z' k = some 1
              · have hite : (if k ≠ 0 ∧ z' k = some 1 then 1 else 0) = 1 := by simp [hk0, hk1]
                rw [hite]
                have hzmc : z_mc k = some 0 := by simp [z_mc, moveCoalition, hk1]
                unfold util; rw [hk1, hzmc]; dsimp only
                have hp := b2n_le_one ((d' k).p 1)
                have hcf : countFin 4 (fun j => decide (j ≠ k ∧ z' j = some 1) && (d' k).w j) ≤
                           countFin 4 (fun j => decide (j ≠ k ∧ z_mc j = some 0) && (d' k).w j) := by
                  apply countFin_le; intro j hj
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
                  simp [z_mc, moveCoalition, hj.1.1, hj.1.2, hj.2]
                omega
              · have hite : (if k ≠ 0 ∧ z' k = some 1 then 1 else 0) = 0 := by simp [hk1]
                rw [hite, Nat.add_zero]
                have hzmc : z_mc k = z' k := by simp [z_mc, moveCoalition, hk1]
                unfold util; rw [hzmc]
                cases hzk : z' k with
                | none => dsimp only; exact Nat.le_refl _
                | some c =>
                  dsimp only
                  have hc1 : c ≠ 1 := fun h => hk1 (h ▸ hzk)
                  have hcf : countFin 4 (fun j => decide (j ≠ k ∧ z' j = some c) && (d' k).w j) ≤
                             countFin 4 (fun j => decide (j ≠ k ∧ z_mc j = some c) && (d' k).w j) := by
                    apply countFin_le; intro j hj
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
                    simp [z_mc, moveCoalition, hj.1.1, hj.1.2, hj.2, hc1]
                  omega
          have hsum := sumFin_le hstep
          rw [sumFin_add, sumFin_add, sumFin_ite_eq] at hsum
          have hcnt_le2 : sumFin 4 (fun k => if k ≠ 0 ∧ z' k = some 1 then 1 else 0) ≤ 2 := by
            have hle' : sumFin 4 (fun k => if k ≠ 0 ∧ z' k = some 1 then 1 else 0) ≤
                       countFin 4 (fun k => decide (k = 1 ∨ k = 2)) := by
              unfold countFin
              apply sumFin_le; intro k
              by_cases h : k ≠ 0 ∧ z' k = some 1
              · have h12 : k = 1 ∨ k = 2 := by
                  match k with
                  | ⟨0, _⟩ => exact absurd rfl h.1
                  | ⟨1, _⟩ => exact Or.inl rfl
                  | ⟨2, _⟩ => exact Or.inr rfl
                  | ⟨3, _⟩ =>
                    change (3 : Fin 4) ≠ 0 ∧ z' 3 = some 1 at h
                    rw [hz3'] at h; exact absurd (Option.some.inj h.2) (by decide)
                simp [h, h12, b2n]
              · simp [h]
            have h2 : countFin 4 (fun k => decide (k = 1 ∨ k = 2)) = 2 := by decide
            omega
          unfold SW; omega
        have hopt_mc := hopt' z_mc
        have hlex : lexLt z_mc z' := lexLt_moveCoalition_1_0 z' ⟨0, hz0'⟩
        exact Mlex_not_better d' z_mc (Or.inr ⟨by change SW d' z_mc = SW d' z'; omega, hlex⟩)
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hba

-- 7.2 Pair-Maximizing Tie-Breaking (Mmax) Fails NOM at n = 5, m = 2

def betterMaxPairs {n m : Nat} (d : Profile n m) (z1 z2 : Assign n m) : Prop :=
  SW d z1 > SW d z2 ∨
  (SW d z1 = SW d z2 ∧ doublePairs z1 > doublePairs z2) ∨
  (SW d z1 = SW d z2 ∧ doublePairs z1 = doublePairs z2 ∧ lexLt z1 z2)

theorem betterMaxPairs_irrefl {n m : Nat} (d : Profile n m) (z : Assign n m) : ¬ betterMaxPairs d z z := by
  intro h; rcases h with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩
  · omega
  · omega
  · exact lexLt_irrefl z h3

theorem betterMaxPairs_trans {n m : Nat} (d : Profile n m) {z1 z2 z3 : Assign n m}
    (h12 : betterMaxPairs d z1 z2) (h23 : betterMaxPairs d z2 z3) : betterMaxPairs d z1 z3 := by
  rcases h12 with h1 | ⟨e1, d1⟩ | ⟨e1, d1, l1⟩ <;> rcases h23 with h2 | ⟨e2, d2⟩ | ⟨e2, d2, l2⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, lexLt_trans l1 l2⟩)

theorem betterMaxPairs_trichotomy {n m : Nat} (d : Profile n m) (z1 z2 : Assign n m) :
    betterMaxPairs d z1 z2 ∨ z1 = z2 ∨ betterMaxPairs d z2 z1 := by
  by_cases h1 : SW d z1 > SW d z2
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : SW d z2 > SW d z1
    · exact Or.inr (Or.inr (Or.inl h2))
    · have heq : SW d z1 = SW d z2 := by omega
      by_cases d1 : doublePairs z1 > doublePairs z2
      · exact Or.inl (Or.inr (Or.inl ⟨heq, d1⟩))
      · by_cases d2 : doublePairs z2 > doublePairs z1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨heq.symm, d2⟩)))
        · have hdeq : doublePairs z1 = doublePairs z2 := by omega
          rcases lexLt_trichotomy z1 z2 with he | hl | hr
          · exact Or.inr (Or.inl he)
          · exact Or.inl (Or.inr (Or.inr ⟨heq, hdeq, hl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨heq.symm, hdeq.symm, hr⟩)))

theorem exists_Mmax {n m : Nat} (d : Profile n m) :
    ∃ z : Assign n m, ∀ w : Assign n m, w ≠ z → betterMaxPairs d z w := by
  have haux : ∀ l : List (Assign n m), l ≠ [] →
      ∃ z ∈ l, ∀ w ∈ l, w ≠ z → betterMaxPairs d z w := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons x xs ih =>
      intro _
      cases xs with
      | nil =>
        refine ⟨x, List.mem_cons_self, fun w hw hne => ?_⟩
        simp at hw; exact absurd hw hne
      | cons y ys =>
        obtain ⟨z, hz, hbest⟩ := ih (List.cons_ne_nil y ys)
        rcases betterMaxPairs_trichotomy d x z with hxz | rfl | hzx
        · refine ⟨x, List.mem_cons_self, fun w hw hne => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact absurd rfl hne
          · by_cases hwz : w = z
            · subst hwz; exact hxz
            · exact betterMaxPairs_trans d hxz (hbest w hw' hwz)
        · refine ⟨x, List.mem_cons_self, fun w hw hne => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact absurd rfl hne
          · exact hbest w hw' hne
        · refine ⟨z, List.mem_cons_of_mem x hz, fun w hw hne => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact hzx
          · exact hbest w hw' hne
  have hne : allAssigns n m ≠ [] := by
    intro h
    have hmem : (fun _ : Fin n => (none : Option (Fin m))) ∈ allAssigns n m := mem_allAssigns _
    rw [h] at hmem; cases hmem
  obtain ⟨z, _, hbest⟩ := haux (allAssigns n m) hne
  exact ⟨z, fun w hne => hbest w (mem_allAssigns w) hne⟩

noncomputable def Mmax {n m : Nat} (d : Profile n m) : Assign n m :=
  Classical.choose (exists_Mmax d)

theorem Mmax_best {n m : Nat} (d : Profile n m) (w : Assign n m) (hne : w ≠ Mmax d) :
    betterMaxPairs d (Mmax d) w :=
  Classical.choose_spec (exists_Mmax d) w hne

theorem Mmax_optimal {n m : Nat} (d : Profile n m) (z : Assign n m) :
    SW d z ≤ SW d (Mmax d) := by
  by_cases h : z = Mmax d
  · rw [h]; exact Nat.le_refl _
  · rcases Mmax_best d z h with hgt | ⟨heq, _⟩ | ⟨heq, _, _⟩ <;> omega

theorem Mmax_not_better {n m : Nat} (d : Profile n m) (z : Assign n m) :
    ¬ betterMaxPairs d z (Mmax d) := by
  intro h
  by_cases heq : z = Mmax d
  · rw [heq] at h; exact betterMaxPairs_irrefl d _ h
  · exact betterMaxPairs_irrefl d z (betterMaxPairs_trans d h (Mmax_best d z heq))

theorem doublePairs_moveCoalition_gt {n m : Nat} (z : Assign n m) (src dst : Fin m)
    (hne : src ≠ dst) (i j0 : Fin n) (hzi : z i = some dst) (hzj0 : z j0 = some src) :
    doublePairs z < doublePairs (moveCoalition z src dst) := by
  let z' := moveCoalition z src dst
  have hij0 : i ≠ j0 := by intro h; subst h; rw [hzi] at hzj0; exact hne (Option.some.inj hzj0).symm
  have hstep : ∀ k : Fin n,
      countFin n (fun j => decide (j ≠ k ∧ (z k).isSome = true ∧ z j = z k)) +
      (if k = i then 1 else 0) ≤
      countFin n (fun j => decide (j ≠ k ∧ (z' k).isSome = true ∧ z' j = z' k)) := by
    intro k
    by_cases hki : k = i
    · subst k
      simp only [ite_true]
      have hz'i : z' i = some dst := by simp [z', moveCoalition, hzi, hne.symm]
      have hz'j0 : z' j0 = some dst := by simp [z', moveCoalition, hzj0]
      have hsp := countFin_ite_ne_le
        (fun j => decide (j ≠ i ∧ (z' i).isSome = true ∧ z' j = z' i)) j0
        (by simp [hij0.symm, hz'i, hz'j0])
      have hle : countFin n (fun j => decide (j ≠ i ∧ (z i).isSome = true ∧ z j = z i)) ≤
                 countFin n (fun j => decide (j ≠ j0) && decide (j ≠ i ∧ (z' i).isSome = true ∧ z' j = z' i)) := by
        apply countFin_le; intro j hj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
        have hjj0 : j ≠ j0 := by
          intro h; subst h; rw [hzi, hzj0] at hj; exact hne (Option.some.inj hj.2.2)
        have hzj : z j = some dst := hj.2.2.trans hzi
        have hz'j : z' j = some dst := by simp [z', moveCoalition, hzj, hne.symm]
        exact ⟨hjj0, hj.1, by simp [hz'i], hz'j.trans hz'i.symm⟩
      omega
    · simp only [hki, ite_false, Nat.add_zero]
      apply countFin_le; intro j hj
      simp only [decide_eq_true_eq] at hj ⊢
      cases hzk : z k with
      | none => rw [hzk] at hj; simp at hj
      | some c =>
        have hzj : z j = some c := hj.2.2.trans hzk
        by_cases hcs : c = src
        · subst hcs
          have hz'k : z' k = some dst := by simp [z', moveCoalition, hzk]
          have hz'j : z' j = some dst := by simp [z', moveCoalition, hzj]
          exact ⟨hj.1, by simp [hz'k], hz'j.trans hz'k.symm⟩
        · have hz'k : z' k = some c := by simp [z', moveCoalition, hzk, hcs]
          have hz'j : z' j = some c := by simp [z', moveCoalition, hzj, hcs]
          exact ⟨hj.1, by simp [hz'k], hz'j.trans hz'k.symm⟩
  have hsum := sumFin_le hstep
  rw [sumFin_add, sumFin_ite_eq] at hsum
  change doublePairs z + 1 ≤ doublePairs (moveCoalition z src dst) at hsum
  omega

def vtMax52 : Valuation 5 2 :=
  ⟨fun _ => false, fun j => decide (j = 4)⟩

def diMax52 : Valuation 5 2 :=
  ⟨fun _ => false, fun j => decide (j ≠ 0)⟩

def dminusMax52 : Profile 5 2 :=
  fun k =>
    if k = 3 ∨ k = 4 then ⟨fun a => decide (a = 0), fun j => decide (j = 3 ∨ j = 4)⟩
    else ⟨fun a => decide (a = 1), fun j => decide (j = 0 ∨ j = 1 ∨ j = 2)⟩

theorem max_pairs_not_nom_5_2 : ¬ IsNOM (@Mmax 5 2) := by
  intro ⟨_, hcond2⟩
  obtain ⟨d_minus', hle⟩ := hcond2 0 vtMax52 diMax52 dminusMax52
  let d0 := updateProfile dminusMax52 0 vtMax52
  let z0 : Assign 5 2 := fun k => if k = 3 ∨ k = 4 then some 0 else some 1
  have hsw_z0 : SW d0 z0 = 10 := by decide
  let zm := Mmax d0
  have hopt_zm : 10 ≤ SW d0 zm := by rw [← hsw_z0]; exact Mmax_optimal d0 z0
  have hsw_exp : SW d0 zm = util (d0 0) 0 zm + util (d0 1) 1 zm + util (d0 2) 2 zm +
                            util (d0 3) 3 zm + util (d0 4) 4 zm := by
    unfold SW sumFin; simp [List.finRange]; omega
  have hd0_0 : d0 0 = vtMax52 := rfl
  have hd0_1 : d0 1 = ⟨fun a => decide (a = 1), fun j => decide (j = 0 ∨ j = 1 ∨ j = 2)⟩ := rfl
  have hd0_2 : d0 2 = ⟨fun a => decide (a = 1), fun j => decide (j = 0 ∨ j = 1 ∨ j = 2)⟩ := rfl
  have hd0_3 : d0 3 = ⟨fun a => decide (a = 0), fun j => decide (j = 3 ∨ j = 4)⟩ := rfl
  have hd0_4 : d0 4 = ⟨fun a => decide (a = 0), fun j => decide (j = 3 ∨ j = 4)⟩ := rfl
  have hu0_le : util (d0 0) 0 zm ≤ 1 := by
    rw [hd0_0]; unfold util; cases zm 0 with
    | none => dsimp only; omega
    | some c =>
      dsimp only; rw [show vtMax52.p c = false from rfl, b2n_false, Nat.zero_add]
      have hc : countFin 5 (fun j => decide (j ≠ 0 ∧ zm j = some c) && vtMax52.w j) ≤ countFin 5 (fun j => decide (j = 4)) := by
        apply countFin_le; intro j hj; simp [vtMax52] at hj ⊢; exact hj.2
      rw [countFin_ite_eq] at hc; exact hc
  have hu1_le : util (d0 1) 1 zm ≤ 3 := by
    rw [hd0_1]; unfold util; cases zm 1 with
    | none => dsimp only; omega
    | some c =>
      dsimp only; have := b2n_le_one (decide (c = 1))
      have hc : countFin 5 (fun j => decide (j ≠ 1 ∧ zm j = some c) && decide (j = 0 ∨ j = 1 ∨ j = 2)) ≤
                countFin 5 (fun j => decide (j = 0 ∨ j = 2)) := by
        apply countFin_le; intro j hj; simp at hj ⊢
        rcases hj.2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hj.1.1
        · exact Or.inr rfl
      have hcnt2 : countFin 5 (fun j => decide (j = 0 ∨ j = 2)) = 2 := by decide
      omega
  have hu2_le : util (d0 2) 2 zm ≤ 3 := by
    rw [hd0_2]; unfold util; cases zm 2 with
    | none => dsimp only; omega
    | some c =>
      dsimp only; have := b2n_le_one (decide (c = 1))
      have hc : countFin 5 (fun j => decide (j ≠ 2 ∧ zm j = some c) && decide (j = 0 ∨ j = 1 ∨ j = 2)) ≤
                countFin 5 (fun j => decide (j = 0 ∨ j = 1)) := by
        apply countFin_le; intro j hj; simp at hj ⊢
        rcases hj.2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hj.1.1
      have hcnt2 : countFin 5 (fun j => decide (j = 0 ∨ j = 1)) = 2 := by decide
      omega
  have hu3_le : util (d0 3) 3 zm ≤ 2 := by
    rw [hd0_3]; unfold util; cases zm 3 with
    | none => dsimp only; omega
    | some c =>
      dsimp only; have := b2n_le_one (decide (c = 0))
      have hc : countFin 5 (fun j => decide (j ≠ 3 ∧ zm j = some c) && decide (j = 3 ∨ j = 4)) ≤
                countFin 5 (fun j => decide (j = 4)) := by
        apply countFin_le; intro j hj; simp at hj ⊢
        rcases hj.2 with rfl | rfl
        · exact absurd rfl hj.1.1
        · rfl
      rw [countFin_ite_eq] at hc; omega
  have hu4_le : util (d0 4) 4 zm ≤ 2 := by
    rw [hd0_4]; unfold util; cases zm 4 with
    | none => dsimp only; omega
    | some c =>
      dsimp only; have := b2n_le_one (decide (c = 0))
      have hc : countFin 5 (fun j => decide (j ≠ 4 ∧ zm j = some c) && decide (j = 3 ∨ j = 4)) ≤
                countFin 5 (fun j => decide (j = 3)) := by
        apply countFin_le; intro j hj; simp at hj ⊢
        rcases hj.2 with rfl | rfl
        · rfl
        · exact absurd rfl hj.1.1
      rw [countFin_ite_eq] at hc; omega
  have hzm0 : zm 0 = some 1 := by
    apply Classical.byContradiction; intro hne
    have h1 : util (d0 1) 1 zm ≤ 2 := by
      rw [hd0_1]; unfold util; cases zm 1 with
      | none => dsimp only; omega
      | some c =>
        dsimp only
        by_cases hc1 : c = 1
        · subst hc1
          have hc : countFin 5 (fun j => decide (j ≠ 1 ∧ zm j = some 1) && decide (j = 0 ∨ j = 1 ∨ j = 2)) ≤
                    countFin 5 (fun j => decide (j = 2)) := by
            apply countFin_le; intro j hj; simp at hj ⊢
            rcases hj.2 with rfl | rfl | rfl
            · exact absurd hj.1.2 hne
            · exact absurd rfl hj.1.1
            · rfl
          rw [countFin_ite_eq] at hc; have := b2n_le_one (decide ((1 : Fin 2) = 1)); omega
        · simp only [hc1, decide_false, b2n_false, Nat.zero_add]
          have hc : countFin 5 (fun j => decide (j ≠ 1 ∧ zm j = some c) && decide (j = 0 ∨ j = 1 ∨ j = 2)) ≤
                    countFin 5 (fun j => decide (j = 0 ∨ j = 2)) := by
            apply countFin_le; intro j hj; simp at hj ⊢
            rcases hj.2 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd rfl hj.1.1
            · exact Or.inr rfl
          have hcnt2 : countFin 5 (fun j => decide (j = 0 ∨ j = 2)) = 2 := by decide
          omega
    have h2 : util (d0 2) 2 zm ≤ 2 := by
      rw [hd0_2]; unfold util; cases zm 2 with
      | none => dsimp only; omega
      | some c =>
        dsimp only
        by_cases hc1 : c = 1
        · subst hc1
          have hc : countFin 5 (fun j => decide (j ≠ 2 ∧ zm j = some 1) && decide (j = 0 ∨ j = 1 ∨ j = 2)) ≤
                    countFin 5 (fun j => decide (j = 1)) := by
            apply countFin_le; intro j hj; simp at hj ⊢
            rcases hj.2 with rfl | rfl | rfl
            · exact absurd hj.1.2 hne
            · rfl
            · exact absurd rfl hj.1.1
          rw [countFin_ite_eq] at hc; have := b2n_le_one (decide ((1 : Fin 2) = 1)); omega
        · simp only [hc1, decide_false, b2n_false, Nat.zero_add]
          have hc : countFin 5 (fun j => decide (j ≠ 2 ∧ zm j = some c) && decide (j = 0 ∨ j = 1 ∨ j = 2)) ≤
                    countFin 5 (fun j => decide (j = 0 ∨ j = 1)) := by
            apply countFin_le; intro j hj; simp at hj ⊢
            rcases hj.2 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hj.1.1
          have hcnt2 : countFin 5 (fun j => decide (j = 0 ∨ j = 1)) = 2 := by decide
          omega
    omega
  have hzm4 : zm 4 = some 0 := by
    apply Classical.byContradiction; intro hne
    have h3 : util (d0 3) 3 zm ≤ 1 := by
      rw [hd0_3]; unfold util; cases zm 3 with
      | none => dsimp only; omega
      | some c =>
        dsimp only
        by_cases hc0 : c = 0
        · subst hc0
          have hc : countFin 5 (fun j => decide (j ≠ 3 ∧ zm j = some 0) && decide (j = 3 ∨ j = 4)) = 0 := by
            rw [countFin_eq_zero_iff]; intro j
            by_cases hj4 : j = 4
            · subst hj4; simp [hne]
            · by_cases hj3 : j = 3
              · subst hj3; simp
              · simp [hj3, hj4]
          rw [hc, Nat.add_zero]; exact b2n_le_one _
        · simp only [hc0, decide_false, b2n_false, Nat.zero_add]
          have hc : countFin 5 (fun j => decide (j ≠ 3 ∧ zm j = some c) && decide (j = 3 ∨ j = 4)) ≤
                    countFin 5 (fun j => decide (j = 4)) := by
            apply countFin_le; intro j hj; simp at hj ⊢
            rcases hj.2 with rfl | rfl
            · exact absurd rfl hj.1.1
            · rfl
          rw [countFin_ite_eq] at hc; exact hc
    have h4 : util (d0 4) 4 zm ≤ 1 := by
      rw [hd0_4]; unfold util; cases h : zm 4 with
      | none => dsimp only; omega
      | some c =>
        dsimp only
        have hc0 : c ≠ 0 := fun heq => hne (heq ▸ h)
        simp only [hc0, decide_false, b2n_false, Nat.zero_add]
        have hc : countFin 5 (fun j => decide (j ≠ 4 ∧ zm j = some c) && decide (j = 3 ∨ j = 4)) ≤
                  countFin 5 (fun j => decide (j = 3)) := by
          apply countFin_le; intro j hj; simp at hj ⊢
          rcases hj.2 with rfl | rfl
          · rfl
          · exact absurd rfl hj.1.1
        rw [countFin_ite_eq] at hc; exact hc
    omega
  have hu_truth : util vtMax52 0 zm = 0 := by
    unfold util; rw [hzm0]; dsimp only
    rw [show vtMax52.p 1 = false from rfl, b2n_false, Nat.zero_add, countFin_eq_zero_iff]; intro j
    by_cases hj4 : j = 4
    · subst hj4; simp [hzm4]
    · simp [vtMax52, hj4]
  -- Step 2: Contradict util vtMax52 0 (Mmax (updateProfile d_minus' 0 diMax52)) = 0!
  let d' := updateProfile d_minus' 0 diMax52
  let z' := Mmax d'
  have hdi' : d' 0 = diMax52 := by simp [d', updateProfile]
  have hopt' : ∀ w, SW d' w ≤ SW d' z' := fun w => Mmax_optimal d' w
  have hu'0 : util vtMax52 0 z' = 0 := by change util vtMax52 0 z' ≤ util vtMax52 0 zm at hle; omega
  have hz'0_some : (z' 0).isSome = true := by
    cases hz0' : z' 0 with
    | some _ => rfl
    | none =>
      have ⟨_, hw⟩ := void_implies_zero_val (by omega) d' 0 z' hopt' hz0'
      have := hw 4 (by decide); rw [hdi'] at this; simp [diMax52] at this
  cases hz0' : z' 0 with
  | none => rw [hz0'] at hz'0_some; cases hz'0_some
  | some a =>
    have hz'4_some : (z' 4).isSome = true :=
      friend_not_void d' 0 a z' hopt' hz0' 4 (by decide) (by rw [hdi']; rfl)
    cases hz4' : z' 4 with
    | none => rw [hz4'] at hz'4_some; cases hz'4_some
    | some b =>
      have hba : b ≠ a := by
        intro heq; subst heq
        have hpos : 0 < util vtMax52 0 z' := by
          unfold util; rw [hz0']; dsimp only
          have : 0 < countFin 5 (fun j => decide (j ≠ 0 ∧ z' j = some b) && vtMax52.w j) :=
            countFin_pos_of_exists _ 4 (by simp [hz4', vtMax52])
          omega
        omega
      have hsw_le : SW d' z' ≤ SW d' (moveCoalition z' b a) :=
        SW_moveCoalition_into_allFriend d' 0 b a hba
          (fun j hj => by rw [hdi']; simp [diMax52, hj]) z' hz0'
      have hopt_mc := hopt' (moveCoalition z' b a)
      have hdp_gt : doublePairs z' < doublePairs (moveCoalition z' b a) :=
        doublePairs_moveCoalition_gt z' b a hba 0 4 hz0' hz4'
      exact Mmax_not_better d' (moveCoalition z' b a)
        (Or.inr (Or.inl ⟨by change SW d' (moveCoalition z' b a) = SW d' z'; omega, hdp_gt⟩))

end BinaryASGASP

-- Axiom Audit
#print axioms BinaryASGASP.Mstar_is_optimal
#print axioms BinaryASGASP.Mstar_is_NOM
#print axioms BinaryASGASP.exists_optimal_NOM_binary_ASGASP
#print axioms BinaryASGASP.lex_not_nom_4_2
#print axioms BinaryASGASP.max_pairs_not_nom_5_2
#check BinaryASGASP.Mstar_is_optimal
#check BinaryASGASP.Mstar_is_NOM
#check BinaryASGASP.exists_optimal_NOM_binary_ASGASP
#check BinaryASGASP.lex_not_nom_4_2
#check BinaryASGASP.max_pairs_not_nom_5_2
#check BinaryASGASP.optimal_nom_cond1
#print axioms BinaryASGASP.optimal_nom_cond1
#check BinaryASGASP.Mlex_optimal
#print axioms BinaryASGASP.Mlex_optimal
#check BinaryASGASP.Mmax_optimal
#print axioms BinaryASGASP.Mmax_optimal
