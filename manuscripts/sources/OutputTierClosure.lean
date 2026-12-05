import Mathlib.Data.List.Basic

namespace OTSLClosure

abbrev Lang (α : Type) := List α → Prop

section
variable {α : Type}

/-- Scan an input with the reversal of the preceding input as context. -/
def check (test : List α → α → Prop) (p : List α) : List α → Prop
  | [] => True
  | a :: w => test p a ∧ check test (a :: p) w

/-- A strictly local grammar, presented by its permitted left-context factors
and its permitted right-boundary factors. Short contexts encode left padding. -/
def SL (L : Lang α) : Prop :=
  ∃ k : ℕ, ∃ test : List α → α → Prop, ∃ finish : List α → Prop,
    ∀ w, L w ↔ check (fun p a => test (p.take k) a) [] w ∧ finish (w.reverse.take k)

/-- Keep or erase the current symbol, using only the tier in reverse order. -/
def project (keep : List α → α → Bool) (p : List α) : List α → List α
  | [] => p
  | a :: w => project keep (if keep p a then a :: p else p) w

/-- Graf–Mayer output-only projection, also used by Verbil–Hunter §6.1. -/
def OTSL (L : Lang α) : Prop :=
  ∃ k : ℕ, ∃ keep : List α → α → Bool, ∃ K : Lang α,
    SL K ∧ ∀ w, L w ↔ K ((project (fun p a => keep (p.take k) a) [] w).reverse)

def HasRepeat (w : List α) : Prop := ∃ u a v, w = u ++ a :: a :: v

private theorem project_append (keep : List α → α → Bool) (p u v : List α) :
    project keep p (u ++ v) = project keep (project keep p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih => simp [project, ih]

private theorem check_append (test : List α → α → Prop) (p u v : List α) :
    check test p (u ++ v) ↔
      check test p u ∧ check test (u.reverse ++ p) v := by
  induction u generalizing p with
  | nil => simp [check]
  | cons a u ih => simp [check, ih, and_assoc, List.append_assoc]

private theorem project_id_or_repeat (keep : List α → α → Bool) (p w : List α) :
    project keep p w = w.reverse ++ p ∨
      ∃ w', HasRepeat w' ∧ project keep p w' = project keep p w := by
  induction w generalizing p with
  | nil => exact Or.inl rfl
  | cons a w ih =>
    cases h : keep p a
    · exact Or.inr ⟨a :: a :: w, ⟨[], a, w, rfl⟩, by simp [project, h]⟩
    · rcases ih (a :: p) with hit | ⟨w', ⟨u, b, v, rfl⟩, hc⟩
      · exact Or.inl (by simp [project, h, hit, List.append_assoc])
      · exact Or.inr ⟨a :: (u ++ b :: b :: v), ⟨a :: u, b, v, rfl⟩,
          by simp [project, h, hc]⟩

private theorem project_length (keep : List α → α → Bool) (p w : List α) :
    (project keep p w).length ≤ p.length + w.length := by
  induction w generalizing p with
  | nil => simp [project]
  | cons a w ih =>
    cases h : keep p a <;> simp only [project, h, Bool.false_eq_true,
      ite_false, ite_true, List.length_cons]
    · have := ih p
      omega
    · have := ih (a :: p)
      simp only [List.length_cons] at this
      omega

private theorem project_fixed (keep : List α → α → Bool) (p w : List α) :
    project keep p w = w.reverse ++ p ↔ check (fun u a => keep u a = true) p w := by
  induction w generalizing p with
  | nil => simp [project, check]
  | cons a w ih =>
    cases h : keep p a
    · have hne : project keep p w ≠ w.reverse ++ a :: p := by
        intro he
        have hb := project_length keep p w
        rw [he] at hb
        simp only [List.length_append, List.length_reverse, List.length_cons] at hb
        omega
      simp [project, check, h, hne, List.append_assoc]
    · simpa [project, check, h, List.append_assoc] using ih (a :: p)

private theorem check_combined (test test' : List α → α → Prop) (p w : List α) :
    check (fun u a => test u a ∧ test' u a) p w ↔
      check test p w ∧ check test' p w := by
  induction w generalizing p with
  | nil => simp [check]
  | cons a w ih => simp [check, ih, and_assoc, and_left_comm]

/-- Output locality adds no expressive power on languages rejecting every
word with consecutive copies of the same symbol. -/
theorem duplicateFree_SL {L : Lang α} (ho : OTSL L)
    (hd : ∀ w, L w → ¬ HasRepeat w) : SL L := by
  obtain ⟨j, keep, K, ⟨k, test, finish, hK⟩, hL⟩ := ho
  let g := fun (p : List α) a => keep (p.take j) a
  change ∀ w, L w ↔ K ((project g [] w).reverse) at hL
  have hfix (w : List α) (hw : L w) : project g [] w = w.reverse := by
    rcases project_id_or_repeat g [] w with h | ⟨w', hrep, he⟩
    · simpa using h
    · exfalso
      apply hd w' _ hrep
      exact (hL w').2 (he.symm ▸ (hL w).1 hw)
  have hrecognize (w : List α) : L w ↔ K w ∧
      check (fun p a => g p a = true) [] w := by
    have he : project g [] w = w.reverse ↔ check (fun p a => g p a = true) [] w := by
      simpa using project_fixed g [] w
    exact ⟨fun hw => ⟨by simpa [hfix w hw] using (hL w).1 hw, he.1 (hfix w hw)⟩,
      fun ⟨hk, hc⟩ => (hL w).2 (by simpa [he.2 hc] using hk)⟩
  refine ⟨max k j, fun p a => test (p.take k) a ∧ keep (p.take j) a = true,
    fun p => finish (p.take k), ?_⟩
  intro w
  rw [hrecognize, hK]
  simp only [List.take_take, Nat.min_eq_left (Nat.le_max_left k j), Nat.min_eq_left (Nat.le_max_right k j),
    check_combined, g]
  tauto

theorem sl_OTSL {L : Lang α} (h : SL L) : OTSL L := by
  refine ⟨0, fun _ _ => true, L, h, ?_⟩
  intro w
  have hc (p w : List α) : check (fun _ _ => True) p w := by
    induction w generalizing p with
    | nil => trivial
    | cons a w ih => exact ⟨trivial, ih _⟩
  have he : project (fun _ _ => true) [] w = w.reverse := by
    simpa using (project_fixed (fun _ _ => true) [] w).2 (by simpa using hc [] w)
  simp [he]

theorem duplicateFree_iff {L : Lang α} (hd : ∀ w, L w → ¬ HasRepeat w) :
    OTSL L ↔ SL L :=
  ⟨fun h => duplicateFree_SL h hd, sl_OTSL⟩

end

inductive Letter
  | a | b | c
  deriving DecidableEq

open Letter

def block : List Letter := [c, a, b]

def blocks : ℕ → List Letter
  | 0 => []
  | n + 1 => block ++ blocks n

def word (n : ℕ) : List Letter := b :: blocks n

private theorem blocks_add (m n : ℕ) : blocks (m+n) = blocks m ++ blocks n := by
  induction m with
  | zero => simp [blocks]
  | succ m ih => rw [Nat.succ_add, blocks, ih, blocks, List.append_assoc]

private theorem word_succ (n : ℕ) : word (n+1) = word n ++ block := by
  simp only [word, blocks_add, show blocks 1 = block by rfl, List.cons_append]

private theorem blocks_length (n : ℕ) : (blocks n).length = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [blocks, block, ih]; omega

def shapePair : Option Letter → Letter → Prop
  | none, b => True
  | some b, c => True
  | some c, a => True
  | some a, b => True
  | _, _ => False

def shape : Lang Letter :=
  fun w => check (fun p x => shapePair p.head? x) [] w ∧ w.getLast? = some b

theorem shape_SL : SL shape := by
  refine ⟨1, fun p x => shapePair p.head? x, fun p => p.head? = some b, ?_⟩
  intro w
  have hx (p : List Letter) : (p.take 1).head? = p.head? := by cases p <;> rfl
  simp [shape, hx]

private theorem shape_blocks (p : List Letter) (h : p.head? = some b) (n : ℕ) :
    check (fun p x => shapePair p.head? x) p (blocks n) := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    simp only [blocks, block, List.cons_append, List.nil_append, check]
    simpa [h, shapePair] using ih (b :: a :: c :: p) rfl

private theorem shape_word (n : ℕ) : shape (word n) := by
  constructor
  · change shapePair none b ∧ check (fun p x => shapePair p.head? x) [b] (blocks n)
    exact ⟨trivial, shape_blocks [b] rfl n⟩
  · induction n with
    | zero => rfl
    | succ n ih => simp [word_succ, block, List.getLast?_append]

private theorem shape_no_repeat (w : List Letter) (hw : shape w) : ¬ HasRepeat w := by
  rintro ⟨u, x, v, rfl⟩
  have h := (check_append (fun p x => shapePair p.head? x) [] u (x :: x :: v)).1 hw.1
  have hf := h.2.2.1
  cases x <;> exact hf

def cycleKeep : Option Letter → Letter → Bool
  | none, b => true
  | some a, c => true
  | some c, b => true
  | some b, a => true
  | _, _ => false

def lastB : Lang Letter := fun w => w.getLast? = some b

def readTier : Lang Letter := fun w =>
  lastB ((project (fun p x => cycleKeep p.head? x) [] w).reverse)

theorem readTier_OTSL : OTSL readTier := by
  have hx (p : List Letter) : (p.take 1).head? = p.head? := by cases p <;> rfl
  refine ⟨1, fun p => cycleKeep p.head?, lastB, ?_, by simp [readTier, hx]⟩
  refine ⟨1, fun _ _ => True, fun p => p.head? = some b, ?_⟩
  have ht (w p : List Letter) : check (fun _ _ => True) p w := by
    induction w generalizing p with
    | nil => trivial
    | cons x w ih => exact ⟨trivial, ih _⟩
  intro w
  simp [lastB, hx, ht]

private theorem block_swap (p : List Letter) :
    (p.head? = some a →
      (project (fun p x => cycleKeep p.head? x) p block).head? = some b) ∧
    (p.head? = some b →
      (project (fun p x => cycleKeep p.head? x) p block).head? = some a) := by
  constructor <;> intro hp <;> simp [block, project, hp, cycleKeep]

def cycleRead (n : ℕ) : Option Letter :=
  (project (fun p x => cycleKeep p.head? x) [] (word n)).head?

private theorem parity_read (n : ℕ) :
    cycleRead (2*n) = some b ∧ cycleRead (2*n+1) = some a := by
  have edge (m : ℕ) (h : cycleRead m = some b) : cycleRead (m+1) = some a := by
    rw [cycleRead, word_succ, project_append]
    exact (block_swap _).2 h
  have back (m : ℕ) (h : cycleRead m = some a) : cycleRead (m+1) = some b := by
    rw [cycleRead, word_succ, project_append]
    exact (block_swap _).1 h
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hb := back (2*n+1) ih.2
    have ha := edge (2*n+1+1) hb
    convert And.intro hb ha using 2

def Both : Lang Letter := fun w => readTier w ∧ shape w

private theorem readTier_word (n : ℕ) : readTier (word n) ↔ cycleRead n = some b := by
  simp [readTier, lastB, cycleRead]

private theorem both_even (n : ℕ) : Both (word (2*n)) :=
  ⟨(readTier_word _).2 (parity_read n).1, shape_word _⟩

private theorem not_both_odd (n : ℕ) : ¬ Both (word (2*n+1)) := by
  intro h
  have := (readTier_word _).1 h.1
  rw [(parity_read n).2] at this
  cases this

private theorem suffix_same (k n : ℕ) (hn : k ≤ n) :
    (word (n+1)).reverse.take k = (word n).reverse.take k := by
  have hb : k ≤ (blocks n).reverse.length := by
    simp only [List.length_reverse, blocks_length]
    omega
  have hw : word (n+1) = b :: (block ++ blocks n) := by rfl
  rw [hw, word, List.reverse_cons, List.reverse_cons, List.reverse_append, List.append_assoc]
  rw [List.take_append_of_le_length hb, List.take_append_of_le_length hb]

theorem both_not_SL : ¬ SL Both := by
  rintro ⟨k, test, finish, h⟩
  have he := (h (word (2*(k+1)))).1 (both_even (k+1))
  have hn : 2*(k+1) = (2*k+1)+1 := by omega
  rw [hn, word_succ] at he
  have hc := (check_append _ [] (word (2*k+1)) block).1 he.1
  have hs := suffix_same k (2*k+1) (by omega)
  rw [word_succ] at hs
  exact not_both_odd k ((h _).2 ⟨hc.1, hs ▸ he.2⟩)

/-- Graf's intersection question, with a three-letter witness. -/
theorem not_closed_under_SL_intersection :
    ¬ (∀ U K : Lang Letter, OTSL U → SL K → OTSL (fun w => U w ∧ K w)) := by
  intro closed
  have ho : OTSL Both := closed readTier shape readTier_OTSL shape_SL
  exact both_not_SL (duplicateFree_SL ho (fun w h => shape_no_repeat w h.2))

end OTSLClosure
