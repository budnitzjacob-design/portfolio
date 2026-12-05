import Mathlib.Data.List.Chain

namespace Hao31

/-- The two properties of a position that are relevant to validating stress. -/
structure Site where
  marked : Bool
  eligible : Bool

def bad (s : Site) : Bool := s.marked && !s.eligible

def nextBad (ss : List Site) : Bool :=
  (ss.head?).any bad

def noMarks (ss : List Site) : Prop :=
  ∀ s ∈ ss, s.marked = false

/-- The unique mark, if any, is exactly at the first eligible position. -/
def Earliest : List Site → Prop
  | [] => True
  | s :: ss => if s.eligible then s.marked = true ∧ noMarks ss
    else s.marked = false ∧ Earliest ss

/-- The bigram grammar accepts the empty word or a marked symbol followed
by any number of unmarked symbols. -/
def TierAccept : List Site → Prop
  | [] => True
  | s :: ss => s.marked = true ∧ noMarks ss

/-- Keep every marked or eligible symbol, and the predecessor of every
ineligible mark. The initial ineligible mark is handled separately. -/
def ordinary : List Site → List Site
  | [] => []
  | s :: ss => if s.marked || s.eligible || nextBad ss then
      s :: ordinary ss
    else ordinary ss

def projection : List Site → List Site
  | a :: b :: bs =>
      if bad a && !b.marked then b :: ordinary bs
      else ordinary (a :: b :: bs)
  | ss => ordinary ss

private theorem noMarks_cons (s : Site) (ss : List Site) :
    noMarks (s :: ss) ↔ s.marked = false ∧ noMarks ss := by
  simp [noMarks]

private theorem ordinary_noMarks (ss : List Site) :
    noMarks (ordinary ss) ↔ noMarks ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases hm : s.marked <;>
      simp only [ordinary, hm, Bool.false_or, Bool.true_or, ite_true]
    · split <;> simp [noMarks_cons, hm, ih]
    · simp [noMarks_cons, hm]

private theorem ordinary_correct (ss : List Site) (h : nextBad ss = false) :
    TierAccept (ordinary ss) ↔ Earliest ss := by
  induction ss with
  | nil => simp [ordinary, TierAccept, Earliest]
  | cons s ss ih =>
    cases he : s.eligible <;> cases hm : s.marked
    · cases hb : nextBad ss
      · simpa [ordinary, TierAccept, Earliest, he, hm, hb] using ih hb
      · have fails : ¬ Earliest ss := by
          cases ss with
          | nil => simp [nextBad] at hb
          | cons t ts =>
            cases hm' : t.marked <;> cases he' : t.eligible <;>
              simp_all [nextBad, bad, Earliest]
        simp [ordinary, TierAccept, Earliest, he, hm, hb, fails]
    · simp [nextBad, bad, he, hm] at h
    · simp [ordinary, TierAccept, Earliest, he, hm]
    · simp [ordinary, TierAccept, Earliest, he, hm, ordinary_noMarks]

/-- Deleting by the local rule is equivalent to the direct stress check.
The hypothesis is only used on singleton words. -/
theorem projection_correct (ss : List Site)
    (single : ∀ a, ss = [a] → a.eligible = true) :
    TierAccept (projection ss) ↔ Earliest ss := by
  cases ss with
  | nil => simp [projection, ordinary, TierAccept, Earliest]
  | cons a tail =>
    cases tail with
    | nil =>
      have he := single a rfl
      exact ordinary_correct [a] (by simp [nextBad, bad, he])
    | cons b bs =>
      cases ha : bad a
      · simpa [projection, ha] using ordinary_correct (a :: b :: bs) (by simp [nextBad, ha])
      · have hm : a.marked = true := by
          cases h : a.marked <;> simp_all [bad]
        have he : a.eligible = false := by
          cases h : a.eligible <;> simp_all [bad]
        cases hb : b.marked
        · simp [projection, ha, hb, TierAccept, Earliest, he, hm]
        · simp [projection, ha, hb, TierAccept, Earliest, he, hm, ordinary,
            ordinary_noMarks, noMarks_cons]

end Hao31

namespace Hao31

variable {α β : Type}

/-- A suffix-state transducer with accumulated output and a residual computation.
Equal last input blocks give the same residual function. -/
def InputStrictlyLocal (f : List α → List β) : Prop :=
  ∃ k : ℕ, ∃ emitted : List α → List β, ∃ run : List α → List α → List β,
    ∀ u v, f (u ++ v) = emitted u ++ run (u.reverse.take k) v

/-- The context is the reversed prefix, current symbol, and remaining suffix. -/
def scan (rule : List α → α → List α → List β) (past : List α) :
    List α → List β
  | [] => []
  | a :: future => rule past a future ++ scan rule (a :: past) future

def window (l r : ℕ) (rule : List α → α → List α → List β)
    (past : List α) (a : α) (future : List α) : List β :=
  rule (past.take l) a (future.take r)

private theorem scan_state (rule : List α → α → List α → List β)
    (l r : ℕ) (p q v : List α) (h : p.take l = q.take l) :
    scan (window l r rule) p v = scan (window l r rule) q v := by
  induction v generalizing p q with
  | nil => rfl
  | cons a v ih =>
    have hs : (a :: p).take l = (a :: q).take l := by
      cases l with
      | zero => rfl
      | succ l =>
        have := congrArg (List.take l) h
        simpa [List.take_take, Nat.min_eq_left (Nat.le_succ l)] using this
    simp [scan, window, h, ih _ _ hs]

private def emitPrefix (l r : ℕ) (rule : List α → α → List α → List β)
    (past : List α) : List α → List β
  | [] => []
  | a :: v => if r ≤ v.length then
      window l r rule past a v ++ emitPrefix l r rule (a :: past) v
    else []

private theorem scan_split (l r : ℕ) (rule : List α → α → List α → List β)
    (past u v : List α) :
    scan (window l r rule) past (u ++ v) =
      emitPrefix l r rule past u ++
      scan (window l r rule) ((u.take (u.length - r)).reverse ++ past)
        (u.drop (u.length - r) ++ v) := by
  induction u generalizing past with
  | nil => simp [emitPrefix]
  | cons a u ih =>
    by_cases h : r ≤ u.length
    · have hn : (a :: u).length - r = u.length - r + 1 := by simp; omega
      have ht : (u ++ v).take r = u.take r := List.take_append_of_le_length h
      simp only [hn, List.take_succ_cons, List.drop_succ_cons, List.reverse_cons,
        List.append_assoc, List.cons_append, List.nil_append, scan, emitPrefix, ite_eq_left h,
        window] at *
      rw [ht]
      simpa [window, List.append_assoc] using congrArg
        ((rule (past.take l) a (u.take r)) ++ ·) (ih (a :: past))
    · have hn : u.length + 1 - r = 0 := by omega
      simp [hn, emitPrefix, h]

/-- Fixed two-sided window rules are input strictly local, even when they
erase symbols. Waiting until the right context is present uses suffix memory. -/
theorem window_isISL (l r : ℕ) (rule : List α → α → List α → List β) :
    InputStrictlyLocal (scan (window l r rule) []) := by
  refine ⟨l+r, emitPrefix l r rule [], ?_, ?_⟩
  · exact fun q v =>
      scan (window l r rule) (q.drop r) ((q.take r).reverse ++ v)
  · intro u v
    rw [scan_split]
    simp only [List.append_nil]
    have htake : ((u.reverse.take (l + r)).take r).reverse =
        u.drop (u.length - r) := by
      rw [List.take_take, Nat.min_eq_left (by omega), List.take_reverse,
        List.reverse_reverse]
    rw [htake]
    congr 1
    apply scan_state
    simp only [← List.drop_reverse, List.take_drop, Nat.add_comm r l,
      List.take_take, Nat.min_self]

end Hao31

namespace Hao31

variable {α β : Type}

private theorem shortened_context (k : ℕ) (u : List α) :
    ((u.reverse.take k).reverse).reverse.take k = u.reverse.take k := by
  simp [List.take_take]

/-- The aligned output syllable of a length-preserving ISL transduction is
determined by a finite left and right window. -/
theorem aligned_window (f : List α → List β)
    (hlen : ∀ w, (f w).length = w.length) (h : InputStrictlyLocal f) :
    ∃ k : ℕ, ∀ u a v,
      (f (u ++ a :: v))[u.length]? =
      (f ((u.reverse.take k).reverse ++ a :: v.take k))[(u.reverse.take k).length]? := by
  obtain ⟨k, emitted, run, H⟩ := h
  have length_split (u : List α) :
      (emitted u).length + (run (u.reverse.take k) []).length = u.length := by
    have ht := congrArg List.length (H u [])
    simpa [hlen] using ht.symm
  have delay (u : List α) :
      (run (u.reverse.take k) []).length ≤ k := by
    have hh := length_split ((u.reverse.take k).reverse)
    rw [shortened_context, List.length_reverse, List.length_take] at hh
    omega
  have crop (u : List α) (a : α) (v : List α) :
      (f (u ++ a :: v))[u.length]? = (f (u ++ a :: v.take k))[u.length]? := by
    by_cases hshort : v.length ≤ k
    · rw [List.take_of_length_le hshort]
    let p := u ++ a :: v.take k
    have hsplit : u ++ a :: v = p ++ v.drop k := by
      simp [p, List.append_assoc]
    have hix : u.length < (emitted p).length := by
      have hsum := length_split p
      have hd := delay p
      have hp : p.length = u.length + k + 1 := by
        simp [p, List.length_take, Nat.min_eq_left (by omega : k ≤ v.length)]
        omega
      omega
    rw [hsplit, H, List.getElem?_append_left hix]
    change _ = (f p)[u.length]?
    have he : f p = emitted p ++ run (p.reverse.take k) [] := by simpa using H p []
    rw [he, List.getElem?_append_left hix]
  refine ⟨k, ?_⟩
  intro u a v
  let q := (u.reverse.take k).reverse
  have hq : q.reverse.take k = u.reverse.take k := shortened_context k u
  have hu := length_split u
  have hqLen := length_split q
  rw [hq] at hqLen
  rw [crop, H, List.getElem?_append_right (by omega)]
  have hqLength : (u.reverse.take k).length = q.length := by simp [q]
  simp only [hqLength]
  change _ = (f (q ++ a :: v.take k))[q.length]?
  rw [H, List.getElem?_append_right (by omega), hq]
  congr 1
  omega

end Hao31

namespace Hao31

variable {α : Type}

abbrev Marked (α : Type) := α × Bool
abbrev Eligibility (α : Type) := List (Marked α) → Marked α → List (Marked α) → Bool

def site (e : Eligibility α) (past : List (Marked α)) (a : Marked α)
    (future : List (Marked α)) : Site :=
  ⟨a.2, e past a future⟩

def tag (e : Eligibility α) (past : List (Marked α)) : List (Marked α) → List Site
  | [] => []
  | a :: v => site e past a v :: tag e (a :: past) v

def plainKeep (e : Eligibility α) (past : List (Marked α)) (a : Marked α)
    (future : List (Marked α)) : Bool :=
  a.2 || e past a future || nextBad (tag e (a :: past) future)

def keep (e : Eligibility α) (past : List (Marked α)) (a : Marked α)
    (future : List (Marked α)) : Bool :=
  match past, future with
  | [], b :: _ =>
      ! (bad (site e [] a future) && !b.2) && plainKeep e past a future
  | [b], _ =>
      (bad (site e [] b (a :: future)) && !a.2) || plainKeep e past a future
  | _, _ => plainKeep e past a future

def deletion (e : Eligibility α) (p : List (Marked α)) (a : Marked α)
    (v : List (Marked α)) : List (Marked α) :=
  if keep e p a v then [a] else []

theorem deletion_sublist (e : Eligibility α) (p w : List (Marked α)) :
    List.Sublist (scan (deletion e) p w) w := by
  induction w generalizing p with
  | nil => exact .slnil
  | cons a w ih =>
    simp only [scan, deletion]
    split
    · exact .cons_cons a (ih (a :: p))
    · exact .cons a (ih (a :: p))

def accepted (w : List (Marked α)) : Prop :=
  match w with
  | [] => True
  | a :: v => a.2 = true ∧ ∀ b ∈ v, b.2 = false

private theorem noMarks_map (s : List Site) :
    noMarks s ↔ ∀ m ∈ s.map Site.marked, m = false := by
  simp [noMarks]

private theorem accepted_congr {w : List (Marked α)} {ss : List Site}
    (h : w.map Prod.snd = ss.map Site.marked) : accepted w ↔ TierAccept ss := by
  cases w with
  | nil => cases ss <;> simp_all [accepted, TierAccept]
  | cons a w =>
    cases ss with
    | nil => simp at h
    | cons s ss =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [accepted, TierAccept, h.1, noMarks_map]
      rw [← h.2]
      simp

private theorem marks_ordinary (e : Eligibility α) (p w : List (Marked α))
    (hp : 2 ≤ p.length) :
    (scan (deletion e) p w).map Prod.snd =
      (ordinary (tag e p w)).map Site.marked := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    cases p with
    | nil => simp at hp
    | cons b p =>
      cases p with
      | nil => simp at hp
      | cons c p =>
        have h := ih (a :: b :: c :: p) (by simp)
        have hk : keep e (b :: c :: p) a w =
            ((site e (b :: c :: p) a w).marked ||
             (site e (b :: c :: p) a w).eligible || nextBad (tag e (a :: b :: c :: p) w)) := rfl
        simp only [scan, deletion, hk, tag, ordinary, List.map_append]
        split <;> simp [h, site]

private theorem marks_projection (e : Eligibility α) (w : List (Marked α)) :
    (scan (deletion e) [] w).map Prod.snd =
      (projection (tag e [] w)).map Site.marked := by
  cases w with
  | nil => rfl
  | cons a w =>
    cases w with
    | nil =>
      cases hm : a.2 <;> cases he : e [] a [] <;>
        simp [scan, deletion, keep, plainKeep, tag, ordinary, projection, site, nextBad, hm, he]
    | cons b w =>
      have h := marks_ordinary e [b, a] w (by simp)
      cases hm : a.2 <;> cases hn : b.2 <;> cases he : e [] a (b :: w) <;>
        simp [scan, deletion, keep, plainKeep, tag, ordinary, projection, site, bad, nextBad,
          hm, hn, he, h, apply_ite]
      all_goals split <;> simp_all

private theorem tag_single (e : Eligibility α) (p w : List (Marked α)) :
    (tag e p w).length = w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => simp [tag, ih]

theorem scan_recognizes (e : Eligibility α) (w : List (Marked α))
    (hsingle : ∀ a, e [] a [] = true) :
    accepted (scan (deletion e) [] w) ↔ Earliest (tag e [] w) := by
  rw [accepted_congr (marks_projection e w)]
  apply projection_correct
  intro a ha
  have hh := congrArg List.length ha
  rw [tag_single] at hh
  cases w with
  | nil => simp at hh
  | cons b w =>
    cases w with
    | nil =>
      simp only [tag, List.cons.injEq] at ha
      rw [← ha.1]
      exact hsingle b
    | cons c w => simp at hh

def boundedEligibility (k : ℕ) (e : Eligibility α) : Eligibility α :=
  fun p a v => e (p.take k) a (v.take k)

private theorem take_cons_truncated {xs : List β} {a : β} {k n : ℕ} (h : k ≤ n + 1) :
    (a :: xs.take n).take k = (a :: xs).take k := by
  cases k with
  | zero => rfl
  | succ j =>
    simp [List.take_take, Nat.min_eq_left (by omega : j ≤ n)]

private theorem take_two_cons_truncated {xs : List β} {a b : β} {k n : ℕ}
    (h : k ≤ n + 2) :
    (a :: b :: xs.take n).take k = (a :: b :: xs).take k := by
  cases k with
  | zero => rfl
  | succ j =>
    simp [take_cons_truncated (by omega : j ≤ n + 1)]

private theorem take_three_cons_truncated {xs : List β} {a b c : β} {k n : ℕ}
    (h : k ≤ n + 3) :
    (a :: b :: c :: xs.take n).take k = (a :: b :: c :: xs).take k := by
  cases k with
  | zero => rfl
  | succ j =>
    simp [take_two_cons_truncated (by omega : j ≤ n + 2)]

set_option linter.unusedSimpArgs false in
private theorem deletion_window (k : ℕ) (e : Eligibility α) :
    deletion (boundedEligibility k e) =
      window (k+2) (k+2) (deletion (boundedEligibility k e)) := by
  funext p a v
  cases p with
  | nil =>
    cases v <;>
      simp (disch := omega) [deletion, window, keep, plainKeep, tag, site, bad, nextBad,
        boundedEligibility, take_cons_truncated, take_two_cons_truncated, take_three_cons_truncated, List.take_take, Nat.min_eq_left]
  | cons c p =>
    cases p <;> cases v <;>
      simp (disch := omega) [deletion, window, keep, plainKeep, tag, site, bad, nextBad,
        boundedEligibility, take_cons_truncated, take_two_cons_truncated, take_three_cons_truncated, List.take_take, Nat.min_eq_left]

theorem projection_isISL (k : ℕ) (e : Eligibility α) :
    InputStrictlyLocal (scan (deletion (boundedEligibility k e)) []) := by
  exact (deletion_window k e).symm ▸
    window_isISL (k+2) (k+2) (deletion (boundedEligibility k e))

end Hao31

namespace Hao31

variable {α : Type}

abbrev BoundaryAlphabet (α : Type) := Sum Bool (Marked α)

def padded (w : List (Marked α)) : List (BoundaryAlphabet α) :=
  Sum.inl false :: (w.map Sum.inr ++ [Sum.inl true])

def permit : BoundaryAlphabet α → BoundaryAlphabet α → Prop
  | .inl false, .inl true => True
  | .inl false, .inr b => b.2 = true
  | .inr _, .inl true => True
  | .inr _, .inr b => b.2 = false
  | _, _ => False

private theorem chain_tail (a : Marked α) (w : List (Marked α)) :
    (List.IsChain permit (Sum.inr a :: (w.map Sum.inr ++ [Sum.inl true]))) ↔
      ∀ b ∈ w, b.2 = false := by
  induction w generalizing a with
  | nil => simp [permit]
  | cons b w ih => simp [List.isChain_cons_cons, ih, permit]

theorem accepted_iff_factors (w : List (Marked α)) :
    accepted w ↔ List.IsChain permit (padded w) := by
  cases w with
  | nil => simp [accepted, padded, permit]
  | cons a w => simp [accepted, padded, List.isChain_cons_cons, permit, chain_tail]

/-- Source-alphabet deleting projection, with a fixed permitted-bigram relation
on the projection padded by distinct left and right boundaries. -/
def InputTierStrictlyTwoLocal (L : List (Marked α) → Prop) : Prop :=
  ∃ π : List (Marked α) → List (Marked α), InputStrictlyLocal π ∧
    (∀ w, List.Sublist (π w) w) ∧
    ∃ allow : BoundaryAlphabet α → BoundaryAlphabet α → Prop,
      ∀ w, L w ↔ List.IsChain allow (padded (π w))

/-- Preserve only the first positive flag on level two. -/
def firstStress : List (Marked α) → List (Marked α)
  | [] => []
  | a :: w =>
    if a.2 then a :: w.map (fun b => (b.1, false))
    else a :: firstStress w

private theorem firstStress_letters (w : List (Marked α)) :
    (firstStress w).map Prod.fst = w.map Prod.fst := by
  induction w with
  | nil => rfl
  | cons a w ih => cases h : a.2 <;> simp [firstStress, h, ih, Function.comp_def]

def combine (a b : Marked α) : Site := ⟨a.2, b.2⟩

private theorem zip_noMarks (w q : List (Marked α))
    (h : w.map Prod.fst = q.map Prod.fst) :
    noMarks (List.zipWith combine w q) ↔ w = q.map (fun b => (b.1, false)) := by
  induction w generalizing q with
  | nil => cases q <;> simp_all [noMarks]
  | cons a w ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.zipWith_cons_cons, noMarks_cons, combine, List.map_cons,
        List.cons.injEq, ih q h.2]
      cases a
      cases b
      simp_all

private theorem zip_earliest (w q : List (Marked α))
    (h : w.map Prod.fst = q.map Prod.fst) :
    Earliest (List.zipWith combine w q) ↔ w = firstStress q := by
  induction w generalizing q with
  | nil => cases q <;> simp_all [Earliest, firstStress]
  | cons a w ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.map_cons, List.cons.injEq] at h
      cases he : b.2 <;> cases hm : a.2 <;>
        simp [List.zipWith_cons_cons, Earliest, firstStress, combine, he, hm,
          ih q h.2, zip_noMarks w q h.2, Prod.ext_iff, h.1]

private theorem tag_index (e : Eligibility α) (p u : List (Marked α)) (a : Marked α)
    (v : List (Marked α)) :
    (tag e p (u ++ a :: v))[u.length]? = some (site e (u.reverse ++ p) a v) := by
  induction u generalizing p with
  | nil => rfl
  | cons b u ih => simpa [tag, List.append_assoc] using ih (b :: p)

def readEligibility (f : List α → List (Marked α)) :
    Eligibility α :=
  fun p a v =>
    (((f (p.reverse.map Prod.fst ++ a.1 :: v.map Prod.fst))[p.length]?).map Prod.snd).getD false

private theorem tag_eq_zip (f : List α → List (Marked α)) (k : ℕ)
    (hw : ∀ (u : List α) (a : α) (v : List α),
      (f (u ++ a :: v))[u.length]? =
      (f ((u.reverse.take k).reverse ++ a :: v.take k))[(u.reverse.take k).length]?)
    (hletters : ∀ u, (f u).map Prod.fst = u)
    (w : List (Marked α)) :
    tag (boundedEligibility k (readEligibility f)) [] w =
      List.zipWith combine w (f (w.map Prod.fst)) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w.length
  · let u := w.take i
    let v := w.drop (i+1)
    let a := w[i]
    have hu : u.length = i := by simp [u, Nat.min_eq_left (Nat.le_of_lt hi)]
    have hdecomp : w = u ++ a :: v := by
      apply List.take_append_drop i w |>.symm.trans
      congr 1
      exact List.drop_eq_getElem_cons hi
    have fidx : i < (f (w.map Prod.fst)).length := by
      have hh := congrArg List.length (hletters (w.map Prod.fst))
      have hh' : (f (w.map Prod.fst)).length = w.length := by simpa using hh
      omega
    have hsite := tag_index (boundedEligibility k (readEligibility f)) [] u a v
    rw [← hdecomp, hu, List.append_nil] at hsite
    rw [hsite, List.getElem?_zipWith, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem fidx]
    have haligned := hw (u.map Prod.fst) a.1 (v.map Prod.fst)
    have hs : (f (w.map Prod.fst))[i]? =
        (f (((u.reverse.take k).reverse).map Prod.fst ++ a.1 :: (v.take k).map Prod.fst))[(u.reverse.take k).length]? := by
      simp only [List.map_reverse, List.map_take]
      simp only [List.length_map] at haligned
      have hu' : (u.reverse.take k).length = ((u.map Prod.fst).reverse.take k).length := by
        simp [List.length_take]
      rw [hu']
      have hw' : w.map Prod.fst = u.map Prod.fst ++ a.1 :: v.map Prod.fst := by
        rw [hdecomp, List.map_append, List.map_cons]
      simpa only [hw', hu] using haligned
    simp only [site, boundedEligibility, readEligibility, combine, Option.some.injEq, Site.mk.injEq]
    rw [← hs, List.getElem?_eq_getElem fidx]
    exact ⟨rfl, rfl⟩
  · have htag := tag_single (boundedEligibility k (readEligibility f)) [] w
    rw [List.getElem?_eq_none (by omega), List.getElem?_zipWith,
      List.getElem?_eq_none (by omega : w.length ≤ i)]

/-- Hao (2020), Conjecture 31 for a stress system in the sense of Definition 9.
The singleton condition is already sufficient, even if other words lack
a level-two position. The middle layer includes the initial level-one lift. -/
theorem conjecture31 (f : List α → List (Marked α))
    (localMiddle : InputStrictlyLocal f)
    (sameSyllables : ∀ w, (f w).map Prod.fst = w)
    (singletonStress : ∀ a, ((f [a]).head?).any Prod.snd = true) :
    InputTierStrictlyTwoLocal (fun w => ∃ u, firstStress (f u) = w) := by
  have hlen (w : List α) : (f w).length = w.length := by
    simpa using congrArg List.length (sameSyllables w)
  obtain ⟨k, hw⟩ := aligned_window f hlen localMiddle
  let e := boundedEligibility k (readEligibility f)
  refine ⟨scan (deletion e) [], projection_isISL k _, deletion_sublist e [], permit, ?_⟩
  intro w
  rw [← accepted_iff_factors, scan_recognizes e w]
  · rw [tag_eq_zip f k hw sameSyllables,
      zip_earliest _ _ (sameSyllables (w.map Prod.fst)).symm]
    constructor
    · rintro ⟨u, rfl⟩
      rw [firstStress_letters, sameSyllables]
    · exact fun h => ⟨w.map Prod.fst, h.symm⟩
  · intro a
    have hh := singletonStress a.1
    simp only [List.head?_eq_getElem?] at hh
    cases hg : (f [a.1])[0]? <;>
      simp [e, boundedEligibility, readEligibility, hg] at hh ⊢
    exact hh

end Hao31

namespace Hao31

/-- Hao's Definition 9 on a syllable alphabet paired with a primary-stress bit. -/
def IsStressSystem {α : Type} (s : List α → List (Marked α)) : Prop :=
  (∀ u, (s u).map Prod.fst = u) ∧
  (∀ u, u ≠ [] → ((s u).filter Prod.snd).length = 1)

/-- Conjecture 31, with the original assumption that the induced function
is a stress system. Composition with the level-one lift is absorbed into
the middle transduction. The conclusion strengthens I-TSL to tier width two. -/
theorem hao_conjecture31 {α : Type} (middle : List α → List (Marked α))
    (inputLocal : InputStrictlyLocal middle)
    (preservesSyllables : ∀ w, (middle w).map Prod.fst = w)
    (stressSystem : IsStressSystem (firstStress ∘ middle)) :
    InputTierStrictlyTwoLocal (fun w => ∃ u, firstStress (middle u) = w) := by
  refine conjecture31 middle inputLocal preservesSyllables ?_
  intro a
  have hlen : (middle [a]).length = 1 := by
    simpa using congrArg List.length (preservesSyllables [a])
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen
  have hmark := stressSystem.2 [a] (by simp)
  simp only [Function.comp_apply, hb, firstStress, List.map_nil] at hmark
  rw [hb]
  cases h : b.2 <;> simp_all

end Hao31

namespace Hao31

/-- Initialization and relabeling of grid symbols are letter maps. Restricting
the middle rule to initialized inputs preserves its suffix-state locality. -/
theorem InputStrictlyLocal.letterMaps {α β γ δ : Type} {f : List β → List γ}
    (hf : InputStrictlyLocal f) (lift : α → β) (lower : γ → δ) :
    InputStrictlyLocal (fun w => (f (w.map lift)).map lower) := by
  obtain ⟨k, emitted, tail, h⟩ := hf
  refine ⟨k, fun u => (emitted (u.map lift)).map lower,
    fun r v => (tail (r.map lift) (v.map lift)).map lower, ?_⟩
  intro u v
  simp [h, List.map_reverse, List.map_take]

/-- A presentation of Conjecture 31 with the symbol-by-symbol initial lift
and the level-two decoding made explicit. -/
theorem hao_conjecture31_grid {α β γ : Type} (lift : α → β)
    (middle : List β → List γ) (readLevelTwo : γ → Marked α)
    (inputLocal : InputStrictlyLocal middle)
    (preservesSyllables : ∀ w : List α, ((middle (w.map lift)).map readLevelTwo).map Prod.fst = w)
    (stressSystem :
      IsStressSystem (fun (w : List α) => firstStress ((middle (w.map lift)).map readLevelTwo))) :
    InputTierStrictlyTwoLocal
      (fun w => ∃ u : List α, firstStress ((middle (u.map lift)).map readLevelTwo) = w) :=
  hao_conjecture31 _ (inputLocal.letterMaps lift readLevelTwo) preservesSyllables stressSystem

end Hao31
