/-
  Cuba | A Limited Strike
  Political satire · 28 December 2026

  A fictional White House briefing, formalized in Lean 4.
  The reporter has been granted one follow-up question.
-/

namespace WhiteHouse

structure Briefing where
  strikesOnCuba : Nat
  strikesInThisBriefing : Nat

def limited (b : Briefing) : Prop :=
  b.strikesInThisBriefing ≤ 1

def anotherLimitedStrike (b : Briefing) : Briefing :=
  ⟨b.strikesOnCuba + 1, 1⟩

def campaign : Nat → Briefing
  | 0 => ⟨0, 0⟩
  | n + 1 => anotherLimitedStrike (campaign n)

-- REPORTER: Is there a limit?
theorem yes (n : Nat) : limited (campaign n) := by
  cases n <;> simp [limited, campaign, anotherLimitedStrike]

-- REPORTER: On the number of strikes?
theorem no (limit : Nat) :
    ∃ n, limited (campaign n) ∧ (campaign n).strikesOnCuba > limit := by
  have tally (n : Nat) : (campaign n).strikesOnCuba = n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  exact ⟨limit + 1, yes _, by rw [tally]; exact Nat.lt_succ_self _⟩

-- The reporter's credentials have been revoked.
end WhiteHouse
