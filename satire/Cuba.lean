/-
  Cuba Invasion Lean Formalization
  Political satire · 28 December 2026

  A fictional White House briefing, formalized in Lean 4.
  The reporter has been granted one follow-up question.
-/

namespace WhiteHouse

-- Historical input, separate from the fictional campaign below.
-- Reuters, 28 December 2026, “US hit military targets in Cuba, says Trump”
-- https://uk.marketscreener.com/news/us-hit-military-targets-in-cuba-says-trump-ce7959dbdf8aff26
inductive Country where | USA | Cuba
open Country

structure Airstrike where
  attacker : Country
  target : Country

def recordDec28 : List Airstrike := [⟨USA, Cuba⟩]

def attacked (a b : Country) : Prop := ⟨a, b⟩ ∈ recordDec28

-- REPORTER: Has the US attacked Cuba?
-- PRESS SECRETARY: We prefer the term “precision strike.”
theorem the_US_has_attacked_Cuba : attacked USA Cuba := by
  exact List.Mem.head _

-- The kernel has declined the proposed wording change.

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
