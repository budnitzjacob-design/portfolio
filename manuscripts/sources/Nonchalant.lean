import Std

namespace Nonchalant

inductive Letter where | one | two | three
  deriving DecidableEq, BEq
open Letter
abbrev Word := List Letter

/-- All positive half-lengths fitting in this suffix. -/
def startsSquare (w : Word) : Bool :=
  (List.range (w.length / 2)).any fun j =>
    let k := j + 1
    w.take k == (w.drop k).take k

def squareFree : Word → Bool
  | [] => true
  | a :: w => !startsSquare (a :: w) && squareFree w

def insertLetter (w : Word) (i : Nat) (a : Letter) : Word :=
  w.take i ++ a :: w.drop i

def letters : List Letter := [one, two, three]

/-- Gaps from the right end to the left end, letters in increasing order. -/
def successor (w : Word) : Option Word :=
  ((List.range (w.length + 1)).reverse.flatMap fun i =>
    letters.map (insertLetter w i)).find? squareFree

/-- Number of distinct legal words obtained by insertion at an internal gap. -/
def internalPotential (w : Word) : Nat :=
  (((List.range (w.length - 1)).flatMap fun i =>
    letters.map (insertLetter w (i + 1))).filter squareFree).eraseDups.length

def infiniteFrom (w : Word) : Prop :=
  ∃ f : Nat → Word, f 0 = w ∧ ∀ n, successor (f n) = some (f (n+1))

def conjectureTernary : Prop :=
  ∀ w : Word, squareFree w = true → 2 < internalPotential w → infiniteFrom w

def seed : Word :=
  [three, one, two, three, two, one, three, two, three, one, two, one, three, one, two, three, two, one, three, two, three, one, three, two, one, two, three, two, one, three, two, three, one, two, one, three, one, two, three, two, one, three, two]
def w1 := seed ++ [three]
def w2 := w1 ++ [one]
def w3 := w2 ++ [two]
def w4 := w3 ++ [one]
def terminal := one :: w4

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem seedFree : squareFree seed = true := by decide +kernel
theorem seedPotential : internalPotential seed = 3 := by decide +kernel
theorem step0 : successor seed = some w1 := by decide +kernel
theorem step1 : successor w1 = some w2 := by decide +kernel
theorem step2 : successor w2 = some w3 := by decide +kernel
theorem step3 : successor w3 = some w4 := by decide +kernel
theorem step4 : successor w4 = some terminal := by decide +kernel
theorem stopped : successor terminal = none := by decide +kernel

theorem counterexample : ¬ conjectureTernary := by
  intro h
  obtain ⟨f, h0, hf⟩ := h seed seedFree (by rw [seedPotential]; decide)
  have advance {n : Nat} {a b : Word} (ha : f n = a)
      (hb : successor a = some b) : f (n+1) = b := by
    have eqn := hf n
    rw [ha, hb] at eqn
    exact (Option.some.inj eqn).symm
  have h5 := advance (advance (advance (advance (advance h0 step0) step1) step2) step3) step4
  have imposs := hf 5
  rw [show f 5 = terminal from h5, stopped] at imposs
  contradiction

end Nonchalant
