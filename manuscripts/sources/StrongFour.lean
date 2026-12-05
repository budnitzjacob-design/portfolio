import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace StrongFour
open Finset
abbrev Axis := Fin 4
abbrev Pos := Axis → Fin 3
abbrev Cell := Fin 81

def digit (x : Cell) (i : Axis) : Fin 3 := ⟨x.val / 3^(3-i.val) % 3, Nat.mod_lt _ (by decide)⟩
def code (x : Pos) : Cell := ⟨(27*(x 0).val + 9*(x 1).val + 3*(x 2).val + (x 3).val)%81, Nat.mod_lt _ (by decide)⟩
private theorem decode (x : Pos) : digit (code x) = x := by
  funext i
  fin_cases i <;> apply Fin.ext <;> simp [digit, code] <;> omega
private theorem digits_inj : Function.Injective digit := by
  intro x y h
  have aux : ∀ z : Cell, code (digit z) = z := by decide +kernel
  rw [← aux x, ← aux y, h]

def near (x y : Fin 3) : Prop := x.val ≤ y.val+1 ∧ y.val ≤ x.val+1
instance (x y : Fin 3) : Decidable (near x y) := inferInstanceAs (Decidable (_ ∧ _))
def localAdj (x y : Cell) : Prop := x ≠ y ∧ ∀ i, near (digit x i) (digit y i)
instance (x y : Cell) : Decidable (localAdj x y) := inferInstanceAs (Decidable (_ ∧ _))

/-- The irreversible threshold closure is the intersection of all closed supersets. -/
def Closed {V : Type} (A : V → V → Prop) (r : ℕ) (P : V → Prop) : Prop :=
  ∀ (v : V) (s : Finset V), r ≤ s.card → (∀ w ∈ s, P w ∧ A w v) → P v
def Fills {V : Type} (A : V → V → Prop) (r : ℕ) (s : Finset V) : Prop :=
  ∀ P, Closed A r P → (∀ w ∈ s, P w) → ∀ w, P w

def seeds : Finset Cell := {16,19,20,23,25,28,29,37,43,46,48,49,50,55,61}
private def seedTime (x : Cell) : Nat := #[13,11,12,12,10,11,13,12,13,11,6,7,9,3,4,12,0,11,13,0,0,11,5,0,13,0,12,12,0,0,11,8,9,12,11,12,10,0,6,7,1,2,11,0,10,12,0,8,0,0,0,12,10,11,13,0,12,12,11,11,13,0,13,12,10,11,11,9,10,12,12,12,14,12,13,13,11,12,14,12,13][x.val]!
private def faceTime (i : Axis) (t : Fin 3) (x : Cell) : ℕ :=
  let a := (digit x i).val
  let b := t.val
  if a = b then 0 else 1 + 4*(max a b - min a b) +
    ((univ : Finset Axis).filter fun j => j ≠ i ∧ digit x j ≠ 1).card

private def predecessors (rank : Cell → ℕ) (v : Cell) : Finset Cell :=
  univ.filter fun w => rank w < rank v ∧ localAdj w v

set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
private theorem seed_count : ∀ x : Cell, x ∈ seeds ∨ 15 ≤ (predecessors seedTime x).card := by
  decide +kernel
private theorem face_count : ∀ (i : Axis) (t : Fin 3) (x : Cell),
    digit x i = t ∨ 15 ≤ (predecessors (faceTime i t) x).card := by
  decide +kernel

private theorem ranked (rank : Cell → ℕ) (P : Cell → Prop) (h : Closed localAdj 15 P)
    (ok : ∀ x, P x ∨ 15 ≤ (predecessors rank x).card) : ∀ x, P x := by
  intro x
  induction x using (measure rank).wf.induction with
  | h v ih =>
    rcases ok v with hv | hv
    · exact hv
    · apply h v (predecessors rank v) hv
      intro w hw
      have e := (Finset.mem_filter.mp hw).2
      exact ⟨ih w e.1,e.2⟩

private theorem local_seed : Fills localAdj 15 seeds := by
  intro P h hs
  exact ranked seedTime P h (fun v => (seed_count v).imp_left (hs v))
private theorem local_face (i : Axis) (t : Fin 3) (P : Cell → Prop) (h : Closed localAdj 15 P)
    (hs : ∀ v, digit v i = t → P v) : ∀ v, P v :=
  ranked (faceTime i t) P h (fun v => (face_count i t v).imp_left (hs v))

/-- A three-vertex path in a factor. Extra edges among its vertices are harmless. -/
structure Triple {V : Type} (G : SimpleGraph V) where
  val : Fin 3 ↪ V
  edge : ∀ i j, near i j → i ≠ j → G.Adj (val i) (val j)

private def mkTriple {V : Type} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) : Triple G where
  val := ⟨![a,b,c], by
    intro i j h
    have hab' := hab.ne
    have hbc' := hbc.ne
    fin_cases i <;> fin_cases j <;> simp_all⟩
  edge := by
    intro i j h he
    change G.Adj (![a,b,c] i) (![a,b,c] j)
    fin_cases i <;> fin_cases j <;> simp_all [near] <;> first | exact hab.symm | exact hbc.symm

private theorem propagate {V : Type} {G : SimpleGraph V} (c : G.Connected)
    {P : V → Prop} {u : V} (hu : P u) (step : ∀ x y, P x → G.Adj x y → P y) (w : V) : P w := by
  have h := (G.reachable_iff_reflTransGen u w).1 (c u w)
  induction h with
  | refl => exact hu
  | tail _ he ih => exact step _ _ ih he

private theorem edge_triple {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Connected) (size : 3 ≤ Fintype.card V) {a b : V} (e : G.Adj a b) :
    ∃ (t : Triple G) (i j : Fin 3), t.val i = a ∧ t.val j = b := by
  classical
  by_cases h : ∃ x, x ≠ b ∧ G.Adj a x
  · obtain ⟨x,hx,ex⟩ := h
    exact ⟨mkTriple ex.symm e hx,1,2,rfl,rfl⟩
  by_cases k : ∃ x, x ≠ a ∧ G.Adj b x
  · obtain ⟨x,hx,ex⟩ := k
    exact ⟨mkTriple e ex (Ne.symm hx),0,1,rfl,rfl⟩
  have inside (w : V) : w = a ∨ w = b := by
    apply propagate c (u := a) (P := fun z => z = a ∨ z = b) (Or.inl rfl) _ w
    rintro x y (rfl | rfl) adj
    · exact Or.inr (by by_contra hn; exact h ⟨y,hn,adj⟩)
    · exact Or.inl (by by_contra hn; exact k ⟨y,hn,adj⟩)
  have inc : (univ : Finset V) ⊆ {a,b} := fun w _ => by simpa using inside w
  have n := card_le_card inc
  rw [card_univ,card_pair e.ne] at n
  omega

private theorem triple_at {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Connected) (size : 3 ≤ Fintype.card V) (a : V) :
    ∃ (t : Triple G) (i : Fin 3), t.val i = a := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b,e⟩ := c.preconnected.exists_adj_of_nontrivial a
  obtain ⟨t,i,_,hi,_⟩ := edge_triple c size e
  exact ⟨t,i,hi⟩

variable {V : Axis → Type}
def strong (G : (i : Axis) → SimpleGraph (V i)) (x y : (i : Axis) → V i) : Prop :=
  x ≠ y ∧ ∀ i, x i = y i ∨ (G i).Adj (x i) (y i)

private def embed {G : (i : Axis) → SimpleGraph (V i)} (b : (i : Axis) → Triple (G i)) :
    Cell ↪ ((i : Axis) → V i) where
  toFun x i := (b i).val (digit x i)
  inj' := by
    intro x y h
    apply digits_inj
    exact funext fun i => (b i).val.injective (congrFun h i)

private theorem pull {G : (i : Axis) → SimpleGraph (V i)} (b : (i : Axis) → Triple (G i))
    {P : ((i : Axis) → V i) → Prop} (h : Closed (strong G) 15 P) :
    Closed localAdj 15 (fun x => P (embed b x)) := by
  intro v s hs hall
  apply h (embed b v) (s.map (embed b)) (by simpa using hs)
  intro y hy
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
  obtain ⟨hp,hn,ha⟩ := hall w hw
  refine ⟨hp,(embed b).injective.ne hn,?_⟩
  intro i
  by_cases he : digit w i = digit v i
  · exact Or.inl (congrArg (b i).val he)
  · exact Or.inr ((b i).edge _ _ (ha i) he)

private def boxPt {G : (i : Axis) → SimpleGraph (V i)} (b : (i : Axis) → Triple (G i))
    (x : Pos) (i : Axis) : V i := (b i).val (x i)

private theorem fill_face {G : (i : Axis) → SimpleGraph (V i)}
    {P : ((i : Axis) → V i) → Prop} (hp : Closed (strong G) 15 P)
    (b : (i : Axis) → Triple (G i)) (i : Axis) (t : Fin 3)
    (hf : ∀ x : Pos, x i = t → P (boxPt b x)) : ∀ x, P (boxPt b x) := by
  have all := local_face i t _ (pull b hp) (fun v hv => hf (digit v) hv)
  intro x
  have h := all (code x)
  change P (boxPt b (digit (code x))) at h
  rwa [decode] at h

private theorem replace_one {G : (i : Axis) → SimpleGraph (V i)} [∀ i, Fintype (V i)]
    (conn : ∀ i, (G i).Connected) (size : ∀ i, 3 ≤ Fintype.card (V i))
    {P : ((i : Axis) → V i) → Prop} (hp : Closed (strong G) 15 P)
    (b : (i : Axis) → Triple (G i)) (hb : ∀ x, P (boxPt b x))
    (i : Axis) (new : Triple (G i)) : ∀ x, P (boxPt (Function.update b i new) x) := by
  classical
  let layer (v : V i) := ∀ x : Pos, P (Function.update (boxPt b x) i v)
  have link (t : Triple (G i)) (x : Pos) :
      boxPt (Function.update b i t) x = Function.update (boxPt b x) i (t.val (x i)) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [boxPt]
    · simp [boxPt,Function.update_of_ne hj]
  have layer0 : layer ((b i).val 0) := by
    intro x
    have eq : Function.update (boxPt b x) i ((b i).val 0) = boxPt b (Function.update x i 0) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [boxPt]
      · simp [boxPt,Function.update_of_ne hj]
    rw [eq];exact hb _
  have step (v w : V i) (hv : layer v) (e : (G i).Adj v w) : layer w := by
    obtain ⟨t,j,k,hj,hk⟩ := edge_triple (conn i) (size i) e
    have full := fill_face hp (Function.update b i t) i j (by
      intro x hx
      rw [link, hx, hj]
      exact hv x)
    intro x
    have h := full (Function.update x i k)
    rw [link] at h
    have eq : Function.update (boxPt b (Function.update x i k)) i (t.val ((Function.update x i k) i)) =
        Function.update (boxPt b x) i w := by
      funext j'
      by_cases ha : j' = i
      · subst j'; simp [hk]
      · simp [boxPt,Function.update_of_ne ha]
    rwa [eq] at h
  intro x
  rw [link]
  exact propagate (conn i) layer0 step _ x

/-- The threshold-15 minimum is 15, for four arbitrary connected factors of order at least 3. -/
theorem minimum_fifteen (G : (i : Axis) → SimpleGraph (V i)) [∀ i, Fintype (V i)]
    (conn : ∀ i, (G i).Connected) (size : ∀ i, 3 ≤ Fintype.card (V i)) :
    (∃ s : Finset ((i : Axis) → V i), s.card = 15 ∧ Fills (strong G) 15 s) ∧
    (∀ s : Finset ((i : Axis) → V i), Fills (strong G) 15 s → 15 ≤ s.card) := by
  classical
  let z (i : Axis) := Classical.choice (conn i).nonempty
  choose b _ _ using fun i => triple_at (conn i) (size i) (z i)
  constructor
  · refine ⟨seeds.map (embed b), by rw [card_map]; decide, ?_⟩
    intro P hp hs w
    have initial := local_seed _ (pull b hp) (fun x hx => hs _ (mem_map.mpr ⟨x,hx,rfl⟩))
    have hb (x : Pos) : P (boxPt b x) := by
      have h := initial (code x)
      change P (boxPt b (digit (code x))) at h
      rwa [decode] at h
    choose c j hj using fun i => triple_at (conn i) (size i) (w i)
    let b1 := Function.update b 0 (c 0)
    let b2 := Function.update b1 1 (c 1)
    let b3 := Function.update b2 2 (c 2)
    let b4 := Function.update b3 3 (c 3)
    have h1 := replace_one conn size hp b hb 0 (c 0)
    have h2 := replace_one conn size hp b1 h1 1 (c 1)
    have h3 := replace_one conn size hp b2 h2 2 (c 2)
    have h4 := replace_one conn size hp b3 h3 3 (c 3) j
    have eq : boxPt b4 j = w := by
      funext i
      fin_cases i <;> simpa [boxPt,b4,b3,b2,b1,Function.update] using hj _
    change P (boxPt b4 j) at h4
    rwa [eq] at h4
  · intro s h
    by_contra! small
    have closed : Closed (strong G) 15 (fun v => v ∈ s) := by
      intro v t ht hh
      have := card_le_card (show t ⊆ s from fun w hw => (hh w hw).1)
      omega
    have all := h _ closed (fun _ => id)
    have sub : seeds.map (embed b) ⊆ s := fun w _ => all w
    have hn := card_le_card sub
    rw [card_map] at hn
    have hs : seeds.card = 15 := by decide
    omega
end StrongFour
