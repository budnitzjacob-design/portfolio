import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace StrongAll
open Finset
abbrev Pos (n : ℕ) := Fin n → Fin 3
def near (x y : Fin 3) : Prop := x.val ≤ y.val+1 ∧ y.val ≤ x.val+1
instance (x y : Fin 3) : Decidable (near x y) := inferInstanceAs (Decidable (_ ∧ _))
def closePt {n} (x y : Pos n) := ∀ i, near (x i) (y i)
def adj {n} (x y : Pos n) := x ≠ y ∧ closePt x y

def Closed {V : Type} (A : V → V → Prop) (r : ℕ) (P : V → Prop) : Prop :=
  ∀ (v : V) (s : Finset V), r ≤ s.card → (∀ w ∈ s, P w ∧ A w v) → P v
def Fills {V : Type} (A : V → V → Prop) (r : ℕ) (s : Finset V) : Prop :=
  ∀ P, Closed A r P → (∀ w ∈ s, P w) → ∀ w, P w

def R (n : ℕ) := 2^n-1
private theorem R_next (n : ℕ) : R (n+1) = 2*R n+1 := by
  have : 0 < 2^n := by positivity
  simp only [R,pow_succ];omega

private def slice {n} (i : Fin (n+1)) (a : Fin 3) : Pos n ↪ Pos (n+1) :=
  ⟨Fin.insertNth (α := fun _ => Fin 3) i a, Fin.insertNth_right_injective (α := fun _ => Fin 3) (p := i) a⟩
private theorem slice_close {n} (i : Fin (n+1)) {a b : Fin 3} {x y : Pos n}
    (h : near a b) (e : closePt x y) : closePt (slice i a x) (slice i b y) := by
  unfold closePt
  rw [Fin.forall_iff_succAbove i]
  exact ⟨by simpa [slice] using h,fun j => by simpa [slice] using e j⟩
private theorem slice_ne {n} (i : Fin (n+1)) {a b : Fin 3} (h : a ≠ b) (x y : Pos n) :
    slice i a x ≠ slice i b y := by
  intro e
  exact h (by simpa [slice] using congrFun e i)
private theorem apart {n} (i : Fin (n+1)) {a b : Fin 3} (h : a ≠ b) (s t : Finset (Pos n)) :
    Disjoint (s.map (slice i a)) (t.map (slice i b)) := by
  apply disjoint_left.mpr
  intro y hy hz
  obtain ⟨x,_,rfl⟩ := mem_map.mp hy
  obtain ⟨w,_,ew⟩ := mem_map.mp hz
  exact slice_ne i h _ _ ew.symm

private def pick (side : Bool) (a : Fin 3) (bit : Bool) : Fin 3 :=
  if bit then (if a=1 then (if side then 0 else 2) else 1) else a
private def corner {n} (side : Bool) (x : Pos n) : (Fin n → Bool) ↪ Pos n where
  toFun b j := pick side (x j) (b j)
  inj' := by
    intro b c h
    have ok : ∀ side a, Function.Injective (pick side a) := by decide +kernel
    exact funext fun j => ok side (x j) (congrFun h j)
private def cube {n} (side : Bool) (x : Pos n) : Finset (Pos n) := univ.map (corner side x)
private theorem cube_card {n} (s) (x : Pos n) : (cube s x).card = 2^n := by simp [cube]
private theorem cube_near {n} {s} {x y : Pos n} (h : y ∈ cube s x) : closePt y x := by
  obtain ⟨b,_,rfl⟩ := mem_map.mp h
  have ok : ∀ s a b, near (pick s a b) a := by unfold near; decide
  exact fun j => ok s (x j) (b j)
private def ends {n} (x : Pos n) := univ.filter fun j => x j ≠ 1
private theorem overlap_earlier {n} {x y : Pos n} (h₁ : y ∈ cube false x)
    (h₂ : y ∈ cube true x) (hne : y ≠ x) : (ends y).card < (ends x).card := by
  obtain ⟨b,_,hb⟩ := mem_map.mp h₁
  obtain ⟨c,_,hc⟩ := mem_map.mp h₂
  have scalar : ∀ a b c, pick false a b = pick true a c → pick false a b = a ∨ pick false a b = 1 := by decide
  have key (j) : y j = x j ∨ y j = 1 := by
    have h := scalar (x j) (b j) (c j) (congrFun (hb.trans hc.symm) j)
    change (corner false x b) j = x j ∨ (corner false x b) j = 1 at h
    rwa [hb] at h
  apply card_lt_card
  apply lt_of_le_of_ne
  · intro j hj
    have hy := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,fun hx => hy ((key j).resolve_right hy |>.trans hx)⟩
  · intro eq
    apply hne
    funext j
    rcases key j with e|e
    · exact e
    · have : j ∉ ends y := by simp [ends,e]
      rw [eq] at this
      exact e.trans (by simpa [ends] using this : x j = 1).symm

/-- A filled slice grows to a neighboring slice at the endpoint threshold. -/
theorem grow {n} (i : Fin (n+1)) {a b : Fin 3} (hab : a ≠ b) (hn : near a b)
    (P : Pos (n+1) → Prop) (hp : Closed adj (R (n+1)) P)
    (old : ∀ x, P (slice i a x)) : ∀ x, P (slice i b x) := by
  classical
  intro x
  induction x using (measure fun x : Pos n => (ends x).card).wf.induction with
  | h x ih =>
    let A := cube false x
    let B := cube true x
    let U := (A ∪ B).map (slice i a)
    let L := ((A ∩ B).erase x).map (slice i b)
    apply hp _ (U ∪ L)
    · have hd : Disjoint U L := apart i hab _ _
      rw [card_union_of_disjoint hd]
      dsimp only [U,L];rw [card_map,card_map]
      have sum := card_union_add_card_inter A B
      have q : (A ∩ B).card ≤ ((A ∩ B).erase x).card+1 := by
        by_cases h : x ∈ A ∩ B
        · rw [card_erase_of_mem h];omega
        · simp [erase_eq_of_notMem h]
      rw [show A.card=2^n from cube_card _ _,show B.card=2^n from cube_card _ _] at sum
      simp only [R,pow_succ];omega
    · intro w hw
      rcases mem_union.mp hw with hu|hl
      · obtain ⟨y,hy,rfl⟩ := mem_map.mp hu
        have hnear := (mem_union.mp hy).elim cube_near cube_near
        exact ⟨old _,slice_ne i hab _ _,slice_close i hn hnear⟩
      · obtain ⟨y,hy,rfl⟩ := mem_map.mp hl
        obtain ⟨hne,hy⟩ := mem_erase.mp hy
        obtain ⟨ha,hb⟩ := mem_inter.mp hy
        exact ⟨ih y (overlap_earlier ha hb hne),(slice i b).injective.ne hne,
          slice_close i (by constructor <;> omega) (cube_near ha)⟩

theorem face {n} (i : Fin n) (a : Fin 3) (P : Pos n → Prop) (hp : Closed adj (R n) P)
    (ha : ∀ x, x i = a → P x) : ∀ x, P x := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have old (x : Pos n) : P (slice i a x) := ha _ (by simp [slice])
    have mid : ∀ x : Pos n, P (slice i 1 x) := by
      by_cases h : a = 1
      · subst a;exact old
      · exact grow i h (by have e := a.isLt; constructor <;> omega) P hp old
    intro x
    have goal : P (slice i (x i) (i.removeNth x)) := by
      by_cases h : x i = 1
      · rw [h];apply mid
      · exact grow i (Ne.symm h) (by have e := (x i).isLt; constructor <;> omega) P hp mid _
    simpa [slice] using goal

private def doubled {n} (i : Fin (n+1)) (s : Finset (Pos n)) :=
  s.map (slice i 0) ∪ s.map (slice i 1)
private theorem doubled_card {n} (i : Fin (n+1)) (s : Finset (Pos n)) :
    (doubled i s).card = 2*s.card := by
  rw [doubled,card_union_of_disjoint (apart i (by decide) s s),card_map,card_map];omega
private theorem double_mem {n} (i : Fin (n+1)) {s : Finset (Pos n)} {y : Pos (n+1)}
    (h : y ∈ doubled i s) : ∃ a : Fin 3, (a=0 ∨ a=1) ∧ ∃ x ∈ s, slice i a x = y := by
  rcases mem_union.mp h with h|h
  · exact ⟨0,Or.inl rfl,mem_map.mp h⟩
  · exact ⟨1,Or.inr rfl,mem_map.mp h⟩
private def hub {n} (i : Fin (n+1)) := slice i 2 (fun _ => 1)
private theorem hub_out {n} (i : Fin (n+1)) (s : Finset (Pos n)) : hub i ∉ doubled i s := by
  intro h
  obtain ⟨a,ha,x,_,eq⟩ := double_mem i h
  exact slice_ne i (show a ≠ 2 by rcases ha with rfl|rfl <;> decide) _ _ eq

/-- The inductive seed construction on a product of paths on three vertices. -/
theorem core (n : ℕ) : ∃ s : Finset (Pos n), s.card = R n ∧ Fills adj (R n) s := by
  induction n with
  | zero =>
    refine ⟨∅,rfl,?_⟩
    intro P hp _ v
    exact hp v ∅ (by decide) (by simp)
  | succ n ih =>
    classical
    obtain ⟨s,hs,fill⟩ := ih
    let i : Fin (n+1) := 0
    let S := insert (hub i) (doubled i s)
    refine ⟨S,by rw [show S.card = (doubled i s).card+1 from card_insert_of_notMem (hub_out i s),
      doubled_card,hs,R_next],?_⟩
    intro P hp start
    have H := start (hub i) (mem_insert_self ..)
    let Q (x : Pos n) := P (slice i 0 x) ∧ P (slice i 1 x)
    have qseed : ∀ x ∈ s, Q x := by
      intro x hx
      exact ⟨start _ (mem_insert_of_mem (mem_union_left _ (mem_map.mpr ⟨x,hx,rfl⟩))),
        start _ (mem_insert_of_mem (mem_union_right _ (mem_map.mpr ⟨x,hx,rfl⟩)))⟩
    have qc : Closed adj (R n) Q := by
      intro x t ht earlier
      have old (a : Fin 3) (ha : a=0 ∨ a=1) (w) (hw : w ∈ doubled i t) :
          P w ∧ adj w (slice i a x) := by
        obtain ⟨b,hb,y,hy,rfl⟩ := double_mem i hw
        obtain ⟨⟨p0,p1⟩,hne,hc⟩ := earlier y hy
        constructor
        · rcases hb with rfl|rfl <;> assumption
        · refine ⟨?_,slice_close i (by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide) hc⟩
          intro eq
          exact hne (Fin.insertNth_injective2 (α := fun _ => Fin 3) (p := i) eq).2
      have cardinal (w : Pos (n+1)) (hw : w ∉ doubled i t) :
          R (n+1) ≤ (insert w (doubled i t)).card := by
        rw [card_insert_of_notMem hw,doubled_card,R_next];omega
      have middle : P (slice i 1 x) := by
        apply hp _ (insert (hub i) (doubled i t)) (cardinal _ (hub_out i t))
        intro w hw
        rcases mem_insert.mp hw with rfl|hw
        · refine ⟨H,slice_ne i (by decide : (2:Fin 3) ≠ 1) _ _,slice_close i (by decide) ?_⟩
          intro j
          exact (by decide : ∀ a : Fin 3, near 1 a) (x j)
        · exact old 1 (Or.inr rfl) w hw
      have fresh : slice i 1 x ∉ doubled i t := by
        intro h
        obtain ⟨b,_,y,hy,eq⟩ := double_mem i h
        exact (earlier y hy).2.1 (Fin.insertNth_injective2 (α := fun _ => Fin 3) (p := i) eq).2
      refine ⟨?_,middle⟩
      apply hp _ (insert (slice i 1 x) (doubled i t)) (cardinal _ fresh)
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact ⟨middle,slice_ne i (by decide : (1:Fin 3) ≠ 0) _ _,slice_close i (by decide) (fun _ => by constructor <;> omega)⟩
      · exact old 0 (Or.inl rfl) w hw
    have both := fill Q qc qseed
    apply face i 1 P hp
    intro x hx
    have e := (both (i.removeNth x)).2
    change P (i.insertNth (α := fun _ => Fin 3) 1 (i.removeNth x)) at e
    rw [← hx,Fin.insertNth_self_removeNth] at e
    exact e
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


variable {n : ℕ} {V : Fin n → Type}
def strong (G : (i : Fin n) → SimpleGraph (V i)) (x y : (i : Fin n) → V i) : Prop :=
  x ≠ y ∧ ∀ i, x i = y i ∨ (G i).Adj (x i) (y i)

private def embed {G : (i : Fin n) → SimpleGraph (V i)} (b : (i : Fin n) → Triple (G i)) :
    Pos n ↪ ((i : Fin n) → V i) where
  toFun x i := (b i).val (x i)
  inj' := by
    intro x y h
    exact funext fun i => (b i).val.injective (congrFun h i)

private theorem pull {G : (i : Fin n) → SimpleGraph (V i)} (b : (i : Fin n) → Triple (G i))
    {P : ((i : Fin n) → V i) → Prop} (h : Closed (strong G) (R n) P) :
    Closed adj (R n) (fun x => P (embed b x)) := by
  intro v s hs hall
  apply h (embed b v) (s.map (embed b)) (by simpa using hs)
  intro y hy
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
  obtain ⟨hp,hn,ha⟩ := hall w hw
  refine ⟨hp,(embed b).injective.ne hn,?_⟩
  intro i
  by_cases he : w i = v i
  · exact Or.inl (congrArg (b i).val he)
  · exact Or.inr ((b i).edge _ _ (ha i) he)

private def boxPt {G : (i : Fin n) → SimpleGraph (V i)} (b : (i : Fin n) → Triple (G i))
    (x : Pos n) (i : Fin n) : V i := (b i).val (x i)

private theorem fill_face {G : (i : Fin n) → SimpleGraph (V i)}
    {P : ((i : Fin n) → V i) → Prop} (hp : Closed (strong G) (R n) P)
    (b : (i : Fin n) → Triple (G i)) (i : Fin n) (t : Fin 3)
    (hf : ∀ x : Pos n, x i = t → P (boxPt b x)) : ∀ x, P (boxPt b x) :=
  face i t _ (pull b hp) hf

private theorem replace_one {G : (i : Fin n) → SimpleGraph (V i)} [∀ i, Fintype (V i)]
    (conn : ∀ i, (G i).Connected) (size : ∀ i, 3 ≤ Fintype.card (V i))
    {P : ((i : Fin n) → V i) → Prop} (hp : Closed (strong G) (R n) P)
    (b : (i : Fin n) → Triple (G i)) (hb : ∀ x, P (boxPt b x))
    (i : Fin n) (new : Triple (G i)) : ∀ x, P (boxPt (Function.update b i new) x) := by
  classical
  let layer (v : V i) := ∀ x : Pos n, P (Function.update (boxPt b x) i v)
  have link (t : Triple (G i)) (x : Pos n) :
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

theorem factors (G : (i : Fin n) → SimpleGraph (V i)) [∀ i, Fintype (V i)]
    (conn : ∀ i, (G i).Connected) (size : ∀ i, 3 ≤ Fintype.card (V i)) :
    ∃ s : Finset ((i : Fin n) → V i), s.card = R n ∧ Fills (strong G) (R n) s := by
  classical
  let z (i : Fin n) := Classical.choice (conn i).nonempty
  choose b _ _ using fun i => triple_at (conn i) (size i) (z i)
  obtain ⟨s,hs,hf⟩ := core n
  refine ⟨s.map (embed b),by simpa using hs,?_⟩
  intro P hp start w
  have hb : ∀ x, P (boxPt b x) :=
    hf _ (pull b hp) (fun x hx => start _ (mem_map.mpr ⟨x,hx,rfl⟩))
  choose c j hj using fun i => triple_at (conn i) (size i) (w i)
  let mix (D : Finset (Fin n)) (i : Fin n) := if i ∈ D then c i else b i
  have cover (D : Finset (Fin n)) : ∀ x, P (boxPt (mix D) x) := by
    induction D using Finset.induction_on with
    | empty => simpa [mix] using hb
    | @insert i D hi ih =>
      have eq : mix (insert i D) = Function.update (mix D) i (c i) := by
        funext k
        by_cases h : k = i
        · subst k; simp [mix]
        · simp [mix,h,Function.update_of_ne]
      rw [eq];exact replace_one conn size hp _ ih _ _
  have eq : boxPt (mix univ) j = w := by funext i; simpa [boxPt,mix] using hj i
  exact eq ▸ cover univ j

/-- The product coordinates are grouped by factor size. Adjacency is the usual strong product. -/
def mixed {e} {W : Fin e → Type} (G : (i : Fin n) → SimpleGraph (V i))
    (E : (j : Fin e) → SimpleGraph (W j))
    (x y : ((i : Fin n) → V i) × ((j : Fin e) → W j)) : Prop :=
  x ≠ y ∧ (∀ i, x.1 i = y.1 i ∨ (G i).Adj (x.1 i) (y.1 i)) ∧
    (∀ j, x.2 j = y.2 j ∨ (E j).Adj (x.2 j) (y.2 j))

private theorem shrink {X : Type} {A : X → X → Prop} {N r : ℕ} (S : Finset X)
    (hn : S.card = N) (big : Fills A N S) (hr : r ≤ N)
    (neighbors : ∀ x, ∃ C : Finset X, N ≤ C.card ∧ ∀ y ∈ C, y ≠ x → A y x) :
    (∃ T : Finset X, T.card = r ∧ Fills A r T) ∧
    (∀ T : Finset X, Fills A r T → r ≤ T.card) := by
  classical
  constructor
  · obtain ⟨T,sub,hT⟩ := S.exists_subset_card_eq (hn ▸ hr)
    refine ⟨T,hT,?_⟩
    intro P hp start
    let D := S \ T
    have dh : D.card + r = N := by simpa [D,hT,hn] using card_sdiff_add_card_eq_card sub
    let Q (x : X) := x ∈ D ∨ P x
    have qc : Closed A N Q := by
      intro v t ht all
      right
      apply hp v (t \ D)
      · have z := card_le_card_sdiff_add_card (s := t) (t := D); omega
      · intro y hy
        obtain ⟨h,hd⟩ := mem_sdiff.mp hy
        exact ⟨((all y h).1).resolve_left hd,(all y h).2⟩
    have total := big Q qc (by
      intro x hx
      by_cases h : x ∈ T
      · exact Or.inr (start x h)
      · exact Or.inl (mem_sdiff.mpr ⟨hx,h⟩))
    intro x
    rcases total x with hx|hx
    · obtain ⟨C,hC,ha⟩ := neighbors x
      apply hp x (C \ D)
      · have z := card_le_card_sdiff_add_card (s := C) (t := D);omega
      · intro y hy
        obtain ⟨hc,hd⟩ := mem_sdiff.mp hy
        exact ⟨(total y).resolve_left hd,ha y hc (fun eq => hd (eq ▸ hx))⟩
    · exact hx
  · intro T h
    by_contra! small
    have closed : Closed A r (fun v => v ∈ T) := by
      intro v t ht all
      have := card_le_card (show t ⊆ T from fun w hw => (all w hw).1)
      omega
    have total := h _ closed (fun _ => id)
    have := card_le_card (show S ⊆ T from fun w _ => total w)
    omega

/-- Exact optimum for Questions 21 and 22. There are n non-edge factors and e edge factors. -/
theorem minimum {e : ℕ} {W : Fin e → Type}
    (G : (i : Fin n) → SimpleGraph (V i)) (E : (j : Fin e) → SimpleGraph (W j))
    [∀ i, Fintype (V i)] [∀ j, Fintype (W j)]
    (cg : ∀ i, (G i).Connected) (ce : ∀ j, (E j).Connected)
    (large : ∀ i, 3 ≤ Fintype.card (V i)) (two : ∀ j, Fintype.card (W j) = 2)
    {r : ℕ} (hr : r ≤ (2^n-1)*2^e) :
    (∃ s, s.card = r ∧ Fills (mixed G E) r s) ∧
    (∀ s, Fills (mixed G E) r s → r ≤ s.card) := by
  classical
  let B := (j : Fin e) → W j
  have count : Fintype.card B = 2^e := by simp [B,Fintype.card_pi,two]
  have edge (j) (x y : W j) : x = y ∨ (E j).Adj x y := by
    by_cases h : x = y
    · exact Or.inl h
    have : Nontrivial (W j) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [two];decide)
    obtain ⟨z,hz⟩ := (ce j).preconnected.exists_adj_of_nontrivial x
    by_cases hz' : y=z
    · exact Or.inr (hz' ▸ hz)
    have := Fintype.two_lt_card_iff.mpr ⟨x,y,z,h,hz.ne,hz'⟩
    rw [two] at this;omega
  obtain ⟨S,hs,hf⟩ := factors G cg large
  let U := S ×ˢ (univ : Finset B)
  have hu : U.card = (2^n-1)*2^e := by simp [U,hs,count,R]
  refine shrink U hu ?_ hr ?_
  · intro P hp start
    let Q (x : (i : Fin n) → V i) := ∀ b : B, P (x,b)
    have hq : Closed (strong G) (R n) Q := by
      intro x t ht all b
      apply hp (x,b) (t ×ˢ (univ : Finset B))
      · simpa [count,R] using Nat.mul_le_mul_right (2^e) ht
      · rintro ⟨w,c⟩ hw
        have h := all w (mem_product.mp hw).1
        exact ⟨h.1 c,fun eq => h.2.1 (congrArg Prod.fst eq),h.2.2,fun j => edge j _ _⟩
    exact fun ⟨x,b⟩ => hf Q hq (fun w hw b => start _ (mem_product.mpr ⟨hw,mem_univ _⟩)) x b
  · rintro ⟨x,b⟩
    have choose_neighbor (i) : ∃ v, (G i).Adj (x i) v := by
      have : Nontrivial (V i) := Fintype.one_lt_card_iff_nontrivial.mp (by have := large i;omega)
      exact (cg i).preconnected.exists_adj_of_nontrivial _
    choose y hy using choose_neighbor
    let opts (s : Fin n → Bool) (i : Fin n) : V i := if s i then y i else x i
    have inj : Function.Injective opts := by
      intro a b eq
      funext i
      have hh := congrFun eq i
      have ne := (hy i).ne
      cases h : a i <;> cases h' : b i <;> simp_all [opts]
    let C := (univ.map ⟨opts,inj⟩) ×ˢ (univ : Finset B)
    refine ⟨C,?_,?_⟩
    · have h : C.card = 2^n*2^e := by simp [C,count]
      rw [h];exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    · rintro ⟨z,c⟩ hz hne
      obtain ⟨s,_,rfl⟩ := mem_map.mp (mem_product.mp hz).1
      refine ⟨hne,?_,fun j => edge j _ _⟩
      intro i
      change opts s i = x i ∨ (G i).Adj (opts s i) (x i)
      cases h : s i <;> simp [opts,h,(hy i).symm]
end StrongAll
