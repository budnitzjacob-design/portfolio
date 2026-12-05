import Mathlib.Tactic

namespace TorusCapacity
open Finset
variable {V : Type} [DecidableEq V]

/-- A legal sequential two-neighbor schedule. Only the sites in W are available. -/
inductive Reach (A : V → V → Prop) (W S : Finset V) : Finset V → Prop
 | start (h : S ⊆ W) : Reach A W S S
 | step {T} (prev : Reach A W S T) (x : V) (hx : x ∈ W) (fresh : x ∉ T)
     (neighbors : ∃ y ∈ T, ∃ z ∈ T, y ≠ z ∧ A x y ∧ A x z) : Reach A W S (insert x T)

private theorem contained {A : V → V → Prop} {W S T} (h : Reach A W S T) : T ⊆ W := by
  induction h with
  | start hs => exact hs
  | step _ _ hx _ _ ih => exact insert_subset hx ih

private theorem changeBoard {A : V → V → Prop} {W S T B} (h : Reach A W S T) (sub : T ⊆ B) :
    Reach A B S T := by
  induction h with
  | start _ => exact .start sub
  | step _ x _ fresh near ih =>
    exact .step (ih (fun y hy => sub (mem_insert_of_mem hy))) x (sub (mem_insert_self ..)) fresh near

private theorem truncateRun {A : V → V → Prop} {W S T} (h : Reach A W S T)
    {t : ℕ} (lo : S.card ≤ t) (hi : t ≤ T.card) :
    ∃ R, R.card = t ∧ Reach A W S R := by
  induction h with
  | start _ => exact ⟨_, by omega, .start ‹_›⟩
  | @step T prev x hx fresh near ih =>
    rw [card_insert_of_notMem fresh] at hi
    by_cases h : t ≤ T.card
    · exact ih h
    · exact ⟨_, by rw [card_insert_of_notMem fresh]; omega, .step prev x hx fresh near⟩

/-- Existence of a t-site board with a successful s-budget equals reaching t
sites on the intact board. This holds for every adjacency relation. -/
theorem bestPlacement (A : V → V → Prop) (board : Finset V) (s t : ℕ) :
    (∃ W ⊆ board, W.card = t ∧ ∃ S : Finset V, S.card ≤ s ∧ Reach A W S W) ↔
    (∃ S T : Finset V, S.card ≤ s ∧ t ≤ T.card ∧ Reach A board S T) := by
  constructor
  · rintro ⟨W,sub,size,S,budget,fills⟩
    exact ⟨S,W,budget,size.ge,changeBoard fills sub⟩
  · rintro ⟨S,T,budget,large,h⟩
    by_cases small : S.card ≤ t
    · obtain ⟨W,sz,hw⟩ := truncateRun h small large
      exact ⟨W,contained hw,sz,S,budget,changeBoard hw (fun _ h => h)⟩
    · obtain ⟨W,sub,sz⟩ := exists_subset_card_eq (show t ≤ T.card from large)
      exact ⟨W,Subset.trans sub (contained h),sz,W,by omega,.start (fun _ h => h)⟩

/-- Integer upper envelope before the spanning threshold. Integer arithmetic
keeps the band term meaningful when a complete turn is unaffordable. -/
def envelope (a s : ℤ) :=
  max (min (a-1) s * (2*s-min (a-1) s)) (a*(2*s-a+1))

private theorem envelope_mul {a t s : ℤ} (ha : 3 ≤ a) (ht : 0 < t) (hs : t ≤ s) :
    envelope a t * s ≤ envelope a s * t := by
  unfold envelope
  have low : 0 ≤ a-1 := by omega
  have p : min (a-1) t * (2*t-min (a-1) t) * s ≤
      min (a-1) s * (2*s-min (a-1) s) * t := by
    by_cases h₁ : s ≤ a-1
    · rw [min_eq_right h₁,min_eq_right (le_trans hs h₁)]
      nlinarith [mul_nonneg (mul_nonneg ht.le (le_trans ht.le hs)) (sub_nonneg.mpr hs)]
    · rw [min_eq_left (by omega : a-1 ≤ s)]
      by_cases h₂ : t ≤ a-1
      · rw [min_eq_right h₂]
        have h₃ : 0 ≤ (a-1-t)*s + (a-1)*(s-(a-1)) :=
          add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg low (by omega))
        nlinarith [mul_nonneg ht.le h₃]
      · rw [min_eq_left (by omega : a-1 ≤ t)]
        nlinarith [mul_nonneg (sq_nonneg (a-1)) (sub_nonneg.mpr hs)]
  have q : a*(2*t-a+1)*s ≤ a*(2*s-a+1)*t := by
    nlinarith [mul_nonneg (mul_nonneg (by omega : 0 ≤ a) low) (sub_nonneg.mpr hs)]
  rw [max_mul_of_nonneg _ _ (by omega : 0 ≤ s),max_mul_of_nonneg _ _ ht.le]
  exact max_le_max p q

theorem combine {a s t : ℤ} (ha : 3 ≤ a) (hs : 0 < s) (ht : 0 < t) :
    envelope a s + envelope a t ≤ envelope a (s+t) := by
  have h₁ := envelope_mul ha hs (show s ≤ s+t by omega)
  have h₂ := envelope_mul ha ht (show t ≤ s+t by omega)
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < s+t by omega)]

end TorusCapacity

namespace TorusCapacity
open Finset

def nbr {n : ℕ} (x y : Fin n) : Prop :=
  x.val+1=y.val ∨ y.val+1=x.val ∨ (x.val=0 ∧ y.val+1=n) ∨ (y.val=0 ∧ x.val+1=n)

def torus {a b : ℕ} (x y : Fin a × Fin b) : Prop :=
  (x.1 = y.1 ∧ nbr x.2 y.2) ∨ (x.2 = y.2 ∧ nbr x.1 y.1)

private theorem nbr_symm {x y : Fin n} (h : nbr x y) : nbr y x := by
  unfold nbr at *; tauto

/-- A set is linked if a two-coloring constant on its edges is constant on the set. -/
def Linked (P : Finset (Fin n)) : Prop :=
  ∀ f : Fin n → Prop, (∀ x ∈ P, ∀ y ∈ P, nbr x y → (f x ↔ f y)) →
  ∀ x ∈ P, ∀ y ∈ P, (f x ↔ f y)

structure Arc (n : ℕ) where
  pts : Finset (Fin n)
  linked : pts = univ ∨ Linked pts
  norm : pts = univ ∨ pts.card + 2 ≤ n

def cost (I : Arc n) := min I.pts.card (n-1)

private def single (hn : 3 ≤ n) (x : Fin n) : Arc n where
  pts := {x}
  linked := Or.inr (by intro f _ z hz w hw;simp only [mem_singleton.mp hz,mem_singleton.mp hw])
  norm := Or.inr (by simp;omega)

private def normalizeArc (P : Finset (Fin n)) (hp : Linked P) : Arc n :=
  if h : P.card + 2 ≤ n then ⟨P,Or.inr hp,Or.inr h⟩
  else ⟨univ,Or.inl rfl,Or.inl rfl⟩

private theorem seal_sub (P : Finset (Fin n)) (hp : Linked P) : P ⊆ (normalizeArc P hp).pts := by
  unfold normalizeArc; split <;> simp

private theorem seal_cost (P : Finset (Fin n)) (hp : Linked P) :
    cost (normalizeArc P hp) = min P.card (n-1) := by
  unfold normalizeArc; split <;> simp [cost]; omega

private theorem arc_closed (I : Arc n) {x y z : Fin n} (hy : y ∈ I.pts) (hz : z ∈ I.pts)
    (dy : nbr x y) (dz : nbr x z) (ne : y ≠ z) : x ∈ I.pts := by
  classical
  by_contra out
  rcases I.norm with h|h
  · simp_all
  have proper : I.pts ≠ univ := fun eq => out (eq ▸ mem_univ x)
  have link := I.linked.resolve_left proper
  have hcard := card_compl I.pts
  simp only [Fintype.card_fin] at hcard
  have hx : x ∈ I.ptsᶜ := mem_compl.mpr out
  obtain ⟨w,hw,hwx⟩ := exists_mem_ne (s := I.ptsᶜ) (by omega) x
  have hout : w ∉ I.pts := mem_compl.mp hw
  let f := fun v : Fin n => (x.val < v.val ∧ v.val < w.val) ∨ (w.val < v.val ∧ v.val < x.val)
  have sep : ∀ u ∈ I.pts, ∀ v ∈ I.pts, nbr u v → (f u ↔ f v) := by
    intro u hu v hv uv
    have aux (p : Fin n) (hp : p ∈ I.pts) : p.val ≠ x.val ∧ p.val ≠ w.val :=
      ⟨fun eq => out (Fin.ext eq ▸ hp),fun eq => hout (Fin.ext eq ▸ hp)⟩
    obtain ⟨_,_⟩ := aux u hu
    obtain ⟨_,_⟩ := aux v hv
    dsimp [f];unfold nbr at uv;omega
  have same := link f sep y hy z hz
  have Y : y.val ≠ w.val := fun eq => hout (Fin.ext eq ▸ hy)
  have Z : z.val ≠ w.val := fun eq => hout (Fin.ext eq ▸ hz)
  have X : w.val ≠ x.val := fun eq => hwx (Fin.ext eq)
  have N : y.val ≠ z.val := fun eq => ne (Fin.ext eq)
  dsimp [f] at same;unfold nbr at dy dz;omega

end TorusCapacity

namespace TorusCapacity
open Finset
private def inside (I : Arc n) (x : Fin n) : ℕ := if x ∈ I.pts then 1 else 0

private theorem fuseArc (hn : 3 ≤ n) (I J : Arc n) (x p q : Fin n)
    (hp : p ∈ I.pts) (hq : q ∈ J.pts) (dp : x=p ∨ nbr x p) (dq : x=q ∨ nbr x q) :
    ∃ K : Arc n, I.pts ⊆ K.pts ∧ J.pts ⊆ K.pts ∧ x ∈ K.pts ∧
      cost K + inside I x + inside J x ≤ cost I + cost J + 1 := by
  classical
  have pos (L : Arc n) (y : Fin n) (hy : y ∈ L.pts) : 1 ≤ cost L := by
    have := card_pos.mpr ⟨y,hy⟩;unfold cost;omega
  by_cases fi : I.pts = univ
  · refine ⟨I,fun _ h => h,by simp [fi],by simp [fi],?_⟩
    have := pos J q hq; unfold inside; split_ifs <;> omega
  by_cases fj : J.pts = univ
  · refine ⟨J,by simp [fj],fun _ h => h,by simp [fj],?_⟩
    have := pos I p hp;unfold inside;split_ifs <;> omega
  let P := insert x (I.pts ∪ J.pts)
  have subI : I.pts ⊆ P := fun y hy => mem_insert_of_mem (mem_union_left _ hy)
  have subJ : J.pts ⊆ P := fun y hy => mem_insert_of_mem (mem_union_right _ hy)
  have hx : x ∈ P := mem_insert_self ..
  have link : Linked P := by
    intro f edge u hu v hv
    have constant (L : Arc n) (ref : Fin n) (hh : ref ∈ L.pts) (sub : L.pts ⊆ P)
        (conn : Linked L.pts) (near : x=ref ∨ nbr x ref) (y : Fin n) (hy : y ∈ L.pts) :
        f x ↔ f y := by
      have left : f x ↔ f ref := near.elim (fun eq => eq ▸ Iff.rfl) (edge x hx ref (sub hh))
      exact left.trans (conn f (fun a ha b hb => edge a (sub ha) b (sub hb)) ref hh y hy)
    have all (y : Fin n) (hy : y ∈ P) : f x ↔ f y := by
      rcases mem_insert.mp hy with rfl|h
      · rfl
      rcases mem_union.mp h with h|h
      · exact constant I p hp subI (I.linked.resolve_left fi) dp y h
      · exact constant J q hq subJ (J.linked.resolve_left fj) dq y h
    exact (all u hu).symm.trans (all v hv)
  have sub := seal_sub P link
  refine ⟨_,Subset.trans subI sub,Subset.trans subJ sub,sub hx,?_⟩
  rw [seal_cost]
  have ci := I.norm.resolve_left fi
  have cj := J.norm.resolve_left fj
  unfold cost inside
  rw [min_eq_left (by omega : I.pts.card ≤ n-1),min_eq_left (by omega : J.pts.card ≤ n-1)]
  have cc := card_union_add_card_inter I.pts J.pts
  dsimp [P]
  by_cases a : x ∈ I.pts <;> by_cases b : x ∈ J.pts
  · have := card_pos.mpr ⟨x,mem_inter.mpr ⟨a,b⟩⟩
    simp [a,b,insert_eq_of_mem (mem_union_left J.pts a)];omega
  · simp [a,b,insert_eq_of_mem (mem_union_left J.pts a)];omega
  · simp [a,b,insert_eq_of_mem (mem_union_right I.pts b)];omega
  · simp [a,b]; omega

structure Box (a b : ℕ) where
  rows : Arc a
  cols : Arc b
  seeds : ℕ
  positive : 0 < seeds
  affordable : cost rows + cost cols ≤ 2*seeds

def sites (B : Box a b) := B.rows.pts ×ˢ B.cols.pts

private theorem singleBox (ha : 3 ≤ a) (hb : 3 ≤ b) (x : Fin a × Fin b) :
    ∃ B : Box a b, x ∈ sites B ∧ B.seeds = 1 := by
  refine ⟨⟨single ha x.1,single hb x.2,1,by decide,?_⟩,by simp [sites,single],rfl⟩
  simp [cost,single];omega

private theorem boxClosed (B : Box a b) (x y z : Fin a × Fin b)
    (hy : y ∈ sites B) (hz : z ∈ sites B) (ne : y ≠ z)
    (dy : torus x y) (dz : torus x z) : x ∈ sites B := by
  obtain ⟨yr,yc⟩ := mem_product.mp hy
  obtain ⟨zr,zc⟩ := mem_product.mp hz
  apply mem_product.mpr
  rcases dy with ⟨ey,dy⟩|⟨ey,dy⟩ <;> rcases dz with ⟨ez,dz⟩|⟨ez,dz⟩
  · exact ⟨ey ▸ yr,arc_closed _ yc zc dy dz (fun e => ne (Prod.ext (ey.symm.trans ez) e))⟩
  · exact ⟨ey ▸ yr,ez ▸ zc⟩
  · exact ⟨ez ▸ zr,ey ▸ yc⟩
  · exact ⟨arc_closed _ yr zr dy dz (fun e => ne (Prod.ext e (ey.symm.trans ez))),ey ▸ yc⟩

private theorem boxFuse (ha : 3 ≤ a) (hb : 3 ≤ b) (B C : Box a b) (x y z : Fin a × Fin b)
    (hy : y ∈ sites B) (hz : z ∈ sites C) (dy : torus x y) (dz : torus x z) :
    ∃ K : Box a b, sites B ⊆ sites K ∧ sites C ⊆ sites K ∧ x ∈ sites K ∧ K.seeds=B.seeds+C.seeds := by
  obtain ⟨yr,yc⟩ := mem_product.mp hy
  obtain ⟨zr,zc⟩ := mem_product.mp hz
  obtain ⟨R,r₁,r₂,rx,cr⟩ := fuseArc ha B.rows C.rows x.1 y.1 z.1 yr zr
    (dy.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)) (dz.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
  obtain ⟨L,l₁,l₂,lx,cl⟩ := fuseArc hb B.cols C.cols x.2 y.2 z.2 yc zc
    (dy.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)) (dz.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1))
  have save (D : Box a b) (w : Fin a × Fin b) (wr : w.1 ∈ D.rows.pts) (wc : w.2 ∈ D.cols.pts)
      (d : torus x w) : 1 ≤ inside D.rows x.1 + inside D.cols x.2 := by
    rcases d with ⟨h,_⟩|⟨h,_⟩
    · simp [inside,show x.1 ∈ D.rows.pts from h ▸ wr]
    · simp [inside,show x.2 ∈ D.cols.pts from h ▸ wc]
  have := save B y yr yc dy
  have := save C z zr zc dz
  have b₁ := B.affordable;have b₂ := C.affordable
  refine ⟨⟨R,L,_,by have := B.positive; omega,?_⟩,?_,?_,mem_product.mpr ⟨rx,lx⟩,rfl⟩
  · omega
  · exact fun p h => mem_product.mpr ⟨r₁ (mem_product.mp h).1,l₁ (mem_product.mp h).2⟩
  · exact fun p h => mem_product.mpr ⟨r₂ (mem_product.mp h).1,l₂ (mem_product.mp h).2⟩

end TorusCapacity

namespace TorusCapacity
open Finset
private theorem insertWeight (L : Finset (Box a b)) (B : Box a b) [DecidableEq (Box a b)] :
    (∑ C ∈ insert B L,C.seeds) ≤ B.seeds + ∑ C ∈ L,C.seeds := by
  by_cases h : B ∈ L
  · simp [insert_eq_of_mem h]
  · simp [sum_insert h]

private theorem seedCover (ha : 3 ≤ a) (hb : 3 ≤ b) (S : Finset (Fin a × Fin b)) :
    ∃ L : Finset (Box a b), (∑ B ∈ L,B.seeds) ≤ S.card ∧ ∀ x ∈ S, ∃ B ∈ L, x ∈ sites B := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | insert x S fresh ih =>
    obtain ⟨L,budget,all⟩ := ih
    obtain ⟨B,hx,hb⟩ := singleBox ha hb x
    refine ⟨insert B L,?_,?_⟩
    · have := insertWeight L B; rw [card_insert_of_notMem fresh]; omega
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact ⟨B,mem_insert_self ..,hx⟩
      obtain ⟨C,hc,hy⟩ := all y hy
      exact ⟨C,mem_insert_of_mem hc,hy⟩

theorem rectangleCover (ha : 3 ≤ a) (hb : 3 ≤ b) {W S T : Finset (Fin a × Fin b)}
    (h : Reach torus W S T) :
    ∃ L : Finset (Box a b), (∑ B ∈ L,B.seeds) ≤ S.card ∧ ∀ x ∈ T, ∃ B ∈ L, x ∈ sites B := by
  classical
  induction h with
  | start _ => exact seedCover ha hb _
  | @step T prev x hx fresh near ih =>
    obtain ⟨L,budget,all⟩ := ih
    obtain ⟨y,hy,z,hz,ne,dy,dz⟩ := near
    obtain ⟨B,hB,by'⟩ := all y hy
    obtain ⟨C,hC,cz⟩ := all z hz
    by_cases eq : B=C
    · subst C
      refine ⟨L,budget,?_⟩
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact ⟨B,hB,boxClosed B _ _ _ by' cz ne dy dz⟩
      exact all _ hw
    obtain ⟨K,subB,subC,kx,ks⟩ := boxFuse ha hb B C x y z by' cz dy dz
    let rest := (L.erase B).erase C
    have hC' := mem_erase.mpr ⟨Ne.symm eq,hC⟩
    refine ⟨insert K rest,?_,?_⟩
    · have h₁ := sum_erase_add L Box.seeds hB
      have h₂ := sum_erase_add (L.erase B) Box.seeds hC'
      have ins := insertWeight rest K
      dsimp [rest] at ins ⊢; omega
    · intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact ⟨K,mem_insert_self ..,kx⟩
      obtain ⟨D,hD,live⟩ := all _ hw
      by_cases i : D=B
      · subst D; exact ⟨K,mem_insert_self ..,subB live⟩
      by_cases j : D=C
      · subst D; exact ⟨K,mem_insert_self ..,subC live⟩
      exact ⟨D,mem_insert_of_mem (mem_erase.mpr ⟨j,mem_erase.mpr ⟨i,hD⟩⟩),live⟩

private theorem boxArea {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) (B : Box a b)
    (sub : 2*B.seeds < a+b-2) :
    ((sites B).card : ℤ) ≤ envelope a B.seeds := by
  have h := B.affordable
  have hs := B.positive
  have row := B.rows.norm
  have col := B.cols.norm
  rw [sites,card_product,Nat.cast_mul]
  unfold envelope
  by_cases r : B.rows.pts = univ
  · have rr : B.rows.pts.card = a := by simp [r]
    have cc : B.cols.pts ≠ univ := by
      intro c;unfold cost at h; simp [r,c] at h;omega
    have hc := col.resolve_left cc
    unfold cost at h
    rw [rr,min_eq_right (by omega),min_eq_left (by omega)] at h
    rw [rr]
    apply le_trans _ (le_max_right ..)
    have ineq : (B.cols.pts.card : ℤ) ≤ 2*B.seeds-a+1 := by omega
    exact mul_le_mul_of_nonneg_left ineq (by positivity)
  have hr := row.resolve_left r
  by_cases c : B.cols.pts = univ
  · have cc : B.cols.pts.card = b := by simp [c]
    unfold cost at h
    rw [cc,min_eq_left (by omega : B.rows.pts.card ≤ a-1),min_eq_right (by omega : b-1 ≤ b)] at h
    rw [cc]
    apply le_trans _ (le_max_right ..)
    have ineq : (B.rows.pts.card : ℤ) ≤ 2*B.seeds-b+1 := by omega
    have diff : 0 ≤ ((b:ℤ)-a)*(a+b-2*(B.seeds:ℤ)-1) := mul_nonneg (by omega) (by omega)
    nlinarith [mul_le_mul_of_nonneg_right ineq (by positivity : (0:ℤ) ≤ b)]
  have hc := col.resolve_left c
  unfold cost at h
  rw [min_eq_left (by omega),min_eq_left (by omega)] at h
  apply le_trans _ (le_max_left ..)
  let x : ℤ := B.rows.pts.card
  let y : ℤ := B.cols.pts.card
  let q : ℤ := B.seeds
  change x*y ≤ min ((a:ℤ)-1) q * (2*q-min ((a:ℤ)-1) q)
  have xy : y ≤ 2*q-x := by dsimp [x,y,q];omega
  have bound := mul_le_mul_of_nonneg_left xy (show 0 ≤ x by dsimp [x];positivity)
  by_cases small : q ≤ (a:ℤ)-1
  · rw [min_eq_right small]; nlinarith [sq_nonneg (q-x)]
  · rw [min_eq_left (by omega)]
    have xh : x ≤ (a:ℤ)-1 := by dsimp [x]; omega
    nlinarith [mul_nonneg (show 0 ≤ (a:ℤ)-1-x by omega) (show 0 ≤ 2*q-((a:ℤ)-1)-x by omega)]

theorem capacityUpper (ha : 3 ≤ a) (hab : a ≤ b) {W S T : Finset (Fin a × Fin b)}
    (live : Reach torus W S T) (budget : S.card ≤ s) (sub : 2*s < a+b-2) (pos : 0 < s) :
    (T.card : ℤ) ≤ envelope a s := by
  classical
  obtain ⟨L,cost,all⟩ := rectangleCover ha (le_trans ha hab) live
  have cover : T ⊆ L.biUnion sites := by
    intro x hx;exact mem_biUnion.mpr (all x hx)
  have count := le_trans (card_le_card cover) (card_biUnion_le (s := L) (t := sites))
  have positive : 0 ≤ envelope a s := by
    apply le_trans _ (le_max_left ..)
    have hq : (0:ℤ) ≤ min ((a:ℤ)-1) s := le_min (by omega) (by positivity)
    have hm := min_le_right ((a:ℤ)-1) (s:ℤ)
    exact mul_nonneg hq (by omega)
  have each (B : Box a b) (hB : B ∈ L) :
      ((sites B).card:ℤ)*s ≤ envelope a s * B.seeds := by
    have hq := single_le_sum (f := Box.seeds) (fun _ _ => Nat.zero_le _) hB
    have small : B.seeds ≤ s := by omega
    have rect := boxArea ha hab B (by omega)
    exact le_trans (mul_le_mul_of_nonneg_right rect (by positivity)) (envelope_mul (by omega) (by have := B.positive;omega) (by omega))
  have sums := sum_le_sum each
  rw [← sum_mul,← mul_sum] at sums
  have cardZ : (T.card:ℤ) ≤ ∑ B ∈ L,((sites B).card:ℤ) := by exact_mod_cast count
  have sizeZ : (∑ B ∈ L,(B.seeds:ℤ)) ≤ s := by exact_mod_cast le_trans cost budget
  have scaled := le_trans (mul_le_mul_of_nonneg_right cardZ (show (0:ℤ) ≤ s by positivity))
    (le_trans sums (mul_le_mul_of_nonneg_left sizeZ positive))
  exact (mul_le_mul_iff_left₀ (show (0:ℤ) < s by omega)).mp scaled

end TorusCapacity

namespace TorusCapacity
open Finset
private def Stable {V : Type} (A : V → V → Prop) (P : V → Prop) :=
  ∀ x y z, P y → P z → y ≠ z → A x y → A x z → P x

private theorem saturated {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) (S : Finset V) :
    ∃ T : Finset V, Reach A univ S T ∧ S ⊆ T ∧ Stable A (fun x => x ∈ T) := by
  classical
  let L := univ.filter (Reach A univ S)
  have start : S ∈ L := by simp [L,Reach.start (subset_univ S)]
  obtain ⟨T,hT,largest⟩ := exists_max_image L card ⟨S,start⟩
  have reach := (mem_filter.mp hT).2
  have keeps {W U : Finset V} (r : Reach A W S U) : S ⊆ U := by
    induction r with
    | start _ => rfl
    | step _ _ _ _ _ ih => exact fun _ hv => mem_insert_of_mem (ih hv)
  refine ⟨T,reach,keeps reach,?_⟩
  intro x y z hy hz ne dy dz
  by_contra h
  have next : insert x T ∈ L := mem_filter.mpr ⟨mem_univ _,.step reach x (mem_univ _) h ⟨y,hy,z,hz,ne,dy,dz⟩⟩
  have := largest _ next
  rw [card_insert_of_notMem h] at this;omega

private def pathPt {a b : ℕ} (p q : ℕ) (hp : 0 < p ∧ p ≤ a) (hq : 0 < q ∧ q ≤ b)
    (t : ℕ) : Fin a × Fin b :=
  (⟨p-1-t,by omega⟩,⟨min (q-1) (t-(p-1)),by omega⟩)

private theorem pathEdge (hp : 0 < p ∧ p ≤ a) (hq : 0 < q ∧ q ≤ b) {t : ℕ} (ht : t < p+q-2) :
    torus (pathPt p q hp hq t) (pathPt p q hp hq (t+1)) := by
  unfold torus pathPt nbr;dsimp
  by_cases h : t < p-1
  · apply Or.inr;constructor
    · apply Fin.ext;dsimp;omega
    · omega
  · apply Or.inl;constructor
    · apply Fin.ext;dsimp;omega
    · omega

private theorem torus_symm {u v : Fin a × Fin b} (h : torus u v) : torus v u :=
  h.elim (fun w => Or.inl ⟨w.1.symm,nbr_symm w.2⟩) (fun w => Or.inr ⟨w.1.symm,nbr_symm w.2⟩)

private theorem ordinary (hp : 0 < p ∧ p ≤ a) (hq : 0 < q ∧ q ≤ b) :
    ∃ S : Finset (Fin a × Fin b), S.card ≤ (p+q+1)/2 ∧
    ∀ P : Fin a × Fin b → Prop, Stable torus P → (∀ x ∈ S, P x) →
    ∀ x : Fin a × Fin b, x.1.val < p → x.2.val < q → P x := by
  let path := pathPt p q hp hq
  let S := (range ((p+q+1)/2)).image (fun i => path (2*i))
  refine ⟨S,?_,?_⟩
  · exact le_trans card_image_le (by simp)
  intro P closed start
  have even (i : ℕ) (bound : i < (p+q+1)/2) : P (path (2*i)) :=
    start _ (mem_image.mpr ⟨i,mem_range.mpr bound,rfl⟩)
  have arm (t : ℕ) (ht : t ≤ p+q-2) : P (path t) := by
    by_cases parity : t%2=0
    · have e := even (t/2) (by omega); rwa [show 2*(t/2)=t by omega] at e
    have prev := even (t/2) (by omega)
    have next := even (t/2+1) (by omega)
    rw [show 2*(t/2) = t-1 by omega] at prev
    rw [show 2*(t/2+1) = t+1 by omega] at next
    by_cases last : t=p+q-2
    · have eq : path (t+1) = path t := by apply Prod.ext <;> apply Fin.ext <;> dsimp [path,pathPt] <;> omega
      exact eq ▸ next
    have left := pathEdge hp hq (t := t-1) (by omega)
    rw [show t-1+1=t by omega] at left
    apply closed _ _ _ prev next _ (torus_symm left) (pathEdge hp hq (by omega))
    intro eq
    have a₁ := congrArg (fun w : Fin a × Fin b => w.1.val) eq
    have b₁ := congrArg (fun w : Fin a × Fin b => w.2.val) eq
    dsimp [path,pathPt] at a₁ b₁;omega
  have rows (i : Fin a) (j : Fin b) (hi : i.val < p) (hj : j.val < q)
      (edge : i.val=0 ∨ j.val=0) : P (i,j) := by
    rcases edge with h|h
    · have e := arm (p-1+j.val) (by omega)
      have eq : path (p-1+j.val)=(i,j) := by apply Prod.ext <;> apply Fin.ext <;> dsimp [path,pathPt] <;> omega
      exact eq ▸ e
    · have e := arm (p-1-i.val) (by omega)
      have eq : path (p-1-i.val)=(i,j) := by apply Prod.ext <;> apply Fin.ext <;> dsimp [path,pathPt] <;> omega
      exact eq ▸ e
  have fill (k : ℕ) : ∀ (i : Fin a) (j : Fin b), i.val < p → j.val < q → i.val+j.val=k → P (i,j) := by
    induction k using Nat.strong_induction_on with
    | ind k earlier =>
      intro i j hi hj total
      by_cases edge : i.val=0 ∨ j.val=0
      · exact rows i j hi hj edge
      let u : Fin a := ⟨i.val-1,by omega⟩
      let v : Fin b := ⟨j.val-1,by omega⟩
      have ui : u.val+1=i.val := by dsimp [u];omega
      have vj : v.val+1=j.val := by dsimp [v];omega
      have act₁ := earlier (u.val+j.val) (by omega) u j (by omega) hj rfl
      have act₂ := earlier (i.val+v.val) (by omega) i v hi (by omega) rfl
      exact closed _ _ _ act₁ act₂ (fun eq => by have := congrArg (fun w : Fin a × Fin b => w.1.val) eq;dsimp at this;omega)
        (Or.inr ⟨rfl,Or.inr (Or.inl ui)⟩) (Or.inl ⟨rfl,Or.inr (Or.inl vj)⟩)
  exact fun ⟨i,j⟩ hi hj => fill _ i j hi hj rfl

end TorusCapacity

namespace TorusCapacity
open Finset

private def broaden (n p : ℕ) := if p+1 = n then n else p

private theorem broadenAxis (hn : 3 ≤ n) (P : Fin n → Prop) (p : ℕ)
    (active : ∀ i : Fin n, i.val < p → P i)
    (step : ∀ i j k, P j → P k → j ≠ k → nbr i j → nbr i k → P i) :
    ∀ i : Fin n, i.val < broaden n p → P i := by
  intro i hi
  by_cases already : i.val < p
  · exact active i already
  have wraps : p+1=n := by by_contra h;simp [broaden,h] at hi;omega
  let j : Fin n := ⟨0,by omega⟩
  let k : Fin n := ⟨n-2,by omega⟩
  apply step i j k (active j (by dsimp [j];omega)) (active k (by dsimp [k];omega))
  · intro eq;have := congrArg Fin.val eq;dsimp [j,k] at this;omega
  · unfold nbr;dsimp [j];omega
  · unfold nbr;dsimp [k];omega

private theorem growRect (ha : 3 ≤ a) (hb : 3 ≤ b) (hp : 0 < p ∧ p ≤ a) (hq : 0 < q ∧ q ≤ b) :
    ∃ S T : Finset (Fin a × Fin b), Reach torus univ S T ∧ S.card ≤ (p+q+1)/2 ∧
      broaden a p * broaden b q ≤ T.card := by
  obtain ⟨S,cost,cover⟩ := ordinary hp hq
  obtain ⟨T,reach,sub,closed⟩ := saturated torus S
  have base := cover _ closed sub
  have across (j : Fin b) (hj : j.val < q) : ∀ i : Fin a, i.val < broaden a p → (i,j) ∈ T := by
    apply broadenAxis ha _ p (fun i hi => base (i,j) hi hj)
    intro i u v hu hv ne du dv
    exact closed _ _ _ hu hv (fun eq => ne (congrArg Prod.fst eq)) (Or.inr ⟨rfl,du⟩) (Or.inr ⟨rfl,dv⟩)
  have block (i : Fin a) (hi : i.val < broaden a p) : ∀ j : Fin b, j.val < broaden b q → (i,j) ∈ T := by
    apply broadenAxis hb _ q (fun j hj => across j hj i hi)
    intro j u v hu hv ne du dv
    exact closed _ _ _ hu hv (fun eq => ne (congrArg Prod.snd eq)) (Or.inl ⟨rfl,du⟩) (Or.inl ⟨rfl,dv⟩)
  have m : broaden a p ≤ a := by unfold broaden;split <;> omega
  have n : broaden b q ≤ b := by unfold broaden;split <;> omega
  let emb : (Fin (broaden a p) × Fin (broaden b q)) ↪ Fin a × Fin b :=
    ⟨fun x => (Fin.castLE m x.1,Fin.castLE n x.2),fun x y e => Prod.ext
        (Fin.ext (congrArg (fun z : Fin a × Fin b => z.1.val) e))
        (Fin.ext (congrArg (fun z : Fin a × Fin b => z.2.val) e))⟩
  have contains : univ.map emb ⊆ T := by
    intro z hz
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_map.mp hz
    exact block _ i.isLt _ j.isLt
  refine ⟨S,T,reach,cost,?_⟩
  simpa using card_le_card contains

def capacity (a b s : ℕ) : ℤ :=
  if s=0 then 0 else if a+b-2 ≤ 2*s then (a:ℤ)*b else envelope a s

private theorem attainable (ha : 3 ≤ a) (hab : a ≤ b) (s : ℕ) :
    ∃ S T : Finset (Fin a × Fin b), S.card ≤ s ∧ capacity a b s ≤ T.card ∧ Reach torus univ S T := by
  have hb : 3 ≤ b := by omega
  by_cases zero : s=0
  · exact ⟨∅,∅,by simp,by simp [capacity,zero],.start (subset_univ _)⟩
  by_cases span : a+b-2 ≤ 2*s
  · obtain ⟨S,T,h,c,k⟩ := growRect ha hb (p := a-1) (q := b-1) (by omega) (by omega)
    simp only [broaden,show a-1+1=a by omega,show b-1+1=b by omega,ite_true] at k
    refine ⟨S,T,by omega,?_,h⟩
    simp only [capacity,zero,span,ite_false,ite_true];exact_mod_cast k
  let u := min s (a-1)
  let v := 2*s-u
  have hu : 0 < u ∧ u ≤ a := by dsimp [u];omega
  have hv : 0 < v ∧ v ≤ b := by dsimp [u,v];omega
  have uz : (u:ℤ) = min ((a:ℤ)-1) s := by dsimp [u];omega
  have vz : (v:ℤ) = 2*s-u := by dsimp [u,v];omega
  have wider {n p : ℕ} (hp : p ≤ n) : p ≤ broaden n p := by unfold broaden;split <;> omega
  have cap : capacity a b s = max ((u:ℤ)*v) ((a:ℤ)*(2*s-a+1)) := by
    simp only [capacity,zero,span,ite_false,envelope,vz,uz]
  by_cases best : (a:ℤ)*(2*s-a+1) ≤ (u:ℤ)*v
  · obtain ⟨S,T,h,c,k⟩ := growRect ha hb hu hv
    have w := le_trans (Nat.mul_le_mul (wider hu.2) (wider hv.2)) k
    refine ⟨S,T,by dsimp [v,u] at c;omega,?_,h⟩
    rw [cap,max_eq_left best]; exact_mod_cast w
  have pos : (0:ℤ) < (a:ℤ)*(2*s-a+1) := by
    have : (0:ℤ) ≤ (u:ℤ)*v := by positivity
    omega
  have hh : 0 < 2*s-(a-1) ∧ 2*s-(a-1) ≤ b := by
    have : (0:ℤ) < 2*s-a+1 := by by_contra! hn;have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ a by positivity) hn;omega
    omega
  obtain ⟨S,T,h,c,k⟩ := growRect ha hb (p := a-1) (by omega) hh
  have hrow : broaden a (a-1) = a := by simp [broaden,show a-1+1=a by omega]
  rw [hrow] at k
  have w := le_trans (Nat.mul_le_mul_left a (wider hh.2)) k
  refine ⟨S,T,by omega,?_,h⟩
  rw [cap,max_eq_right (by omega)]
  have e : ((2*s-(a-1):ℕ):ℤ) = 2*s-a+1 := by omega
  rw [← e]; exact_mod_cast w

/-- Complete best-placement threshold on C_a square C_b.
t is the number of surviving vertices, s the available number of seeds. -/
theorem minimum (ha : 3 ≤ a) (hab : a ≤ b) (s t : ℕ) :
    (∃ W ⊆ (univ : Finset (Fin a × Fin b)), W.card=t ∧
      ∃ S : Finset (Fin a × Fin b), S.card ≤ s ∧ Reach torus W S W) ↔ (t:ℤ) ≤ capacity a b s := by
  rw [bestPlacement]
  constructor
  · rintro ⟨S,T,budget,size,reach⟩
    by_cases z : s=0
    · have empty : S=∅ := card_eq_zero.mp (by omega)
      have none {W U V : Finset (Fin a × Fin b)} (h : Reach torus W U V) (e : U=∅) : V=∅ := by
        induction h with
        | start _ => exact e
        | step _ _ _ _ near ih => simp_all
      have e := none reach empty
      simp [e,z,capacity] at size ⊢;omega
    by_cases span : a+b-2 ≤ 2*s
    · have := le_trans size (card_le_univ T)
      simp only [Fintype.card_prod,Fintype.card_fin] at this
      simp only [capacity,z,span,ite_false,ite_true];exact_mod_cast this
    · simp only [capacity,z,span,ite_false]
      exact le_trans (by exact_mod_cast size) (capacityUpper ha hab reach budget (by omega) (by omega))
  · intro ht
    obtain ⟨S,T,budget,size,reach⟩ := attainable ha hab s
    exact ⟨S,T,budget,by omega,reach⟩

end TorusCapacity
