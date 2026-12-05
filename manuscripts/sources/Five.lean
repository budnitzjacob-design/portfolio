import NNIParsimony.Main

/- Five rooted subtrees are attached in the same positions within each
   block in both competitors. The core score is the Fitch cost above the
   five attachments. Their intrinsic scores are carried by the exponents. -/
namespace FiveBlocks
open NNIParsimony Polynomial
noncomputable section

def average (p : Profile) (f : Shade → Poly) : Poly :=
  p.zero * f .zero + p.one * f .one + p.both * f .both

theorem average_eq_sum (xs : List Outcome) (f : Shade → Poly) :
    average (profile xs) f = (xs.map (fun o => X ^ o.score * f o.shade)).sum := by
  induction xs with
  | nil => simp [profile, emptyProfile, average]
  | cons o os ih =>
    simp only [profile, List.map_cons, List.sum_cons, ← ih]
    rcases o with ⟨s,n⟩
    cases s <;> simp [atomProfile, plusProfile, average] <;> ring

def leafState (s : Shade) : Outcome := ⟨s,0⟩

-- Layout ((u,v),w) | (y,z); the edge root has degree two.
def core (u v w y z : Shade) : ℕ :=
  (joinOutcome (joinOutcome (joinOutcome (leafState u) (leafState v)) (leafState w))
    (joinOutcome (leafState y) (leafState z))).score

def term (sameMiddle : Bool) (u v w y z : Shade) : Poly :=
  let l := core u v w y z
  let r := if sameMiddle then core u y w v z else core u w y v z
  Polynomial.C ((r : ℤ) - (l : ℤ)) * X ^ l

def gap (s : Bool) (a b c d e : BTree) : Poly :=
  average (profile (outcomes a)) fun u =>
  average (profile (outcomes b)) fun v =>
  average (profile (outcomes c)) fun w =>
  average (profile (outcomes d)) fun y =>
  average (profile (outcomes e)) fun z => term s u v w y z

private def symmetric (s h : Poly) : Profile := ⟨s,s,h⟩

set_option maxHeartbeats 4000000 in
private theorem evaluate (s : Bool) (a b c d e h i j m n : Poly) :
    (average (symmetric a h) fun u =>
     average (symmetric b i) fun v =>
     average (symmetric c j) fun w =>
     average (symmetric d m) fun y =>
     average (symmetric e n) fun z => term s u v w y z) =
    2*(X-X^2)*((a*c+a*j+h*c)*b*d*e +
      (d*e+d*n+m*e)*a*b*c + (if s then i*a*c*d*e else 0)) := by
  cases s <;>
    simp [average,symmetric,term,core,leafState,joinOutcome,fitchBump,fitchShade] <;> ring

def residual (b : BTree) (a c d e : BTree) : Poly :=
  2 * (X - X^2) *
    ((2*X*fibPoly (b.leaves-1))*fibPoly a.leaves*fibPoly c.leaves*fibPoly d.leaves*fibPoly e.leaves)

theorem decomposition (s : Bool) (a b c d e : BTree) :
    gap s a b c d e = nniGap (.fork a c) b d e +
      nniGap (.fork d e) a b c + (if s then residual b a c d e else 0) := by
  unfold gap
  simp only [tree_profile]
  change (average (symmetric _ _) fun u =>
    average (symmetric _ _) fun v => average (symmetric _ _) fun w =>
    average (symmetric _ _) fun y => average (symmetric _ _) fun z =>
    term s u v w y z) = _
  rw [evaluate, nni_gap_fibonacci, nni_gap_fibonacci]
  simp only [BTree.leaves, fib_singleton_add a.leaves c.leaves (leaves_positive _) (leaves_positive _),
    fib_singleton_add d.leaves e.leaves (leaves_positive _) (leaves_positive _)]
  cases s <;> simp [residual] <;> ring

theorem different_middle_positive (a b c d e : BTree) (k : ℕ)
    (hk : 2 ≤ k) (hn : 3*k+3 ≤ a.leaves+b.leaves+c.leaves+d.leaves+e.leaves) :
    0 < (gap false a b c d e).coeff k := by
  rw [decomposition]
  simp only [Bool.false_eq_true, ite_false, add_zero, coeff_add]
  apply add_pos
  · apply nni_positive _ _ _ _ k hk
    simp only [BTree.leaves]; omega
  · apply nni_positive _ _ _ _ k hk
    simp only [BTree.leaves]; omega

private theorem residual_nonneg (a b c d e : BTree) (k : ℕ)
    (hk : 2 ≤ k) (hn : 3*k+3 ≤ a.leaves+b.leaves+c.leaves+d.leaves+e.leaves) :
    0 ≤ (residual b a c d e).coeff k := by
  by_cases hb : b.leaves ≤ 1
  · have h : b.leaves-1 = 0 := by omega
    simp [residual,h]
  let ns := [b.leaves-3,a.leaves-2,c.leaves-2,d.leaves-2,e.leaves-2]
  have hs : residual b a c d e = 4 * (X^2 * forestPoly ns - X^3 * forestPoly ns) := by
    have hb' : 0 < b.leaves - 1 := by omega
    unfold residual
    rw [fib_as_path _ hb', fib_as_path _ (leaves_positive a), fib_as_path _ (leaves_positive c),
      fib_as_path _ (leaves_positive d),fib_as_path _ (leaves_positive e)]
    have h : b.leaves-1-2 = b.leaves-3 := by omega
    simp only [h,ns,forestPoly]
    ring
  rw [hs]
  by_cases h : k = 2
  · subst k
    simp [coeff_ofNat_mul,coeff_X_pow_mul',forest_coeff_zero]
  obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
  have size : 3*j+1 ≤ ns.sum := by
    simp only [ns,List.sum_cons,List.sum_nil]
    omega
  have inc := forest_coeff_increasing ns j size
  rw [coeff_ofNat_mul,coeff_sub]
  have h2 : j+3 = (j+1)+2 := by omega
  simp only [show (j+3) = j+1+2 from h2, coeff_X_pow_mul]
  omega

theorem positive (s : Bool) (a b c d e : BTree) (k : ℕ)
    (hk : 2 ≤ k) (hn : 3*k+3 ≤ a.leaves+b.leaves+c.leaves+d.leaves+e.leaves) :
    0 < (gap s a b c d e).coeff k := by
  have base := different_middle_positive a b c d e k hk hn
  cases s with
  | false => exact base
  | true =>
    rw [decomposition] at base ⊢
    simp only [Bool.false_eq_true,ite_false,add_zero,ite_true,coeff_add] at base ⊢
    have h := residual_nonneg a b c d e k hk hn
    omega

-- One entry in each list for each literal binary leaf assignment.
def sumOutcomes (t : BTree) (f : Shade → Poly) : Poly :=
  ((outcomes t).map (fun o => X ^ o.score * f o.shade)).sum

private theorem sumOutcomes_eq (t : BTree) (f : Shade → Poly) :
    sumOutcomes t f = average (profile (outcomes t)) f :=
  (average_eq_sum (outcomes t) f).symm

theorem exact_layer (s : Bool) (a b c d e : BTree) (k : ℕ)
    (hk : 1 ≤ k) (hn : 3*k+3 ≤ a.leaves+b.leaves+c.leaves+d.leaves+e.leaves) :
    0 < (sumOutcomes a fun u => sumOutcomes b fun v =>
         sumOutcomes c fun w => sumOutcomes d fun y =>
         sumOutcomes e fun z => term s u v w y z).coeff k := by
  simp only [sumOutcomes_eq]
  change 0 < (gap s a b c d e).coeff k
  by_cases h : 2 ≤ k
  · exact positive s a b c d e k h hn
  have h1 : k = 1 := by omega
  subst k
  rw [decomposition]
  have hr : (residual b a c d e).coeff 1 = 0 := by
    unfold residual
    have factor (p q r t u : Poly) :
        2*(X-X^2)*(2*X*p*q*r*t*u) = X^2 * (4*(1-X)*p*q*r*t*u) := by ring
    rw [factor]
    simp [coeff_X_pow_mul']
  cases s <;> simp [nni_gap_one,hr]

#print axioms exact_layer

end
end FiveBlocks
