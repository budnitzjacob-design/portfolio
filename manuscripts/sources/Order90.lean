import Mathlib

namespace QuasigroupSpectrum

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private def base : Fin 10 → Fin 10 → Fin 10 :=
  ![![0, 5, 9, 6, 2, 7, 3, 8, 4, 1],
  ![5, 1, 6, 9, 7, 3, 8, 4, 0, 2],
  ![1, 6, 2, 7, 9, 8, 4, 0, 5, 3],
  ![6, 2, 7, 3, 8, 9, 0, 5, 1, 4],
  ![2, 7, 3, 8, 4, 0, 9, 1, 6, 5],
  ![7, 3, 8, 4, 0, 5, 1, 9, 2, 6],
  ![3, 8, 4, 0, 5, 1, 6, 2, 9, 7],
  ![9, 4, 0, 5, 1, 6, 2, 7, 3, 8],
  ![4, 9, 5, 1, 6, 2, 7, 3, 8, 0],
  ![8, 0, 1, 2, 3, 4, 5, 6, 7, 9]]

private def offset : Fin 10 → Fin 10 → Fin 9 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 2, 0, 1, 0],
  ![1, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  ![1, 1, 1, 0, 0, 0, 0, 0, 1, 0],
  ![2, 1, 1, 3, 0, 2, 0, 0, 0, 0],
  ![0, 1, 1, 2, 3, 0, 3, 0, 0, 0],
  ![0, 0, 2, 0, 1, 2, 0, 2, 0, 0],
  ![1, 2, 1, 2, 1, 2, 1, 2, 3, 0]]

private def fiber : Fin 9 → Fin 9 → Fin 9 :=
  ![![0, 3, 6, 2, 7, 4, 1, 8, 5],
  ![7, 1, 4, 5, 0, 8, 3, 2, 6],
  ![5, 8, 2, 6, 3, 1, 7, 4, 0],
  ![4, 2, 8, 3, 6, 0, 5, 1, 7],
  ![6, 5, 0, 1, 4, 7, 8, 3, 2],
  ![1, 7, 3, 8, 2, 5, 0, 6, 4],
  ![8, 4, 1, 7, 5, 2, 6, 0, 3],
  ![2, 6, 5, 0, 8, 3, 4, 7, 1],
  ![3, 0, 7, 4, 1, 6, 2, 5, 8]]

private def leftCancel {α : Type} (f : α → α → α) :=
  ∀ a b c, f a b = f a c → b = c

private def rightCancel {α : Type} (f : α → α → α) :=
  ∀ a b c, f b a = f c a → b = c

private theorem baseL : leftCancel base := by unfold leftCancel; decide +kernel
private theorem baseR : rightCancel base := by unfold rightCancel; decide +kernel
private theorem fiberL : leftCancel fiber := by unfold leftCancel; decide +kernel
private theorem fiberR : rightCancel fiber := by unfold rightCancel; decide +kernel
private theorem baseId : ∀ u, base u u = u := by decide +kernel
private theorem fiberId : ∀ a, fiber a a = a := by decide +kernel
private theorem fiberAssoc : ∀ a b c, fiber (fiber a b) c = fiber a (fiber b c) →
    a = b ∧ b = c := by decide +kernel
private theorem constraints : ∀ u v w, base (base u v) w = base u (base v w) →
    (u = v ∧ v = w) ∨
    (u ≠ v ∧ v ≠ w ∧ base u v ≠ w ∧ u ≠ base v w ∧
    offset u v + offset (base u v) w ≠ offset v w + offset u (base v w)) := by
  decide +kernel

private abbrev T := Fin 10 × Fin 9
private def op (x y : T) : T :=
  (base x.1 y.1, if x.1 = y.1 then fiber x.2 y.2 else x.2 + y.2 + offset x.1 y.1)

private theorem opL : leftCancel op := by
  intro ⟨u,a⟩ ⟨v,b⟩ ⟨w,c⟩ h
  have hv := baseL u v w (congrArg Prod.fst h)
  subst w
  have hs := congrArg Prod.snd h
  by_cases e : u = v
  · simp [op,e] at hs
    exact Prod.ext rfl (fiberL a b c hs)
  · simp [op,e] at hs
    exact Prod.ext rfl hs

private theorem opR : rightCancel op := by
  intro ⟨u,a⟩ ⟨v,b⟩ ⟨w,c⟩ h
  have hv := baseR u v w (congrArg Prod.fst h)
  subst w
  have hs := congrArg Prod.snd h
  by_cases e : v = u
  · simp [op,e] at hs
    exact Prod.ext rfl (fiberR a b c hs)
  · simp [op,e] at hs
    exact Prod.ext rfl hs

private theorem opAssoc (x y z : T) (h : op (op x y) z = op x (op y z)) :
    x = y ∧ y = z := by
  obtain ⟨u,a⟩ := x
  obtain ⟨v,b⟩ := y
  obtain ⟨w,c⟩ := z
  have hs := congrArg Prod.snd h
  rcases constraints u v w (congrArg Prod.fst h) with he | ⟨h1,h2,h3,h4,hn⟩
  · obtain ⟨rfl,rfl⟩ := he
    simp [op,baseId] at hs
    obtain ⟨hb,hc⟩ := fiberAssoc a b c hs
    exact ⟨Prod.ext rfl hb,Prod.ext rfl hc⟩
  · simp [op,h1,h2,h3,h4] at hs
    exfalso
    apply hn
    apply add_left_cancel (a := a+b+c)
    calc
      a+b+c+(offset u v+offset (base u v) w)
          = a+b+offset u v+c+offset (base u v) w := by abel
      _ = a+(b+c+offset v w)+offset u (base v w) := hs
      _ = a+b+c+(offset v w+offset u (base v w)) := by abel

theorem order90 :
    Fintype.card (Fin 10 × Fin 9) = 90 ∧
    ∃ f : (Fin 10 × Fin 9) → (Fin 10 × Fin 9) → (Fin 10 × Fin 9),
      (∀ x, Function.Bijective (f x)) ∧
      (∀ y, Function.Bijective (fun x => f x y)) ∧
      (∀ x, f x x = x) ∧
      (∀ x y z, f (f x y) z = f x (f y z) → x = y ∧ y = z) := by
  refine ⟨by simp,op,?_,?_,?_,opAssoc⟩
  · exact fun x => ⟨fun {_ _} h => opL x _ _ h,
      Finite.injective_iff_surjective.mp (fun {_ _} h => opL x _ _ h)⟩
  · exact fun y => ⟨fun {_ _} h => opR y _ _ h,
      Finite.injective_iff_surjective.mp (fun {_ _} h => opR y _ _ h)⟩
  · rintro ⟨u,a⟩
    simp [op,baseId,fiberId]

end QuasigroupSpectrum
