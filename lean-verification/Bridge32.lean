-- This file checks the concrete input and the numerical consequences of
-- the independently computed table. It does not implement game-tree search.
import Std
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Bridge32
-- Suits S,H,D,C. Ranks 2 through 14. Seats N,E,S,W.
def north : List (List Nat) := [[12,10,9,8,7,2],[11,10,9,8,7,4],[],[2]]
def east : List (List Nat) := [[14,13,6,5,4,3],[14,13,12,5,3,2],[13],[]]
def south : List (List Nat) := [[],[6],[14,10,9,8,7,5],[11,10,9,8,7,6]]
def west : List (List Nat) := [[11],[],[12,11,6,4,3,2],[14,13,12,5,4,3]]
def hands := [north,east,south,west]
def hcp (h : List (List Nat)) := (h.flatten.map (fun r => r-10)).sum
def suit (i : Nat) := (List.range 13).map (fun r => (hands.flatMap (fun h => h[i]?.getD [])).count (r+2))
theorem legal : hands.map List.length = [4,4,4,4] ∧
    hands.map (fun h => h.flatten.length) = [13,13,13,13] ∧
    (List.range 4).map suit = List.replicate 4 (List.replicate 13 1) := by decide
theorem point_count : hands.map hcp = [3,19,5,13] ∧ hcp east + hcp west = 32 ∧
    hcp north + hcp south = 8 ∧ hcp east + hcp west - (hcp north + hcp south) = 24 := by decide
def reported : List (List Nat) :=
  [[4,6,4,6],[6,6,6,5],[4,6,5,6],[6,6,6,6],[6,6,4,6]]
theorem reported_limits : reported.map List.length = [4,4,4,4,4] ∧
    reported.flatten.all (fun n => n < 7) = true := by decide
#print axioms legal
#print axioms point_count
#print axioms reported_limits
end Bridge32
#check Bridge32.legal
#check Bridge32.point_count
#check Bridge32.reported_limits
