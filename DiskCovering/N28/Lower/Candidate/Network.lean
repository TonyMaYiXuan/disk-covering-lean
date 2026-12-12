module

public import DiskCovering.Energy.Analytic.VarianceCertificate
meta import DiskCovering.Energy.Analytic.VarianceCertificate

@[expose] public section

namespace DiskCovering.N28.Lower.Candidate
open Geometry.Basic (length)

def rodTable : Array (Fin 71 × Fin 71) := #[
  (55,9),
  (55,10),
  (56,10),
  (56,11),
  (57,11),
  (57,25),
  (58,25),
  (58,24),
  (59,24),
  (59,27),
  (60,27),
  (60,26),
  (61,26),
  (61,0),
  (62,0),
  (62,1),
  (63,1),
  (63,2),
  (64,2),
  (64,3),
  (65,3),
  (65,4),
  (66,4),
  (66,5),
  (67,5),
  (67,6),
  (68,6),
  (68,7),
  (69,7),
  (69,8),
  (70,8),
  (70,9),
  (28,0),
  (28,1),
  (28,17),
  (29,0),
  (29,17),
  (29,26),
  (30,1),
  (30,17),
  (30,22),
  (31,2),
  (31,3),
  (31,22),
  (32,3),
  (32,22),
  (32,23),
  (33,4),
  (33,5),
  (33,23),
  (34,5),
  (34,15),
  (34,23),
  (35,6),
  (35,7),
  (35,18),
  (36,6),
  (36,15),
  (36,18),
  (37,8),
  (37,18),
  (37,19),
  (38,9),
  (38,10),
  (38,19),
  (39,10),
  (39,16),
  (39,19),
  (40,11),
  (40,16),
  (40,20),
  (41,11),
  (41,20),
  (41,25),
  (42,12),
  (42,13),
  (42,16),
  (43,12),
  (43,14),
  (43,15),
  (44,12),
  (44,18),
  (44,19),
  (45,13),
  (45,14),
  (45,17),
  (46,13),
  (46,16),
  (46,20),
  (47,13),
  (47,17),
  (47,21),
  (48,13),
  (48,20),
  (48,21),
  (49,14),
  (49,15),
  (49,23),
  (50,14),
  (50,17),
  (50,22),
  (51,14),
  (51,22),
  (51,23),
  (52,17),
  (52,21),
  (52,26),
  (53,20),
  (53,21),
  (53,24),
  (54,21),
  (54,24),
  (54,27)]

/-- Vertex order: 28 centers, 27 common face witnesses, 16 boundary anchors. -/
def rods (e : Fin 113) : Fin 71 × Fin 71 :=
  rodTable[e.val]'(by simpa only [(show rodTable.size = 113 by decide +kernel)] using e.isLt)

def boundaryNodes : Finset (Fin 71) := Finset.univ.filter fun v => 55 ≤ v.val

def floors : Array ℕ := #[7343241, 10175063, 20546258, 20063261, 9826410, 7366823, 9187612, 12398002, 9552872, 6942926, 8105104, 14500819, 12846718, 7817941, 7817941, 12846718, 14500819, 8105104, 6942926, 9552872, 12398002, 9187612, 7366823, 9826410, 20063261, 20546258, 10175063, 7343241, 8677831, 10954639, 10954639, 8677831, 2600918, 2034653, 3277818, 2600918, 3277818, 2034653, 19713131, 20215974, 17667301, 2306954, 2245966, 2535877, 11964086, 13333765, 12189664, 3508448, 5047937, 5056808, 15300807, 10025873, 12722998, 3792816, 2694411, 3788322, 17418425, 11740352, 14993344, 11392655, 12619557, 12619557, 2694411, 3792816, 3788322, 17418425, 11740352, 14993344, 15300807, 10025873, 12722998, 5047937, 5056808, 3508448, 8865130, 10677672, 12622967, 8865130, 10677672, 12622967, 6661694, 7379107, 7379107, 12728216, 12728216, 17674491, 1805496, 1443683, 1256016, 820260, 879633, 666830, 5749347, 6608046, 5531420, 1805496, 1443683, 1256016, 820260, 879633, 666830, 5749347, 5531420, 6608046, 20215974, 17667301, 19713131, 12189664, 13333765, 11964086, 2535877, 2245966, 2306954]

def weightFloor (e : Fin 113) : ℚ :=
  (floors[e.val]'(by simpa only [(show floors.size = 113 by decide +kernel)] using e.isLt) : ℕ) / (1000000000 : ℚ)

def routes : Array (List (Fin 113)) := #[
  [13],
  [16],
  [17],
  [20],
  [21],
  [24],
  [25],
  [28],
  [29],
  [31],
  [2],
  [3],
  [74, 76, 66, 65, 2],
  [83, 85, 39, 38, 16],
  [84, 85, 39, 38, 16],
  [57, 56, 25],
  [66, 65, 2],
  [39, 38, 16],
  [58, 56, 25],
  [67, 65, 2],
  [70, 68, 3],
  [105, 106, 11],
  [40, 38, 16],
  [52, 50, 24],
  [7],
  [6],
  [11],
  [10]]

def route (i : Fin 28) : List (Fin 113) :=
  routes[i.val]'(by simpa only [(show routes.size = 28 by decide +kernel)] using i.isLt)

def follow : Fin 71 → List (Fin 113) → Option (Fin 71)
  | start, [] => some start
  | start, e :: es =>
    if start = (rods e).1 then follow (rods e).2 es
    else if start = (rods e).2 then follow (rods e).1 es
    else none
termination_by _ path => path.length

def pathConditions : Prop :=
  (∀ e, 0 < weightFloor e) ∧ ∀ i : Fin 28,
    (route i).Nodup ∧
    (∃ a ∈ boundaryNodes, follow (i.castLE (by decide)) (route i) = some a) ∧
    ((route i).map fun e => 1 / weightFloor e).sum < 400

instance : Decidable pathConditions := by unfold pathConditions; infer_instance

theorem routes_checked : decide pathConditions = true := by native_decide
theorem route_bounds : pathConditions := of_decide_eq_true routes_checked

end DiskCovering.N28.Lower.Candidate
