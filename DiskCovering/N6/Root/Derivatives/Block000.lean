module

public import DiskCovering.N6.Root.CenterRanges

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace DiskCovering.N6.Root.Derivatives.RootCircuit
open DiskCovering.N6.Root.RootCircuit
open Ranges.RootCircuit
open Exact.Interval (deriv_sqrt_form)
open Exact.Interval
open scoped Exact.Interval.ArithmeticDAG

arithmetic_dag_derivatives n d range b (p : Point3) (hp : InRootBox p) at p directions [
  u => ((u,p.1.2),p.2) at p.1.1 inputs [hasDerivAt_id' p.1.1, hasDerivAt_const p.1.1 p.1.2, hasDerivAt_const p.1.1 p.2],
  u => ((p.1.1,u),p.2) at p.1.2 inputs [hasDerivAt_const p.1.2 p.1.1, hasDerivAt_id' p.1.2, hasDerivAt_const p.1.2 p.2],
  u => (p.1,u) at p.2 inputs [hasDerivAt_const p.2 p.1.1, hasDerivAt_const p.2 p.1.2, hasDerivAt_id' p.2]
] nodes [
  (4,0,70),
  (0,0,4),
  (3,0,74),
  (5,0,75),
  (2,0,70),
  (6,0,78),
  (7,0,79),
  (8,0,80),
  (9,0,81),
  (10,0,70),
  (11,0,85),
  (12,0,88),
  (13,0,90),
  (43,0,93),
  (44,0,96),
  (45,0,97),
  (46,0,98),
  (47,0,100),
  (14,0,103),
  (15,0,104),
  (16,0,105)
]

theorem d17_0 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => n17 ((u,p.1.2),p.2)) (n108 p) p.1.1 := by
  change HasDerivAt (fun u => Real.sqrt (n16 ((u,p.1.2),p.2)))
    (n105 p * (n17 p * 2)⁻¹) p.1.1
  rw [mul_comm (n17 p) 2]
  exact deriv_sqrt_form (d16_0 p hp) (Exact.Interval.ne_zero
    (by decide +kernel : 0 < Exact.Interval.Bounds.lo b16 ∨ Exact.Interval.Bounds.hi b16 < 0) (range16 p hp))

arithmetic_dag_derivatives n d range b (p : Point3) (hp : InRootBox p) at p directions [
  u => ((u,p.1.2),p.2) at p.1.1 inputs [hasDerivAt_id' p.1.1, hasDerivAt_const p.1.1 p.1.2, hasDerivAt_const p.1.1 p.2],
  u => ((p.1.1,u),p.2) at p.1.2 inputs [hasDerivAt_const p.1.2 p.1.1, hasDerivAt_id' p.1.2, hasDerivAt_const p.1.2 p.2],
  u => (p.1,u) at p.2 inputs [hasDerivAt_const p.2 p.1.1, hasDerivAt_const p.2 p.1.2, hasDerivAt_id' p.2]
] nodes [
  (48,0,111)
]

theorem d49_0 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => n49 ((u,p.1.2),p.2)) (n114 p) p.1.1 := by
  change HasDerivAt (fun u => Real.sqrt (n48 ((u,p.1.2),p.2)))
    (n111 p * (n49 p * 2)⁻¹) p.1.1
  rw [mul_comm (n49 p) 2]
  exact deriv_sqrt_form (d48_0 p hp) (Exact.Interval.ne_zero
    (by decide +kernel : 0 < Exact.Interval.Bounds.lo b48 ∨ Exact.Interval.Bounds.hi b48 < 0) (range48 p hp))

arithmetic_dag_derivatives n d range b (p : Point3) (hp : InRootBox p) at p directions [
  u => ((u,p.1.2),p.2) at p.1.1 inputs [hasDerivAt_id' p.1.1, hasDerivAt_const p.1.1 p.1.2, hasDerivAt_const p.1.1 p.2],
  u => ((p.1.1,u),p.2) at p.1.2 inputs [hasDerivAt_const p.1.2 p.1.1, hasDerivAt_id' p.1.2, hasDerivAt_const p.1.2 p.2],
  u => (p.1,u) at p.2 inputs [hasDerivAt_const p.2 p.1.1, hasDerivAt_const p.2 p.1.2, hasDerivAt_id' p.2]
] nodes [
  (50,0,116),
  (51,0,118),
  (52,0,119),
  (1,0,70),
  (18,0,122),
  (19,0,123),
  (20,0,124),
  (21,0,126),
  (22,0,129),
  (23,0,131),
  (28,0,132),
  (29,0,133),
  (30,0,137),
  (31,0,139),
  (39,0,140),
  (40,0,141),
  (41,0,142),
  (57,0,143),
  (58,0,144),
  (59,0,146),
  (60,0,149),
  (53,0,153),
  (54,0,156),
  (55,0,157),
  (56,0,158),
  (24,0,161),
  (25,0,162),
  (26,0,163)
]

theorem d27_0 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => n27 ((u,p.1.2),p.2)) (n166 p) p.1.1 := by
  change HasDerivAt (fun u => Real.sqrt (n26 ((u,p.1.2),p.2)))
    (n163 p * (n27 p * 2)⁻¹) p.1.1
  rw [mul_comm (n27 p) 2]
  exact deriv_sqrt_form (d26_0 p hp) (Exact.Interval.ne_zero
    (by decide +kernel : 0 < Exact.Interval.Bounds.lo b26 ∨ Exact.Interval.Bounds.hi b26 < 0) (range26 p hp))

arithmetic_dag_derivatives n d range b (p : Point3) (hp : InRootBox p) at p directions [
  u => ((u,p.1.2),p.2) at p.1.1 inputs [hasDerivAt_id' p.1.1, hasDerivAt_const p.1.1 p.1.2, hasDerivAt_const p.1.1 p.2],
  u => ((p.1.1,u),p.2) at p.1.2 inputs [hasDerivAt_const p.1.2 p.1.1, hasDerivAt_id' p.1.2, hasDerivAt_const p.1.2 p.2],
  u => (p.1,u) at p.2 inputs [hasDerivAt_const p.2 p.1.1, hasDerivAt_const p.2 p.1.2, hasDerivAt_id' p.2]
] nodes [
  (32,0,168),
  (33,0,171),
  (34,0,173),
  (35,0,176),
  (36,0,177),
  (37,0,178)
]

theorem d38_0 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => n38 ((u,p.1.2),p.2)) (n181 p) p.1.1 := by
  change HasDerivAt (fun u => Real.sqrt (n37 ((u,p.1.2),p.2)))
    (n178 p * (n38 p * 2)⁻¹) p.1.1
  rw [mul_comm (n38 p) 2]
  exact deriv_sqrt_form (d37_0 p hp) (Exact.Interval.ne_zero
    (by decide +kernel : 0 < Exact.Interval.Bounds.lo b37 ∨ Exact.Interval.Bounds.hi b37 < 0) (range37 p hp))

arithmetic_dag_derivatives n d range b (p : Point3) (hp : InRootBox p) at p directions [
  u => ((u,p.1.2),p.2) at p.1.1 inputs [hasDerivAt_id' p.1.1, hasDerivAt_const p.1.1 p.1.2, hasDerivAt_const p.1.1 p.2],
  u => ((p.1.1,u),p.2) at p.1.2 inputs [hasDerivAt_const p.1.2 p.1.1, hasDerivAt_id' p.1.2, hasDerivAt_const p.1.2 p.2],
  u => (p.1,u) at p.2 inputs [hasDerivAt_const p.2 p.1.1, hasDerivAt_const p.2 p.1.2, hasDerivAt_id' p.2]
] nodes [
  (42,0,182),
  (61,0,183),
  (62,0,184),
  (63,0,186),
  (64,0,189),
  (65,0,190),
  (66,0,192),
  (67,0,195),
  (68,0,196),
  (69,0,197),
  (4,1,70),
  (0,1,70),
  (3,1,199),
  (5,1,200),
  (2,1,70),
  (6,1,78),
  (7,1,79),
  (8,1,201),
  (9,1,202),
  (10,1,70),
  (11,1,204),
  (12,1,207),
  (13,1,209),
  (43,1,93),
  (44,1,96),
  (45,1,97),
  (46,1,98),
  (47,1,211),
  (14,1,214),
  (15,1,215),
  (16,1,216)
]

theorem d17_1 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => n17 ((p.1.1,u),p.2)) (n217 p) p.1.2 := by
  change HasDerivAt (fun u => Real.sqrt (n16 ((p.1.1,u),p.2)))
    (n216 p * (n17 p * 2)⁻¹) p.1.2
  rw [mul_comm (n17 p) 2]
  exact deriv_sqrt_form (d16_1 p hp) (Exact.Interval.ne_zero
    (by decide +kernel : 0 < Exact.Interval.Bounds.lo b16 ∨ Exact.Interval.Bounds.hi b16 < 0) (range16 p hp))

arithmetic_dag_derivatives n d range b (p : Point3) (hp : InRootBox p) at p directions [
  u => ((u,p.1.2),p.2) at p.1.1 inputs [hasDerivAt_id' p.1.1, hasDerivAt_const p.1.1 p.1.2, hasDerivAt_const p.1.1 p.2],
  u => ((p.1.1,u),p.2) at p.1.2 inputs [hasDerivAt_const p.1.2 p.1.1, hasDerivAt_id' p.1.2, hasDerivAt_const p.1.2 p.2],
  u => (p.1,u) at p.2 inputs [hasDerivAt_const p.2 p.1.1, hasDerivAt_const p.2 p.1.2, hasDerivAt_id' p.2]
] nodes [
  (48,1,111)
]

theorem d49_1 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => n49 ((p.1.1,u),p.2)) (n114 p) p.1.2 := by
  change HasDerivAt (fun u => Real.sqrt (n48 ((p.1.1,u),p.2)))
    (n111 p * (n49 p * 2)⁻¹) p.1.2
  rw [mul_comm (n49 p) 2]
  exact deriv_sqrt_form (d48_1 p hp) (Exact.Interval.ne_zero
    (by decide +kernel : 0 < Exact.Interval.Bounds.lo b48 ∨ Exact.Interval.Bounds.hi b48 < 0) (range48 p hp))

arithmetic_dag_derivatives n d range b (p : Point3) (hp : InRootBox p) at p directions [
  u => ((u,p.1.2),p.2) at p.1.1 inputs [hasDerivAt_id' p.1.1, hasDerivAt_const p.1.1 p.1.2, hasDerivAt_const p.1.1 p.2],
  u => ((p.1.1,u),p.2) at p.1.2 inputs [hasDerivAt_const p.1.2 p.1.1, hasDerivAt_id' p.1.2, hasDerivAt_const p.1.2 p.2],
  u => (p.1,u) at p.2 inputs [hasDerivAt_const p.2 p.1.1, hasDerivAt_const p.2 p.1.2, hasDerivAt_id' p.2]
] nodes [
  (50,1,116),
  (51,1,219),
  (52,1,220),
  (1,1,4),
  (18,1,223),
  (19,1,224),
  (20,1,225),
  (21,1,227),
  (22,1,230),
  (23,1,232),
  (28,1,141),
  (29,1,233),
  (30,1,137),
  (31,1,235),
  (39,1,236),
  (40,1,132),
  (41,1,237),
  (57,1,238),
  (58,1,239),
  (59,1,241),
  (60,1,244),
  (53,1,246),
  (54,1,248),
  (55,1,249),
  (56,1,250),
  (24,1,253),
  (25,1,254),
  (26,1,255)
]

theorem d27_1 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => n27 ((p.1.1,u),p.2)) (n256 p) p.1.2 := by
  change HasDerivAt (fun u => Real.sqrt (n26 ((p.1.1,u),p.2)))
    (n255 p * (n27 p * 2)⁻¹) p.1.2
  rw [mul_comm (n27 p) 2]
  exact deriv_sqrt_form (d26_1 p hp) (Exact.Interval.ne_zero
    (by decide +kernel : 0 < Exact.Interval.Bounds.lo b26 ∨ Exact.Interval.Bounds.hi b26 < 0) (range26 p hp))

arithmetic_dag_derivatives n d range b (p : Point3) (hp : InRootBox p) at p directions [
  u => ((u,p.1.2),p.2) at p.1.1 inputs [hasDerivAt_id' p.1.1, hasDerivAt_const p.1.1 p.1.2, hasDerivAt_const p.1.1 p.2],
  u => ((p.1.1,u),p.2) at p.1.2 inputs [hasDerivAt_const p.1.2 p.1.1, hasDerivAt_id' p.1.2, hasDerivAt_const p.1.2 p.2],
  u => (p.1,u) at p.2 inputs [hasDerivAt_const p.2 p.1.1, hasDerivAt_const p.2 p.1.2, hasDerivAt_id' p.2]
] nodes [
  (32,1,257),
  (33,1,259),
  (34,1,261),
  (35,1,264),
  (36,1,265),
  (37,1,266)
]

theorem d38_1 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => n38 ((p.1.1,u),p.2)) (n267 p) p.1.2 := by
  change HasDerivAt (fun u => Real.sqrt (n37 ((p.1.1,u),p.2)))
    (n266 p * (n38 p * 2)⁻¹) p.1.2
  rw [mul_comm (n38 p) 2]
  exact deriv_sqrt_form (d37_1 p hp) (Exact.Interval.ne_zero
    (by decide +kernel : 0 < Exact.Interval.Bounds.lo b37 ∨ Exact.Interval.Bounds.hi b37 < 0) (range37 p hp))

arithmetic_dag_derivatives n d range b (p : Point3) (hp : InRootBox p) at p directions [
  u => ((u,p.1.2),p.2) at p.1.1 inputs [hasDerivAt_id' p.1.1, hasDerivAt_const p.1.1 p.1.2, hasDerivAt_const p.1.1 p.2],
  u => ((p.1.1,u),p.2) at p.1.2 inputs [hasDerivAt_const p.1.2 p.1.1, hasDerivAt_id' p.1.2, hasDerivAt_const p.1.2 p.2],
  u => (p.1,u) at p.2 inputs [hasDerivAt_const p.2 p.1.1, hasDerivAt_const p.2 p.1.2, hasDerivAt_id' p.2]
] nodes [
  (42,1,268),
  (61,1,269),
  (62,1,270),
  (63,1,272),
  (64,1,275),
  (65,1,276),
  (66,1,192),
  (67,1,195),
  (68,1,196),
  (69,1,277),
  (70,0,70),
  (278,0,70),
  (279,0,313),
  (280,0,314),
  (71,0,316),
  (72,0,318),
  (73,0,319),
  (74,0,320),
  (75,0,321),
  (76,0,323),
  (77,0,324),
  (78,0,325),
  (79,0,326),
  (80,0,327),
  (81,0,328),
  (82,0,331),
  (83,0,332),
  (84,0,333),
  (85,0,334),
  (86,0,337),
  (87,0,340),
  (88,0,341),
  (89,0,343),
  (90,0,344),
  (91,0,347),
  (92,0,348),
  (93,0,349),
  (94,0,352),
  (95,0,353),
  (96,0,354),
  (97,0,355),
  (98,0,356),
  (99,0,358),
  (100,0,359),
  (101,0,362),
  (102,0,364),
  (103,0,365),
  (104,0,366),
  (105,0,367),
  (106,0,371),
  (107,0,374),
  (108,0,376),
  (109,0,379),
  (110,0,382),
  (111,0,383),
  (112,0,387),
  (113,0,390),
  (114,0,392),
  (115,0,394),
  (116,0,395),
  (117,0,397),
  (118,0,398),
  (119,0,399),
  (120,0,400),
  (121,0,401),
  (122,0,402),
  (123,0,403),
  (124,0,404),
  (125,0,407),
  (126,0,408)
]



end DiskCovering.N6.Root.Derivatives.RootCircuit
