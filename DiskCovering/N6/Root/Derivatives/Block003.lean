module

public import DiskCovering.N6.Root.Derivatives.Block002

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace DiskCovering.N6.Root.Derivatives.RootCircuit
open DiskCovering.N6.Root.RootCircuit
open Ranges.RootCircuit
open Exact.Interval (deriv_sqrt_form)
open Exact.Interval
open scoped Exact.Interval.ArithmeticDAG

theorem d17_2 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => n17 (p.1,u)) (n963 p) p.2 := by
  change HasDerivAt (fun u => Real.sqrt (n16 (p.1,u)))
    (n962 p * (n17 p * 2)⁻¹) p.2
  rw [mul_comm (n17 p) 2]
  exact deriv_sqrt_form (d16_2 p hp) (Exact.Interval.ne_zero
    (by decide +kernel : 0 < Exact.Interval.Bounds.lo b16 ∨ Exact.Interval.Bounds.hi b16 < 0) (range16 p hp))

arithmetic_dag_derivatives n d range b (p : Point3) (hp : InRootBox p) at p directions [
  u => ((u,p.1.2),p.2) at p.1.1 inputs [hasDerivAt_id' p.1.1, hasDerivAt_const p.1.1 p.1.2, hasDerivAt_const p.1.1 p.2],
  u => ((p.1.1,u),p.2) at p.1.2 inputs [hasDerivAt_const p.1.2 p.1.1, hasDerivAt_id' p.1.2, hasDerivAt_const p.1.2 p.2],
  u => (p.1,u) at p.2 inputs [hasDerivAt_const p.2 p.1.1, hasDerivAt_const p.2 p.1.2, hasDerivAt_id' p.2]
] nodes [
  (48,2,966)
]

theorem d49_2 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => n49 (p.1,u)) (n967 p) p.2 := by
  change HasDerivAt (fun u => Real.sqrt (n48 (p.1,u)))
    (n966 p * (n49 p * 2)⁻¹) p.2
  rw [mul_comm (n49 p) 2]
  exact deriv_sqrt_form (d48_2 p hp) (Exact.Interval.ne_zero
    (by decide +kernel : 0 < Exact.Interval.Bounds.lo b48 ∨ Exact.Interval.Bounds.hi b48 < 0) (range48 p hp))

arithmetic_dag_derivatives n d range b (p : Point3) (hp : InRootBox p) at p directions [
  u => ((u,p.1.2),p.2) at p.1.1 inputs [hasDerivAt_id' p.1.1, hasDerivAt_const p.1.1 p.1.2, hasDerivAt_const p.1.1 p.2],
  u => ((p.1.1,u),p.2) at p.1.2 inputs [hasDerivAt_const p.1.2 p.1.1, hasDerivAt_id' p.1.2, hasDerivAt_const p.1.2 p.2],
  u => (p.1,u) at p.2 inputs [hasDerivAt_const p.2 p.1.1, hasDerivAt_const p.2 p.1.2, hasDerivAt_id' p.2]
] nodes [
  (50,2,969),
  (51,2,971),
  (52,2,972),
  (1,2,70),
  (18,2,122),
  (19,2,123),
  (20,2,973),
  (21,2,126),
  (22,2,129),
  (23,2,975),
  (28,2,141),
  (29,2,419),
  (30,2,137),
  (31,2,976),
  (39,2,977),
  (40,2,141),
  (41,2,978),
  (57,2,979),
  (58,2,980),
  (59,2,982),
  (60,2,985),
  (53,2,988),
  (54,2,991),
  (55,2,992),
  (56,2,993),
  (24,2,996),
  (25,2,997),
  (26,2,998)
]

theorem d27_2 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => n27 (p.1,u)) (n999 p) p.2 := by
  change HasDerivAt (fun u => Real.sqrt (n26 (p.1,u)))
    (n998 p * (n27 p * 2)⁻¹) p.2
  rw [mul_comm (n27 p) 2]
  exact deriv_sqrt_form (d26_2 p hp) (Exact.Interval.ne_zero
    (by decide +kernel : 0 < Exact.Interval.Bounds.lo b26 ∨ Exact.Interval.Bounds.hi b26 < 0) (range26 p hp))

arithmetic_dag_derivatives n d range b (p : Point3) (hp : InRootBox p) at p directions [
  u => ((u,p.1.2),p.2) at p.1.1 inputs [hasDerivAt_id' p.1.1, hasDerivAt_const p.1.1 p.1.2, hasDerivAt_const p.1.1 p.2],
  u => ((p.1.1,u),p.2) at p.1.2 inputs [hasDerivAt_const p.1.2 p.1.1, hasDerivAt_id' p.1.2, hasDerivAt_const p.1.2 p.2],
  u => (p.1,u) at p.2 inputs [hasDerivAt_const p.2 p.1.1, hasDerivAt_const p.2 p.1.2, hasDerivAt_id' p.2]
] nodes [
  (32,2,480),
  (33,2,1000),
  (34,2,1002),
  (35,2,1005),
  (36,2,1006),
  (37,2,1007)
]

theorem d38_2 (p : Point3) (hp : InRootBox p) :
    HasDerivAt (fun u => n38 (p.1,u)) (n1008 p) p.2 := by
  change HasDerivAt (fun u => Real.sqrt (n37 (p.1,u)))
    (n1007 p * (n38 p * 2)⁻¹) p.2
  rw [mul_comm (n38 p) 2]
  exact deriv_sqrt_form (d37_2 p hp) (Exact.Interval.ne_zero
    (by decide +kernel : 0 < Exact.Interval.Bounds.lo b37 ∨ Exact.Interval.Bounds.hi b37 < 0) (range37 p hp))

arithmetic_dag_derivatives n d range b (p : Point3) (hp : InRootBox p) at p directions [
  u => ((u,p.1.2),p.2) at p.1.1 inputs [hasDerivAt_id' p.1.1, hasDerivAt_const p.1.1 p.1.2, hasDerivAt_const p.1.1 p.2],
  u => ((p.1.1,u),p.2) at p.1.2 inputs [hasDerivAt_const p.1.2 p.1.1, hasDerivAt_id' p.1.2, hasDerivAt_const p.1.2 p.2],
  u => (p.1,u) at p.2 inputs [hasDerivAt_const p.2 p.1.1, hasDerivAt_const p.2 p.1.2, hasDerivAt_id' p.2]
] nodes [
  (42,2,1009),
  (61,2,1010),
  (62,2,1011),
  (63,2,1013),
  (64,2,1016),
  (65,2,1017),
  (66,2,1018),
  (67,2,1021),
  (68,2,1022),
  (69,2,1023),
  (278,2,70),
  (279,2,1025),
  (280,2,1026),
  (71,2,1028),
  (72,2,680),
  (73,2,681),
  (74,2,682),
  (75,2,683),
  (76,2,1029),
  (77,2,1030),
  (78,2,1031),
  (79,2,1032),
  (80,2,1033),
  (81,2,1034),
  (82,2,1036),
  (83,2,332),
  (84,2,688),
  (85,2,689),
  (86,2,692),
  (87,2,695),
  (88,2,696),
  (89,2,1038),
  (90,2,1039),
  (91,2,1042),
  (92,2,348),
  (93,2,1044),
  (94,2,1047),
  (95,2,1049),
  (96,2,1050),
  (97,2,1051),
  (98,2,1052),
  (99,2,1054),
  (100,2,1055),
  (101,2,1058),
  (102,2,1061),
  (103,2,1062),
  (104,2,1063),
  (105,2,1064),
  (106,2,1067),
  (107,2,1070),
  (108,2,1072),
  (109,2,1075),
  (110,2,1079),
  (111,2,1081),
  (112,2,1084),
  (113,2,1087),
  (114,2,1089),
  (115,2,1091),
  (116,2,1092),
  (117,2,1094),
  (118,2,1095),
  (119,2,1096),
  (120,2,400),
  (121,2,401),
  (122,2,402),
  (123,2,403),
  (124,2,1097),
  (125,2,1099),
  (126,2,408),
  (127,2,411),
  (128,2,414),
  (129,2,415),
  (130,2,1101),
  (131,2,1102),
  (132,2,141),
  (133,2,419),
  (134,2,422),
  (135,2,424),
  (136,2,427),
  (137,2,428),
  (138,2,1104),
  (139,2,1105),
  (140,2,1106),
  (141,2,141),
  (142,2,1107),
  (143,2,1108),
  (144,2,1109),
  (145,2,1111),
  (146,2,1112),
  (147,2,1115),
  (148,2,1118),
  (149,2,1119),
  (150,2,1121),
  (151,2,1124),
  (152,2,1127),
  (153,2,1128),
  (154,2,1131),
  (155,2,1134),
  (156,2,1135),
  (157,2,1136),
  (158,2,1137),
  (159,2,1140),
  (160,2,1143),
  (161,2,1144),
  (162,2,1145),
  (163,2,1146),
  (164,2,1149),
  (165,2,1152),
  (166,2,1154),
  (167,2,1156),
  (168,2,480),
  (169,2,483),
  (170,2,1158),
  (171,2,1159),
  (172,2,1161),
  (173,2,1162),
  (174,2,1165),
  (175,2,1168),
  (176,2,1169),
  (177,2,1170),
  (178,2,1171),
  (179,2,1174),
  (180,2,1177),
  (181,2,1179),
  (182,2,1180),
  (183,2,1181),
  (184,2,1182),
  (185,2,1184),
  (186,2,1185),
  (187,2,1188),
  (188,2,1191),
  (189,2,1192),
  (190,2,1193),
  (191,2,520),
  (192,2,1194),
  (193,2,1197),
  (194,2,1199),
  (195,2,1200),
  (196,2,1201),
  (197,2,1202),
  (281,2,70),
  (282,2,1204),
  (283,2,1205),
  (198,2,819),
  (199,2,820),
  (200,2,821),
  (201,2,1206),
  (202,2,1207),
  (203,2,1209),
  (204,2,827),
  (205,2,830),
  (206,2,833),
  (207,2,834),
  (208,2,1211),
  (209,2,1212),
  (210,2,1215),
  (211,2,1216),
  (212,2,1219),
  (213,2,1222),
  (214,2,1223),
  (215,2,1224)
]



end DiskCovering.N6.Root.Derivatives.RootCircuit
