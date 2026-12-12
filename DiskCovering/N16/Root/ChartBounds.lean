module

public import DiskCovering.N16.Root.Definition
public import DiskCovering.Geometry.Basic.Planar

@[expose] public section

/-! Identities and certified bounds for the stationary chart on the actual root box. -/

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace DiskCovering.N16.Root
open Geometry.Basic (cross)

open DiskCovering.N16.Root
namespace Balance

open scoped BigOperators
open Filter
open scoped Topology
noncomputable section

theorem circuit_b (p : Point) : Root.Circuit.n15 p = b p.1 p.2 := by
  simp only [Root.Circuit.n15, Root.Circuit.n13, Root.Circuit.n12,
    Root.Circuit.n8, Root.Circuit.n5, Root.Circuit.n4, Root.Circuit.n2,
    Root.Circuit.n3, Root.Circuit.n7, Root.Circuit.n6,
    Root.Circuit.n14, Root.Circuit.n9, Root.Circuit.n1, Root.Circuit.n0]
  unfold b s
  field_simp [ne_of_gt (show (0:ℝ) < 1+p.1^2 by positivity)]
  ring

theorem circuit_c (p : Point) : Root.Circuit.n26 p = c p.1 p.2 := by
  simp only [Root.Circuit.n26, Root.Circuit.n25, Root.Circuit.n3,
    Root.Circuit.n24, Root.Circuit.n23, Root.Circuit.n22,
    Root.Circuit.n21, Root.Circuit.n20, Root.Circuit.n19,
    Root.Circuit.n18, Root.Circuit.n17, Root.Circuit.n16,
    Root.Circuit.n8, Root.Circuit.n5, Root.Circuit.n4,
    Root.Circuit.n2, Root.Circuit.n7, Root.Circuit.n6,
    Root.Circuit.n1, Root.Circuit.n0]
  unfold c s
  congr 1
  field_simp [ne_of_gt (show (0:ℝ) < 1+p.1^2 by positivity)]
  ring

theorem circuit_g (p : Point) : Root.Circuit.n29 p = g p.1 p.2 := by
  simp [Root.Circuit.n29, Root.Circuit.n28, Root.Circuit.n27,
    Root.Circuit.n11, Root.Circuit.n10, Root.Circuit.n9,
    Root.Circuit.n0, Root.Circuit.n1, Root.Circuit.n7,
    Root.Circuit.n6, Root.Circuit.n3, Root.Circuit.n2,
    Root.Circuit.n14, g, h]
  field_simp [ne_of_gt (show (0:ℝ) < 1+p.1^2 by positivity)]

theorem circuit_f (p : Point) : Root.Circuit.n38 p = f p.1 p.2 := by
  simp [Root.Circuit.n38, Root.Circuit.n37, Root.Circuit.n36,
    Root.Circuit.n35, Root.Circuit.n34, Root.Circuit.n33,
    Root.Circuit.n32, Root.Circuit.n31, Root.Circuit.n30,
    Root.Circuit.n22, Root.Circuit.n21, Root.Circuit.n11, Root.Circuit.n10,
    Root.Circuit.n9, Root.Circuit.n1, Root.Circuit.n7,
    Root.Circuit.n6, Root.Circuit.n3, Root.Circuit.n2,
    Root.Circuit.n0, f, h]
  congr 1
  field_simp [ne_of_gt (show (0:ℝ) < 1+p.1^2 by positivity)]
  ring

theorem circuit_wx (p : Point) :
    Root.Circuit.n49 p = (W p.1 p.2).1 := by
  have hb : Root.Circuit.n15 p = b p.1 p.2 := by
    simp only [Root.Circuit.n15, Root.Circuit.n13, Root.Circuit.n12,
      Root.Circuit.n8, Root.Circuit.n5, Root.Circuit.n4, Root.Circuit.n2,
      Root.Circuit.n3, Root.Circuit.n7, Root.Circuit.n6,
      Root.Circuit.n14, Root.Circuit.n9, Root.Circuit.n1, Root.Circuit.n0]
    unfold b s
    field_simp [ne_of_gt (show (0:ℝ) < 1+p.1^2 by positivity)]
    ring
  have hc : Root.Circuit.n26 p = c p.1 p.2 := by
    simp only [Root.Circuit.n26, Root.Circuit.n25, Root.Circuit.n3,
      Root.Circuit.n24, Root.Circuit.n23, Root.Circuit.n22,
      Root.Circuit.n21, Root.Circuit.n20, Root.Circuit.n19,
      Root.Circuit.n18, Root.Circuit.n17, Root.Circuit.n16,
      Root.Circuit.n8, Root.Circuit.n5, Root.Circuit.n4,
      Root.Circuit.n2, Root.Circuit.n7, Root.Circuit.n6,
      Root.Circuit.n1, Root.Circuit.n0]
    unfold c s
    congr 1
    field_simp [ne_of_gt (show (0:ℝ) < 1+p.1^2 by positivity)]
    ring
  simp only [Root.Circuit.n49, Root.Circuit.n47, Root.Circuit.n46,
    Root.Circuit.n39, Root.Circuit.n48, Root.Circuit.n41,
    Root.Circuit.n40, Root.Circuit.n45, Root.Circuit.n1]
  rw [hb,hc]
  simp [W]
  ring

theorem circuit_wy (p : Point) :
    Root.Circuit.n53 p = (W p.1 p.2).2 := by
  simp only [Root.Circuit.n53, Root.Circuit.n52, Root.Circuit.n51,
    Root.Circuit.n50, Root.Circuit.n48,
    Root.Circuit.n41, Root.Circuit.n39, Root.Circuit.n40,
    Root.Circuit.n9, Root.Circuit.n1]
  rw [circuit_b,circuit_c]
  simp [W]
  ring

theorem circuit_vx (p : Point) :
    Root.Circuit.n57 p = (V p.1 p.2).1 := by
  simp only [Root.Circuit.n57, Root.Circuit.n55, Root.Circuit.n54,
    Root.Circuit.n56, Root.Circuit.n44, Root.Circuit.n42,
    Root.Circuit.n43, Root.Circuit.n50, Root.Circuit.n9,
    Root.Circuit.n1]
  rw [circuit_f,circuit_g]
  simp [V]
  ring

theorem circuit_vy (p : Point) :
    Root.Circuit.n61 p = (V p.1 p.2).2 := by
  simp only [Root.Circuit.n61, Root.Circuit.n60, Root.Circuit.n59,
    Root.Circuit.n58, Root.Circuit.n56, Root.Circuit.n44,
    Root.Circuit.n42, Root.Circuit.n43, Root.Circuit.n1]
  rw [circuit_f,circuit_g]
  simp [V]
  ring

theorem circuit_s (p : Point) : Root.Circuit.n8 p = s p.1 := by
  simp [Root.Circuit.n8, Root.Circuit.n5, Root.Circuit.n4,
    Root.Circuit.n2, Root.Circuit.n3, Root.Circuit.n7,
    Root.Circuit.n6, Root.Circuit.n0, s]
  field_simp [ne_of_gt (show (0:ℝ) < 1+p.1^2 by positivity)]
  ring

theorem circuit_n63 (p : Point) :
    Root.Circuit.n63 p = 2*((W p.1 p.2).1-s p.1) := by
  simp only [Root.Circuit.n63, Root.Circuit.n62, Root.Circuit.n16, Root.Circuit.n9]
  rw [circuit_wx,circuit_s]
  ring

theorem circuit_n65 (p : Point) :
    Root.Circuit.n65 p = 2*((W p.1 p.2).2-1) := by
  simp only [Root.Circuit.n65, Root.Circuit.n64, Root.Circuit.n18,
    Root.Circuit.n3, Root.Circuit.n9]
  rw [circuit_wy]
  ring

theorem circuit_n67 (p : Point) :
    Root.Circuit.n67 p = 2*((V p.1 p.2).1-s p.1) := by
  simp only [Root.Circuit.n67, Root.Circuit.n66, Root.Circuit.n16,
    Root.Circuit.n9]
  rw [circuit_vx,circuit_s]
  ring

theorem circuit_n69 (p : Point) :
    Root.Circuit.n69 p = 2*((V p.1 p.2).2-1) := by
  simp only [Root.Circuit.n69, Root.Circuit.n68, Root.Circuit.n18,
    Root.Circuit.n3, Root.Circuit.n9]
  rw [circuit_vy]
  ring

theorem circuit_n74 (p : Point) :
    Root.Circuit.n74 p = p.2^2-(s p.1)^2-1 := by
  simp only [Root.Circuit.n74, Root.Circuit.n73, Root.Circuit.n70,
    Root.Circuit.n72, Root.Circuit.n71, Root.Circuit.n1,
    Root.Circuit.n18, Root.Circuit.n3]
  rw [circuit_s]
  ring

theorem circuit_n78 (p : Point) :
    Root.Circuit.n78 p = delta p.1 p.2 := by
  simp only [Root.Circuit.n78, Root.Circuit.n75, Root.Circuit.n77,
    Root.Circuit.n76]
  rw [circuit_n63,circuit_n65,circuit_n67,circuit_n69]
  rfl

theorem circuit_n80 (p : Point) :
    Root.Circuit.n80 p =
      2*((V p.1 p.2).2-1)-2*((W p.1 p.2).2-1) := by
  simp only [Root.Circuit.n80, Root.Circuit.n79]
  rw [circuit_n69,circuit_n65]
  ring

theorem circuit_n85 (p : Point) :
    Root.Circuit.n85 p =
      2*((W p.1 p.2).1-s p.1)-2*((V p.1 p.2).1-s p.1) := by
  simp only [Root.Circuit.n85, Root.Circuit.n84]
  rw [circuit_n63,circuit_n67]
  ring

theorem circuit_qx (p : Point) :
    Root.Circuit.n83 p = (Q p.1 p.2).1 := by
  rw [Root.Circuit.n83,Root.Circuit.n81,Root.Circuit.n82,
    circuit_n74,circuit_n80,circuit_n78]
  simp [Q]
  rw [div_eq_mul_inv]

theorem circuit_qy (p : Point) :
    Root.Circuit.n87 p = (Q p.1 p.2).2 := by
  rw [Root.Circuit.n87,Root.Circuit.n86,Root.Circuit.n82,
    circuit_n74,circuit_n85,circuit_n78]
  simp [Q]
  rw [div_eq_mul_inv]

def rootCurveFunction (p : Point) : ℝ := F p.1 p.2

theorem root_box_bounds_of_point (p : Point) (hp : InRootBox p.1 p.2) :
    0 < p.1 ∧ p.1 < (1:ℝ)/10 ∧
      (81:ℝ)/25 < p.2 ∧ p.2 < (33:ℝ)/10 := by
  have htlo : (0:ℝ) < ((tCenter-boxRadius : ℚ) : ℝ) := by
    norm_num [tCenter, boxRadius]
  have hthi : ((tCenter+boxRadius : ℚ) : ℝ) < (1:ℝ)/10 := by
    norm_num [tCenter, boxRadius]
  have hrlo : (81:ℝ)/25 < ((RCenter-boxRadius : ℚ) : ℝ) := by
    norm_num [RCenter, boxRadius]
  have hrhi : ((RCenter+boxRadius : ℚ) : ℝ) < (33:ℝ)/10 := by
    norm_num [RCenter, boxRadius]
  exact ⟨htlo.trans_le hp.1,
    hp.2.1.trans_lt hthi,
    hrlo.trans_le hp.2.2.1,
    hp.2.2.2.trans_lt hrhi⟩

theorem exactRoot_box_bounds :
    0 < exactRoot.t ∧ exactRoot.t < (1:ℝ)/10 ∧
      (81:ℝ)/25 < exactRoot.R ∧ exactRoot.R < (33:ℝ)/10 := by
  simpa using root_box_bounds_of_point (exactRoot.t,exactRoot.R) exactRoot.inBox

theorem root_auxiliary_coordinate_ranges_of_box (p : Point)
    (hp : InRootBox p.1 p.2) :
    (27:ℝ)/10 < (W p.1 p.2).1 ∧
      (W p.1 p.2).1 < (14:ℝ)/5 ∧
      (17:ℝ)/10 < (W p.1 p.2).2 ∧
      (W p.1 p.2).2 < (18:ℝ)/10 ∧
      (18:ℝ)/10 < (V p.1 p.2).1 ∧
      (V p.1 p.2).1 < (19:ℝ)/10 ∧
      (26:ℝ)/10 < (V p.1 p.2).2 ∧
      (V p.1 p.2).2 < (27:ℝ)/10 ∧
      (17:ℝ)/10 < (Q p.1 p.2).1 ∧
      (Q p.1 p.2).1 < (18:ℝ)/10 ∧
      (16:ℝ)/10 < (Q p.1 p.2).2 ∧
      (Q p.1 p.2).2 < (17:ℝ)/10 := by
  have hwx := Ranges.Circuit.range49 p hp
  have hwy := Ranges.Circuit.range53 p hp
  have hvx := Ranges.Circuit.range57 p hp
  have hvy := Ranges.Circuit.range61 p hp
  have hqx := Ranges.Circuit.range83 p hp
  have hqy := Ranges.Circuit.range87 p hp
  have h49lo : (27:ℝ)/10 < (Root.Circuit.b49.lo : ℚ) := by
    norm_num [Root.Circuit.b49]
  have h49hi : (Root.Circuit.b49.hi : ℚ) < (14:ℝ)/5 := by
    norm_num [Root.Circuit.b49]
  have h53lo : (17:ℝ)/10 < (Root.Circuit.b53.lo : ℚ) := by
    norm_num [Root.Circuit.b53]
  have h53hi : (Root.Circuit.b53.hi : ℚ) < (18:ℝ)/10 := by
    norm_num [Root.Circuit.b53]
  have h57lo : (18:ℝ)/10 < (Root.Circuit.b57.lo : ℚ) := by
    norm_num [Root.Circuit.b57]
  have h57hi : (Root.Circuit.b57.hi : ℚ) < (19:ℝ)/10 := by
    norm_num [Root.Circuit.b57]
  have h61lo : (26:ℝ)/10 < (Root.Circuit.b61.lo : ℚ) := by
    norm_num [Root.Circuit.b61]
  have h61hi : (Root.Circuit.b61.hi : ℚ) < (27:ℝ)/10 := by
    norm_num [Root.Circuit.b61]
  have h83lo : (17:ℝ)/10 < (Root.Circuit.b83.lo : ℚ) := by
    norm_num [Root.Circuit.b83]
  have h83hi : (Root.Circuit.b83.hi : ℚ) < (18:ℝ)/10 := by
    norm_num [Root.Circuit.b83]
  have h87lo : (16:ℝ)/10 < (Root.Circuit.b87.lo : ℚ) := by
    norm_num [Root.Circuit.b87]
  have h87hi : (Root.Circuit.b87.hi : ℚ) < (17:ℝ)/10 := by
    norm_num [Root.Circuit.b87]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·
    have htmp : (27:ℝ)/10 < Root.Circuit.n49 p := h49lo.trans_le hwx.1
    rw [circuit_wx p] at htmp
    exact htmp
  ·
    have htmp : Root.Circuit.n49 p < (14:ℝ)/5 := hwx.2.trans_lt h49hi
    rw [circuit_wx p] at htmp
    exact htmp
  ·
    have htmp : (17:ℝ)/10 < Root.Circuit.n53 p := h53lo.trans_le hwy.1
    rw [circuit_wy p] at htmp
    exact htmp
  ·
    have htmp : Root.Circuit.n53 p < (18:ℝ)/10 := hwy.2.trans_lt h53hi
    rw [circuit_wy p] at htmp
    exact htmp
  ·
    have htmp : (18:ℝ)/10 < Root.Circuit.n57 p := h57lo.trans_le hvx.1
    rw [circuit_vx p] at htmp
    exact htmp
  ·
    have htmp : Root.Circuit.n57 p < (19:ℝ)/10 := hvx.2.trans_lt h57hi
    rw [circuit_vx p] at htmp
    exact htmp
  ·
    have htmp : (26:ℝ)/10 < Root.Circuit.n61 p := h61lo.trans_le hvy.1
    rw [circuit_vy p] at htmp
    exact htmp
  ·
    have htmp : Root.Circuit.n61 p < (27:ℝ)/10 := hvy.2.trans_lt h61hi
    rw [circuit_vy p] at htmp
    exact htmp
  ·
    have htmp : (17:ℝ)/10 < Root.Circuit.n83 p := h83lo.trans_le hqx.1
    rw [circuit_qx p] at htmp
    exact htmp
  ·
    have htmp : Root.Circuit.n83 p < (18:ℝ)/10 := hqx.2.trans_lt h83hi
    rw [circuit_qx p] at htmp
    exact htmp
  ·
    have htmp : (16:ℝ)/10 < Root.Circuit.n87 p := h87lo.trans_le hqy.1
    rw [circuit_qy p] at htmp
    exact htmp
  ·
    have htmp : Root.Circuit.n87 p < (17:ℝ)/10 := hqy.2.trans_lt h87hi
    rw [circuit_qy p] at htmp
    exact htmp

theorem root_auxiliary_coordinate_ranges :
    (27:ℝ)/10 < (W exactRoot.t exactRoot.R).1 ∧
      (W exactRoot.t exactRoot.R).1 < (14:ℝ)/5 ∧
      (17:ℝ)/10 < (W exactRoot.t exactRoot.R).2 ∧
      (W exactRoot.t exactRoot.R).2 < (18:ℝ)/10 ∧
      (18:ℝ)/10 < (V exactRoot.t exactRoot.R).1 ∧
      (V exactRoot.t exactRoot.R).1 < (19:ℝ)/10 ∧
      (26:ℝ)/10 < (V exactRoot.t exactRoot.R).2 ∧
      (V exactRoot.t exactRoot.R).2 < (27:ℝ)/10 ∧
      (17:ℝ)/10 < (Q exactRoot.t exactRoot.R).1 ∧
      (Q exactRoot.t exactRoot.R).1 < (18:ℝ)/10 ∧
      (16:ℝ)/10 < (Q exactRoot.t exactRoot.R).2 ∧
      (Q exactRoot.t exactRoot.R).2 < (17:ℝ)/10 := by
  exact root_auxiliary_coordinate_ranges_of_box
    (exactRoot.t,exactRoot.R) exactRoot.inBox

theorem mul_lower_of_lt {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hax : a < x) (hby : b < y) :
    a*b < x*y := by
  calc
    a*b < x*b := mul_lt_mul_of_pos_right hax hb
    _ < x*y := mul_lt_mul_of_pos_left hby (lt_trans ha hax)

theorem mul_upper_of_lt {x y a b : ℝ}
    (hx : x < a) (hy : y < b) (hypos : 0 < y) (apos : 0 < a) :
    x*y < a*b := by
  calc
    x*y < a*y := mul_lt_mul_of_pos_right hx hypos
    _ < a*b := mul_lt_mul_of_pos_left hy apos

theorem root_orientation_cross_signs
    (p : Point) (hp : InRootBox p.1 p.2)
    (hb0 : (13:ℝ)/5 < b p.1 p.2)
    (hc0 : 0 < c p.1 p.2) (hc1 : c p.1 p.2 < (4:ℝ)/5)
    (hf0 : 0 < f p.1 p.2) (hf1 : f p.1 p.2 < (9:ℝ)/10)
    (hg0 : (13:ℝ)/5 < g p.1 p.2) :
    0 < cross (W p.1 p.2) (Q p.1 p.2) ∧
      cross (V p.1 p.2) (Q p.1 p.2) < 0 ∧
      0 < cross (V p.1 p.2) (f p.1 p.2,g p.1 p.2) ∧
      cross (W p.1 p.2) (b p.1 p.2,c p.1 p.2) < 0 := by
  obtain ⟨hWx0,hWx1,hWy0,hWy1,hVx0,hVx1,hVy0,hVy1,hQx0,hQx1,hQy0,hQy1⟩ :=
    root_auxiliary_coordinate_ranges_of_box p hp
  have hg26 : (26:ℝ)/10 < g p.1 p.2 := by
    have heq : (13:ℝ)/5 = (26:ℝ)/10 := by norm_num
    rw [← heq]
    exact hg0
  have hQxpos : 0 < (Q p.1 p.2).1 :=
    (by norm_num : (0:ℝ)<(17:ℝ)/10).trans hQx0
  have hQypos : 0 < (Q p.1 p.2).2 :=
    (by norm_num : (0:ℝ)<(16:ℝ)/10).trans hQy0
  have hprodWlo : ((27:ℝ)/10)*((16:ℝ)/10) <
      (W p.1 p.2).1*(Q p.1 p.2).2 := by
    exact mul_lower_of_lt (by norm_num) (by norm_num) hWx0 hQy0
  have hprodWhi : (W p.1 p.2).2*(Q p.1 p.2).1 <
      ((18:ℝ)/10)*((18:ℝ)/10) := by
    exact mul_upper_of_lt hWy1 hQx1 hQxpos (by norm_num)
  have hprodVhi : (V p.1 p.2).1*(Q p.1 p.2).2 <
      ((19:ℝ)/10)*((17:ℝ)/10) := by
    exact mul_upper_of_lt hVx1 hQy1 hQypos (by norm_num)
  have hprodVlo : ((26:ℝ)/10)*((17:ℝ)/10) <
      (V p.1 p.2).2*(Q p.1 p.2).1 := by
    exact mul_lower_of_lt (by norm_num) (by norm_num) hVy0 hQx0
  have hprodVClo : ((18:ℝ)/10)*((26:ℝ)/10) <
      (V p.1 p.2).1*g p.1 p.2 := by
    exact mul_lower_of_lt (by norm_num) (by norm_num) hVx0 hg26
  have hprodVChi : (V p.1 p.2).2*f p.1 p.2 <
      ((27:ℝ)/10)*((9:ℝ)/10) := by
    exact mul_upper_of_lt hVy1 hf1 hf0 (by norm_num)
  have hprodWChi : (W p.1 p.2).1*c p.1 p.2 <
      ((14:ℝ)/5)*((4:ℝ)/5) := by
    exact mul_upper_of_lt hWx1 hc1 hc0 (by norm_num)
  have hprodWBlo : ((17:ℝ)/10)*((13:ℝ)/5) <
      (W p.1 p.2).2*b p.1 p.2 := by
    exact mul_lower_of_lt (by norm_num) (by norm_num) hWy0 hb0
  constructor
  · dsimp [cross]
    nlinarith [hprodWlo,hprodWhi]
  constructor
  · dsimp [cross]
    nlinarith [hprodVhi,hprodVlo]
  constructor
  · dsimp [cross]
    nlinarith [hprodVClo,hprodVChi]
  · dsimp [cross]
    nlinarith [hprodWChi,hprodWBlo]

theorem root_box_radicands_positive (p : Point) (hp : InRootBox p.1 p.2) :
    0 < 1-(p.2-s p.1-1)^2/4 ∧
      0 < 1-(p.2-DiskCovering.N16.Root.h p.1-2)^2/4 := by
  obtain ⟨ht0, ht1, hR0, hR1⟩ := root_box_bounds_of_point p hp
  have hs0 : (9:ℝ)/10 < s p.1 := by
    unfold s
    have htSq : p.1^2 < (1:ℝ)/100 := by nlinarith
    apply (lt_div_iff₀ (by positivity : (0:ℝ) < 1+p.1^2)).2
    nlinarith
  have hs1 : s p.1 < 1 := by
    unfold s
    have htSq : 0 < p.1^2 := sq_pos_of_pos ht0
    apply (div_lt_one (by positivity : (0:ℝ) < 1+p.1^2)).2
    nlinarith
  have hh0 : 0 < DiskCovering.N16.Root.h p.1 := by
    unfold DiskCovering.N16.Root.h
    positivity
  have hh1 : DiskCovering.N16.Root.h p.1 < (1:ℝ)/5 := by
    unfold DiskCovering.N16.Root.h
    have hd : (0:ℝ) < 1+p.1^2 := by positivity
    apply (div_lt_iff₀ hd).2
    nlinarith
  have hcAbs : |p.2-s p.1-1| < 2 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hfAbs : |p.2-DiskCovering.N16.Root.h p.1-2| < 2 := by
    rw [abs_lt]
    constructor <;> nlinarith
  constructor <;> nlinarith [sq_abs (p.2-s p.1-1),
    sq_abs (p.2-DiskCovering.N16.Root.h p.1-2)]

theorem exactRoot_radicands_positive :
    0 < 1-(exactRoot.R-s exactRoot.t-1)^2/4 ∧
      0 < 1-(exactRoot.R-DiskCovering.N16.Root.h exactRoot.t-2)^2/4 :=
  root_box_radicands_positive (exactRoot.t,exactRoot.R) exactRoot.inBox

theorem root_box_shape_ranges (p : Point) (hp : InRootBox p.1 p.2) :
    (49:ℝ)/50 < s p.1 ∧ s p.1 < 1 ∧
      0 < DiskCovering.N16.Root.h p.1 ∧ DiskCovering.N16.Root.h p.1 < (1:ℝ)/5 ∧
      (13:ℝ)/5 < b p.1 p.2 ∧ b p.1 p.2 < (27:ℝ)/10 ∧
      0 < c p.1 p.2 ∧ c p.1 p.2 < (4:ℝ)/5 ∧
      0 < f p.1 p.2 ∧ f p.1 p.2 < (9:ℝ)/10 ∧
      (13:ℝ)/5 < g p.1 p.2 := by
  obtain ⟨ht0,ht1,hR0,hR1⟩ := root_box_bounds_of_point p hp
  have htsq : p.1^2 < (1:ℝ)/100 := by nlinarith
  have hslo : (49:ℝ)/50 < s p.1 := by
    unfold s
    apply (lt_div_iff₀ (by positivity : (0:ℝ)<1+p.1^2)).2
    nlinarith
  have hshi : s p.1 < 1 := by
    unfold s
    apply (div_lt_one (by positivity : (0:ℝ)<1+p.1^2)).2
    nlinarith [sq_pos_of_pos ht0]
  have hhpos : 0 < DiskCovering.N16.Root.h p.1 := by
    unfold DiskCovering.N16.Root.h
    positivity
  have hhhi : DiskCovering.N16.Root.h p.1 < (1:ℝ)/5 := by
    unfold DiskCovering.N16.Root.h
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<1+p.1^2)).2
    nlinarith
  have hblo : (13:ℝ)/5 < b p.1 p.2 := by
    unfold b
    nlinarith
  have hbhi : b p.1 p.2 < (27:ℝ)/10 := by
    unfold b
    nlinarith
  have hrad := root_box_radicands_positive p hp
  have hcsq : (c p.1 p.2)^2 = 1-(p.2-s p.1-1)^2/4 :=
    Real.sq_sqrt (le_of_lt hrad.1)
  have hcpos : 0 < c p.1 p.2 := Real.sqrt_pos.2 hrad.1
  have hcarg : (6:ℝ)/5 < p.2-s p.1-1 := by nlinarith
  have hchi : c p.1 p.2 < (4:ℝ)/5 := by
    by_contra hn
    have hge : (4:ℝ)/5 ≤ c p.1 p.2 := le_of_not_gt hn
    nlinarith
  have hfsq : (f p.1 p.2)^2 = 1-(p.2-DiskCovering.N16.Root.h p.1-2)^2/4 :=
    Real.sq_sqrt (le_of_lt hrad.2)
  have hfpos : 0 < f p.1 p.2 := Real.sqrt_pos.2 hrad.2
  have hfarg : 1 < p.2-DiskCovering.N16.Root.h p.1-2 := by
    nlinarith
  have hfhi : f p.1 p.2 < (9:ℝ)/10 := by
    by_contra hn
    have hge : (9:ℝ)/10 ≤ f p.1 p.2 := le_of_not_gt hn
    nlinarith
  have hghi : (13:ℝ)/5 < g p.1 p.2 := by
    unfold g
    nlinarith
  exact ⟨hslo,hshi,hhpos,hhhi,hblo,hbhi,hcpos,hchi,hfpos,hfhi,hghi⟩

theorem exactRoot_shape_ranges :
    (49:ℝ)/50 < s exactRoot.t ∧ s exactRoot.t < 1 ∧
      0 < DiskCovering.N16.Root.h exactRoot.t ∧ DiskCovering.N16.Root.h exactRoot.t < (1:ℝ)/5 ∧
      (13:ℝ)/5 < b exactRoot.t exactRoot.R ∧ b exactRoot.t exactRoot.R < (27:ℝ)/10 ∧
      0 < c exactRoot.t exactRoot.R ∧ c exactRoot.t exactRoot.R < (4:ℝ)/5 ∧
      0 < f exactRoot.t exactRoot.R ∧ f exactRoot.t exactRoot.R < (9:ℝ)/10 ∧
      (13:ℝ)/5 < g exactRoot.t exactRoot.R := by
  exact root_box_shape_ranges (exactRoot.t,exactRoot.R) exactRoot.inBox

structure ChartRegular (p : Point) : Prop where
  b_norm : (b p.1 p.2)^2+(c p.1 p.2)^2 ≠ 0
  c_norm : (f p.1 p.2)^2+(g p.1 p.2)^2 ≠ 0
  delta : DiskCovering.N16.Root.delta p.1 p.2 ≠ 0

theorem chart_regular_of_box (p : Point) (hp : InRootBox p.1 p.2) :
    ChartRegular p := by
  obtain ⟨_,_,_,_,hb,hbhi,hc,hchi,hf,hfhi,hg⟩ :=
    root_box_shape_ranges p hp
  have hdet : (0:ℝ) < (Root.Circuit.b78.lo : ℚ) := by
    norm_num [Root.Circuit.b78]
  have h78 := Ranges.Circuit.range78 p hp
  have hdelta_pos : 0 < DiskCovering.N16.Root.delta p.1 p.2 := by
    rw [← circuit_n78 p]
    exact hdet.trans_le h78.1
  refine ⟨?_,?_,ne_of_gt hdelta_pos⟩
  · nlinarith [sq_nonneg (b p.1 p.2), sq_nonneg (c p.1 p.2)]
  · nlinarith [sq_nonneg (f p.1 p.2), sq_nonneg (g p.1 p.2)]

theorem exactRoot_interior :
    ((tCenter-boxRadius : ℚ) : ℝ) < exactRoot.t ∧
    exactRoot.t < ((tCenter+boxRadius : ℚ) : ℝ) ∧
    ((RCenter-boxRadius : ℚ) : ℝ) < exactRoot.R ∧
    exactRoot.R < ((RCenter+boxRadius : ℚ) : ℝ) := by
  let p : Point := (exactRoot.t,exactRoot.R)
  have hFt : Root.Circuit.Ft p = 0 := by
    rw [Root.Circuit.Ft_binding p (by simpa [p] using exactRoot.inBox)]
    exact exactRoot.stationary.2
  have hfix : rootMap p = p := by
    rw [rootMap_coordinates]
    apply Prod.ext
    · rw [Root.Circuit.T0_formula]
      simp [p, exactRoot.stationary.1, hFt]
    · rw [Root.Circuit.T1_formula]
      simp [p, exactRoot.stationary.1, hFt]
  have hdist : ‖p-rootCenter‖ ≤ (boxRadius : ℝ) := by
    apply rectangle_norm_le
    have hpRect := (root_rectangle_iff p).2 (by simpa [p] using exactRoot.inBox)
    simpa [rootLower, rootUpper, rootCenter, Rat.cast_sub, Rat.cast_add] using hpRect
  have hlip := rootMap_lipschitz exactRoot.inBox rootCenter_mem
  have hcenter := rootMap_center
  have hclose : ‖p-rootCenter‖ ≤ (3:ℝ)/100*(boxRadius:ℝ) := by
    calc
      ‖p-rootCenter‖ = ‖rootMap p-rootCenter‖ := by rw [hfix]
      _ ≤ ‖rootMap p-rootMap rootCenter‖+‖rootMap rootCenter-rootCenter‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (1:ℝ)/50*(boxRadius:ℝ)+(boxRadius:ℝ)/100 := by
        exact add_le_add (hlip.trans (mul_le_mul_of_nonneg_left hdist (by norm_num))) hcenter
      _ = (3:ℝ)/100*(boxRadius:ℝ) := by ring
  have hcoords : |p.1-(tCenter:ℝ)| ≤ (3:ℝ)/100*(boxRadius:ℝ) ∧
      |p.2-(RCenter:ℝ)| ≤ (3:ℝ)/100*(boxRadius:ℝ) := by
    rw [norm_prod_le_iff] at hclose
    simpa [p, rootCenter, Real.norm_eq_abs] using hclose
  have hbr : 0 < (boxRadius:ℝ) := by norm_num [boxRadius]
  have htstrict : |p.1-(tCenter:ℝ)| < (boxRadius:ℝ) := by
    have h := hcoords.1
    nlinarith
  have hRstrict : |p.2-(RCenter:ℝ)| < (boxRadius:ℝ) := by
    have h := hcoords.2
    nlinarith
  have ht := abs_lt.mp htstrict
  have hR := abs_lt.mp hRstrict
  refine ⟨?_,?_,?_,?_⟩
  · have hh : (tCenter:ℝ)-(boxRadius:ℝ)<exactRoot.t := by dsimp [p] at ht; linarith
    simpa only [Rat.cast_sub] using hh
  · have hh : exactRoot.t<(tCenter:ℝ)+(boxRadius:ℝ) := by dsimp [p] at ht; linarith
    simpa only [Rat.cast_add] using hh
  · have hh : (RCenter:ℝ)-(boxRadius:ℝ)<exactRoot.R := by dsimp [p] at hR; linarith
    simpa only [Rat.cast_sub] using hh
  · have hh : exactRoot.R<(RCenter:ℝ)+(boxRadius:ℝ) := by dsimp [p] at hR; linarith
    simpa only [Rat.cast_add] using hh

end
end Balance
end DiskCovering.N16.Root
