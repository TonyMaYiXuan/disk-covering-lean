module

public import DiskCovering.N16.Root.Circuit

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace DiskCovering.N16.Root.Circuit
open Derivatives.Circuit (d93_0)
open Exact.Interval
open scoped Exact.Interval.ArithmeticDAG

theorem F_binding (p : Point) : n93 p = F p.1 p.2 := by
  simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, n31, n32, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42, n43, n44, n45, n46, n47, n48, n49, n50, n51, n52, n53, n54, n55, n56, n57, n58, n59, n60, n61, n62, n63, n64, n65, n66, n67, n68, n69, n70, n71, n72, n73, n74, n75, n76, n77, n78, n79, n80, n81, n82, n83, n84, n85, n86, n87, n88, n89, n90, n91, n92, n93, F, Q, delta, W, V, s, h, b, c, g, f, sqDist, pow_two, sub_eq_add_neg, div_eq_mul_inv, Rat.cast_ofNat, Rat.cast_one]

theorem Ft_binding (p : Point) (hp : InRootBox p.1 p.2) :
    Ft p = deriv (fun u => F u p.2) p.1 := by
  have hd := d93_0 p hp
  simpa only [Ft, F_binding] using hd.deriv.symm

theorem T0_formula (p : Point) :
    T0 p = p.1-((a00:ℝ)*F p.1 p.2+(a01:ℝ)*Ft p) := by
  simp only [T0,n0, n276, n277, n278, n279, n280, n281, n288,F_binding,Ft,a00,a01,sub_eq_add_neg]

theorem T1_formula (p : Point) :
    T1 p = p.2-((a10:ℝ)*F p.1 p.2+(a11:ℝ)*Ft p) := by
  simp only [T1,n1, n282, n283, n284, n285, n286, n287, n289,F_binding,Ft,a10,a11,sub_eq_add_neg]

end DiskCovering.N16.Root.Circuit
