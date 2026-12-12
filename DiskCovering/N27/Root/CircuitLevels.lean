module

public import DiskCovering.N27.Root.Circuit

@[expose] public section

/-! Semantic bindings for the actual constraint expressions in the arithmetic DAG.
The stationary derivatives require separate bindings. -/

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace DiskCovering.N27.Root.Circuit
noncomputable section

private theorem nodeJ (z : Vector) : n21 z = DiskCovering.N27.Root.Chart.J z := by
  simp only [n21, n17, n16, n19, n11, n9, n8, n0, n10, DiskCovering.N27.Root.Chart.J, DiskCovering.N27.Root.Chart.D,
    Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv]

private theorem nodeF (z : Vector) : n20 z = DiskCovering.N27.Root.Chart.F z := by
  simp only [n20, n18, n17, n16, n19, n11, n9, n8, n0, n10, DiskCovering.N27.Root.Chart.F,
    DiskCovering.N27.Root.Chart.D, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv]

private theorem nodeVx (z : Vector) : n47 z = (DiskCovering.N27.Root.Chart.unit (z 2)).1 := by
  simp only [n47, n44, n43, n42, n41, n12, n2, n10, n46, n45,
    DiskCovering.N27.Root.Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg]

private theorem nodeVy (z : Vector) : n49 z = (DiskCovering.N27.Root.Chart.unit (z 2)).2 := by
  simp only [n49, n48, n16, n2, n46, n45, n42, n41, n12, n10,
    DiskCovering.N27.Root.Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv]

private theorem nodeUx (z : Vector) : n56 z = (DiskCovering.N27.Root.Chart.unit (z 3)).1 := by
  simp only [n56, n53, n52, n51, n50, n12, n3, n10, n55, n54,
    DiskCovering.N27.Root.Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv, sub_eq_add_neg]

private theorem nodeUy (z : Vector) : n58 z = (DiskCovering.N27.Root.Chart.unit (z 3)).2 := by
  simp only [n58, n57, n16, n3, n55, n54, n51, n50, n12, n10,
    DiskCovering.N27.Root.Chart.unit, Rat.cast_ofNat, Rat.cast_one, div_eq_mul_inv]

private theorem nodeG (z : Vector) : n30 z = DiskCovering.N27.Root.Chart.G z := by
  simp only [n30, n25, n23, n22, n20, n18, n17, n16, n19, n11, n9, n8,
      n0, n10, n24, n29, n27, n26, n14, n13, n12, n1, n28, n15,
      DiskCovering.N27.Root.Chart.G, DiskCovering.N27.Root.Chart.F, DiskCovering.N27.Root.Chart.D, DiskCovering.N27.Root.Chart.E, Rat.cast_ofNat, Rat.cast_one,
      div_eq_mul_inv, sub_eq_add_neg]

private theorem nodeH (z : Vector) : n36 z = DiskCovering.N27.Root.Chart.H z := by
  simp only [n36, n33, n32, n20, n18, n17, n16, n19, n11, n9, n8,
      n0, n10, n31, n24, n35, n34, n1, n28, n15, n14, n13, n12,
      DiskCovering.N27.Root.Chart.H, DiskCovering.N27.Root.Chart.F, DiskCovering.N27.Root.Chart.D, DiskCovering.N27.Root.Chart.E, Rat.cast_ofNat, Rat.cast_one,
      div_eq_mul_inv, sub_eq_add_neg]

theorem level0_binding (z : Vector) : F0 z = DiskCovering.N27.Root.Chart.f1 z := by
  simp only [F0, n77, n76, n75, n74, n73, n72, n71, n70, n69, n68, n67,
    n66, n39, n37, n12, n16, nodeJ, nodeG, nodeH, nodeVx, nodeVy, DiskCovering.N27.Root.Chart.f1,
    Rat.cast_ofNat, sub_eq_add_neg]
  ring

theorem level1_binding (z : Vector) : F1 z = DiskCovering.N27.Root.Chart.f2 z := by
  simp only [F1, n95, n94, n93, n92, n91, n90, n89, n88, n87, n86, n85,
    n84, n83, n82, n81, n80, n79, n78, n60, n59, n16, n12, n10, n4,
    nodeJ, nodeVx, nodeVy, nodeUx, nodeUy, DiskCovering.N27.Root.Chart.f2, DiskCovering.N27.Root.Chart.P,
    DiskCovering.N27.Root.Chart.weightedNorm, DiskCovering.N27.Root.Chart.weightedDot, Rat.cast_ofNat, Rat.cast_one,
    sub_eq_add_neg]

private theorem nodeOuter (z : Vector) : n40 z = DiskCovering.N27.Root.Chart.outer z := by
  simp only [n40, n39, n38, n37, n22, n12, nodeF, nodeG, nodeH,
    DiskCovering.N27.Root.Chart.outer, Rat.cast_ofNat, sub_eq_add_neg]

private theorem nodeDirectionX (z : Vector) : n61 z = (DiskCovering.N27.Root.Chart.direction z).1 := by
  simp only [n61, n60, n59, nodeG, nodeJ, nodeVx, DiskCovering.N27.Root.Chart.direction, DiskCovering.N27.Root.Chart.P,
    sub_eq_add_neg]

private theorem nodeDirectionY (z : Vector) : n63 z = (DiskCovering.N27.Root.Chart.direction z).2 := by
  simp only [n63, n62, nodeH, nodeVy, DiskCovering.N27.Root.Chart.direction, DiskCovering.N27.Root.Chart.P, sub_eq_add_neg]

private theorem nodeK (z : Vector) : n65 z = (DiskCovering.N27.Root.Chart.K z).1 := by
  simp only [n65, n64, n24, n16, nodeOuter, DiskCovering.N27.Root.Chart.K, Rat.cast_ofNat,
    div_eq_mul_inv]

private theorem nodeDen (z : Vector) : n98 z = DiskCovering.N27.Root.Chart.den z := by
  simp only [n98, n97, n96, n82, n78, n16, n10, n4, nodeUx, DiskCovering.N27.Root.Chart.den,
    Rat.cast_ofNat, Rat.cast_one]

private theorem nodeQx (z : Vector) : n104 z = (DiskCovering.N27.Root.Chart.qnum z).1 := by
  simp only [n104, n103, n102, n101, n100, n99, n97, n96, n88, n82,
    n78, n16, n12, n10, n4, nodeUx, nodeUy, DiskCovering.N27.Root.Chart.qnum, Rat.cast_ofNat,
    Rat.cast_one, sub_eq_add_neg]

private theorem nodeQy (z : Vector) : n110 z = (DiskCovering.N27.Root.Chart.qnum z).2 := by
  simp only [n110, n109, n108, n107, n106, n105, n10, n4, nodeUx, nodeUy,
    DiskCovering.N27.Root.Chart.qnum, Rat.cast_ofNat, Rat.cast_one, Rat.cast_neg]

private theorem nodeQd (z : Vector) : n114 z = DiskCovering.N27.Root.Chart.qd z := by
  simp only [n114, n113, n112, n111, n12, nodeQx, nodeQy, nodeDirectionX,
    nodeDirectionY, DiskCovering.N27.Root.Chart.qd, DiskCovering.N27.Root.Chart.weightedDot, Rat.cast_ofNat]

private theorem nodeKq (z : Vector) : n118 z = DiskCovering.N27.Root.Chart.kq z := by
  simp only [n118, n117, n116, n115, n12, nodeK, nodeQx, nodeQy,
    DiskCovering.N27.Root.Chart.kq, DiskCovering.N27.Root.Chart.K, DiskCovering.N27.Root.Chart.weightedDot, Rat.cast_ofNat]

private theorem nodeKd (z : Vector) : n121 z = DiskCovering.N27.Root.Chart.kd z := by
  simp only [n121, n120, n119, n116, n12, nodeK, nodeDirectionX, nodeDirectionY,
    DiskCovering.N27.Root.Chart.kd, DiskCovering.N27.Root.Chart.K, DiskCovering.N27.Root.Chart.weightedDot, Rat.cast_ofNat]

theorem level2_binding (z : Vector) : F2 z = DiskCovering.N27.Root.Chart.f3 z := by
  simp only [F2, n146, n145, n144, n143, n142, n141, n140, n139, n138,
    n137, n136, n135, n134, n133, n132, n131, n130, n129, n128, n127,
    n126, n125, n124, n123, n122, n82, n78, n31, n16, n10, n4,
    nodeOuter, nodeDen, nodeQd, nodeKq, nodeKd, DiskCovering.N27.Root.Chart.f3,
    Rat.cast_ofNat, Rat.cast_one, sub_eq_add_neg]
  ring

end
end DiskCovering.N27.Root.Circuit
