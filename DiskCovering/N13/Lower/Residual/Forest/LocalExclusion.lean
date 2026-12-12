module

public import DiskCovering.N13.Lower.Residual.Forest.Join
public import DiskCovering.N13.Root.LocalRigidity

@[expose] public section

namespace DiskCovering.N13.Lower.Residual.Forest
open Root (anchor_sqNorm rod rod_sqDist sourceNode)
open Geometry.Basic (dot length length_nonneg length_sq sqNorm vsub)

open DiskCovering Exact.Interval
open scoped BigOperators

def rawBox (a : IntBox) : Bounds := ⟨a.lo,a.hi⟩

theorem raw_contains {a : IntBox} {v : ℝ} (h : Contains (a.scaled localScale) v) :
    Contains (rawBox a) (v*10^24) := by
  dsimp [Contains,IntBox.scaled,localScale] at h
  dsimp [Contains,rawBox]
  push_cast at h ⊢
  constructor <;> linarith [h.1,h.2]

theorem minProduct_le {a b : IntBox} {v w : ℝ}
    (hv : Contains (rawBox a) v) (hw : Contains (rawBox b) w) :
    (minProduct a b : ℝ) ≤ v*w := by
  have h := (mulBounds_contains hv hw).1
  simpa [minProduct,mulBounds,rawBox,or_assoc] using h

theorem endpoint_dot_bound {a b : IntBox × IntBox} {q p : Point}
    (hx : Contains (a.1.scaled localScale) q.1) (hy : Contains (a.2.scaled localScale) q.2)
    (hc : Contains (b.1.scaled localScale) p.1) (hs : Contains (b.2.scaled localScale) p.2) :
    (dotLower a b : ℝ)/10^48 ≤ dot q p := by
  have h₁ := minProduct_le (raw_contains hx) (raw_contains hc)
  have h₂ := minProduct_le (raw_contains hy) (raw_contains hs)
  dsimp [dot,dotLower]
  push_cast
  linarith only [h₁,h₂]

noncomputable def direction (s : ℝ) : Point :=
  (Real.cos (2*Real.pi*s/160000),Real.sin (2*Real.pi*s/160000))

theorem checkDirection_sound {k : Int} {p : IntBox × IntBox}
    (h : checkDirection k p = true) :
    Contains (p.1.scaled localScale) (direction k).1 ∧
      Contains (p.2.scaled localScale) (direction k).2 := by
  unfold checkDirection at h
  obtain ⟨hc,hs⟩ := Bool.and_eq_true_iff.mp h
  have he : Real.pi * ((angle (k+k) : ℚ) : ℝ) = 2*Real.pi*(k : ℝ)/160000 := by
    unfold angle
    push_cast
    ring
  simpa only [he,direction] using
    And.intro (Exact.Interval.RationalTrig50.checkCosPi_sound hc) (Exact.Interval.RationalTrig50.checkSinPi_sound hs)

theorem checkLocal_distance {row : LocalRow} {s : ℝ} {q : Point}
    (h : checkLocal row = true) (hx : Contains (row.anchor.1.scaled localScale) q.1)
    (hy : Contains (row.anchor.2.scaled localScale) q.2)
    (unit : sqNorm q = 1) (inside : row.arc.Contains s) :
    10^48 * sqNorm (vsub (direction s) q) ≤ 2*10^48 - 2*(row.dotBound : ℝ) := by
  unfold checkLocal at h
  simp only [Bool.and_eq_true] at h
  have ha := h.1.1.1
  unfold checkArc at ha
  have hwidth := (of_decide_eq_true ha).2.2.2
  obtain ⟨_,_,hpos⟩ := of_decide_eq_true h.2
  have he₀ := checkDirection_sound h.1.1.2
  have he₁ := checkDirection_sound h.1.2
  have hp := endpoint_dot_bound hx hy he₀.1 he₀.2
  have hr := endpoint_dot_bound hx hy he₁.1 he₁.2
  have hmin₀ : (row.dotBound : ℝ) ≤ dotLower row.anchor row.first := by
    exact_mod_cast (min_le_left (dotLower row.anchor row.first) (dotLower row.anchor row.last))
  have hmin₁ : (row.dotBound : ℝ) ≤ dotLower row.anchor row.last := by
    exact_mod_cast (min_le_right (dotLower row.anchor row.first) (dotLower row.anchor row.last))
  have short : 2*Real.pi*(row.arc.hi : ℝ)/160000 - 2*Real.pi*(row.arc.lo : ℝ)/160000 < Real.pi := by
    have hh : (row.arc.hi : ℝ)-(row.arc.lo : ℝ) < 80000 := by exact_mod_cast hwidth
    nlinarith only [mul_lt_mul_of_pos_left hh Real.pi_pos]
  have hleft : 2*Real.pi*(row.arc.lo : ℝ)/160000 ≤ 2*Real.pi*s/160000 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left inside.1 (by positivity)) (by norm_num)
  have hright : 2*Real.pi*s/160000 ≤ 2*Real.pi*(row.arc.hi : ℝ)/160000 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left inside.2 (by positivity)) (by norm_num)
  have hbound : (row.dotBound : ℝ)/10^48 ≤ dot q (direction s) := by
    apply positive_endpoint_support hleft hright short
    · have hpR : (0 : ℝ) < row.dotBound := by exact_mod_cast hpos
      positivity
    · change (row.dotBound : ℝ)/10^48 ≤ dot q (direction row.arc.lo)
      linarith
    · change (row.dotBound : ℝ)/10^48 ≤ dot q (direction row.arc.hi)
      linarith
  have hcircle := Real.cos_sq_add_sin_sq (2*Real.pi*s/160000)
  dsimp only [dot,sqNorm,vsub,direction] at hbound unit ⊢
  nlinarith only [hcircle,hbound,unit]

/-- Map the nine active-face witnesses in the root system into the fourteen
face slots of the full candidate rod graph. -/
def candidateNode (v : Fin 32) : Nat :=
  if v.val < 23 then v.val else ([25,26,28,29,30,31,32,34,35] : List Nat).getD (v.val-23) 0

def candidateFaces : List Face :=
  [(0,1,10),(0,9,12),(0,10,12),(1,2,10),(2,3,10),(3,4,11),(3,10,11),
   (4,5,11),(5,6,11),(6,7,11),(7,8,12),(7,11,12),(8,9,12),(10,11,12)]

def candidateTree : Tree := ⟨1138,10,candidateFaces,[],#[]⟩

theorem embedded_rod (e : Fin 47) : (candidateNode (rod e).1,candidateNode (rod e).2) ∈
    candidateTree.rods := by
  fin_cases e <;> decide +kernel

def candidateShape (t : Tree) : Bool :=
  if t.residual = 1138 then decide (t.boundary = 10 ∧ t.faces = candidateFaces) else true

theorem candidate_rods {t : Tree} (hi : t.residual = 1138) (hs : candidateShape t = true) :
    t.boundary = 10 ∧ t.rods = candidateTree.rods := by
  simp only [candidateShape,hi,ite_true,decide_eq_true_eq] at hs
  exact ⟨hs.1,by simp only [Tree.rods,candidateTree,hs.1,hs.2]⟩

open Root.AnchorMatrix in
theorem local_anchor_ball {k i : Nat} {rs : List LocalRow} {x : Nat → ℝ}
    (z : Nat → Point) (h : checkLeaf (.localLeaf k i rs) = true)
    (hroot : (Leaf.localLeaf k i rs).checkRootRanges = true)
    (hcover : (Leaf.localLeaf k i rs).key.Covers x)
    (ha : ∀ n : Fin 9, z (n.val+1) = direction (x (n.val+1))) :
    (∑ n, Energy.Graph.AnchorIsolation.anchorVariation anchor sourceNode (fun v => z (candidateNode v)) n) ≤ 1/64 := by
  simp only [checkLeaf,Bool.and_eq_true,decide_eq_true_eq] at h
  have hsize := h.1.1.2
  have coord (j : Fin 9) : 10^48 * Energy.Graph.AnchorIsolation.anchorVariation anchor sourceNode
      (fun v => z (candidateNode v)) j ≤
        ((2*localScale^2 - 2*(rs.getD j.val default).dotBound : Int) : ℝ) := by
    have hj : j.val < rs.length := by omega
    let a := rs.getD j.val default
    have hg : rs[j.val]? = some a := by
      simp [a,hj]
    have hm := List.mk_mem_zipIdx_iff_getElem?.mpr hg
    have hread := List.all_eq_true.mp hroot (a,j.val) hm
    have hx := checkRootRange_contains (Bool.and_eq_true_iff.mp hread).1
    have hy := checkRootRange_contains (Bool.and_eq_true_iff.mp hread).2
    have hr := List.all_eq_true.mp h.1.2 a (mem_of_row hg)
    have hin := hcover j.val a.arc (by simp [Leaf.key,List.getElem?_map,hg])
    have hq : sqNorm (sourceNode (anchor j)) = 1 := anchor_sqNorm ⟨j.val+1,by omega⟩
    have eqX : (sourceNode (anchor j)).1 = Root.exactRoot (rootIndex (2*j.val)) := by
      simp only [sourceNode,anchor,rootIndex]
      apply congrArg Root.exactRoot
      apply Fin.ext
      change 2*(j.val+1)-2 = (2*j.val)%119
      omega
    have eqY : (sourceNode (anchor j)).2 = Root.exactRoot (rootIndex (2*j.val+1)) := by
      simp only [sourceNode,anchor,rootIndex]
      apply congrArg Root.exactRoot
      apply Fin.ext
      change 2*(j.val+1)-1 = (2*j.val+1)%119
      omega
    have hl := checkLocal_distance hr (eqX.symm ▸ hx) (eqY.symm ▸ hy) hq hin
    have hnode : candidateNode (anchor j) = j.val+1 := by
      simp [candidateNode,anchor,show j.val+1 < 23 by omega]
    simp only [Energy.Graph.AnchorIsolation.anchorVariation,hnode,ha]
    have hscale : (2 : ℝ) * 10^48 = 2000000000000000000000000000000000000000000000000 := by
      norm_num
    simpa [a,localScale,hscale] using hl
  have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => coord j)
  rw [← Finset.mul_sum] at total
  have hl : 64 * (((localSquaredSum rs : Int) : ℝ)) ≤ 10^48 := by
    have ht := h.2
    norm_num [localScale] at ht ⊢
    exact_mod_cast ht
  simp only [localSquaredSum,Int.cast_sum] at hl
  linarith only [hl,total]

theorem sqDist_lt_of_strict_rod {p q : Point} {r : ℝ} (h : length (vsub p q) < r) :
    sqDist p q < r^2 := by
  have hm := mul_self_lt_mul_self (length_nonneg (vsub p q)) h
  have hs := length_sq (vsub p q)
  change length (vsub p q)^2 = sqDist p q at hs
  nlinarith only [hm,hs]

open Root.AnchorMatrix in
theorem selected_local_impossible {t : Tree} {k i : Nat} {rs : List LocalRow}
    {x : Nat → ℝ} (z : Nat → Point) (h : checkLeaf (.localLeaf k i rs) = true)
    (hroot : (Leaf.localLeaf k i rs).checkRootRanges = true)
    (hcase : (Leaf.localLeaf k i rs).key.Belongs t.residual t.boundary t.rods)
    (hcov : (Leaf.localLeaf k i rs).key.Covers x) (hshape : candidateShape t = true)
    (hz : z 0 = (1,0))
    (hr : ∀ e ∈ t.rods, length (vsub (z e.1) (z e.2)) < radius)
    (ha : ∀ j, j+1 < t.boundary → z (j+1) = direction (x (j+1))) : False := by
  have hcheck := h
  simp only [checkLeaf,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  have idEq : t.residual = 1138 := hcase.1.symm.trans hcheck.1.1.1
  obtain ⟨hb,he⟩ := candidate_rods idEq hshape
  let q : Fin 32 → Point := fun v => z (candidateNode v)
  have hq₀ : q 0 = (1,0) := hz
  have hactive (e : Fin 47) : sqDist (q (rod e).1) (q (rod e).2) < radius^2 := by
    apply sqDist_lt_of_strict_rod
    apply hr (candidateNode (rod e).1,candidateNode (rod e).2)
    rw [he]
    exact embedded_rod e
  have hAnch (n : Fin 9) : z (n.val+1) = direction (x (n.val+1)) := ha n.val (by omega)
  have hcircle (j : Fin 9) : sqNorm (q (anchor j)) = 1 := by
    have hnode : candidateNode (anchor j) = j.val+1 := by
      simp [candidateNode,anchor,show j.val+1 < 23 by omega]
    simp only [q,hnode,hAnch,direction,sqNorm,Real.cos_sq_add_sin_sq]
  have hball := local_anchor_ball z h hroot hcov hAnch
  have heq := realization_eq q hq₀ (fun e => (hactive e).le) hcircle hball
  have bad := hactive 0
  rw [heq,rod_sqDist] at bad
  exact (lt_irrefl _ bad)

end DiskCovering.N13.Lower.Residual.Forest
