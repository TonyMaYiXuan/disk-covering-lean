module

public import DiskCovering.N29.Lower.B17.TipPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.TipChain
open Geometry.Basic (cross dot length_nonneg length_sq sqNorm vsub)
open DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Classification.B17Unit22.OrdinaryFoot Geometry.Wheel.WheelTriangleGeometry Geometry.Basic.SignedAngle

theorem cyclic_area (a b c : Point) : triangleArea a b c=triangleArea b c a := by
  have eq : cross (vsub b a) (vsub c a)=cross (vsub c b) (vsub a b) := by dsimp [cross,vsub]; ring
  simp only [triangleArea,eq]

noncomputable def angle (p : Nat→Point) (j : Nat) := value (p (chord j).1) (p (chord j).2)
noncomputable def edgeArea (p : Nat→Point) (j : Nat) := cross (p (chord j).1) (p (chord j).2)/2
noncomputable def subtractArea (w : List Int) (p : Nat→Point) (j : Nat) :=
  if skipped w j then 0 else rawArea p (fs w j)

theorem closed_angles {w : List Int} {p : Nat→Point} (data : Ring w p) :
    ((1::ordinary).map (angle p)).sum=2*Real.pi := by
  obtain ⟨o,ho⟩ := data.common 0
  change ∀ a ∈ [0,1,2],sqDist (p a) o≤1 at ho
  have near (j : Fin 17) (m : j.val∈[0,1,2]) : 0<dot o (p j.val) := by
    apply dot_pos_of_common_disk (r:=1) (by norm_num) (by linarith [(data.radial j).1])
    have flip : sqDist o (p j.val)=sqDist (p j.val) o := by dsimp [sqDist]; ring
    rw [flip]; simpa using ho j.val m
  have h := value_add_of_halfPlane (near 0 (by decide)) (near 1 (by decide)) (near 2 (by decide))
  have total := data.winding
  change value (p 0) (p 1)+value (p 1) (p 2)=value (p 0) (p 2) at h
  norm_num [List.range_succ,ordinary,angle,chord,Fin.sum_univ_succ] at total ⊢
  linarith only [h,total]

private theorem row {w : List Int} {p : Nat→Point} (data : Ring w p) (geometry : shape w=true)
    (spec : pricesFit w=true) (j : Nat) (atRow : j∈1::ordinary) :
    -(credit w j:ℝ) ≤ edgeArea p j-10*angle p j-subtractArea w p j := by
  obtain ⟨_,_,_,_,_,entries⟩ := of_decide_eq_true geometry
  rcases List.mem_cons.mp atRow with rfl | mem
  · obtain ⟨o,ho⟩ := data.common 1
    change ∀ a ∈ [17,0,2],sqDist (p a) o≤1 at ho
    have h := jump_price (p 0) (p 2) (p 17) o (data.radial 0).1 (data.radial 2).1
      (data.radial 0).2 (data.radial 2).2 (ho 0 (by decide)) (ho 2 (by decide)) (ho 17 (by decide))
    have sk : skipped w 1=false := by simpa using (Bool.and_eq_true_iff.mp spec).1
    have e : fs w 1=[17,0,2] := rfl
    simpa [credit,edgeArea,angle,chord,subtractArea,sk,e,rawArea,cyclic_area (p 17) (p 0) (p 2)] using h
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    have km : k<15 := List.mem_range.mp hk
    let j := k+2
    let b := (j+1)%17
    let v := (fs w j).getD 0 0
    let ix : Fin 17 := ⟨j,by dsimp [j]; omega⟩
    let ix' : Fin 17 := ⟨b,Nat.mod_lt _ (by decide)⟩
    have vertices : fs w j=[v,j,b] := entries ⟨k,km⟩
    obtain ⟨o,ho⟩ := data.common ⟨j,by dsimp [j]; omega⟩
    change ∀ a∈fs w j,sqDist (p a) o≤1 at ho
    rw [vertices] at ho
    obtain ⟨Z,z,hitA,hitB⟩ := data.switches ix
    have norm (i : Fin 17) : sqNorm (p i.val)≤(q:ℝ)^2 := by
      rw [←length_sq]
      exact (sq_le_sq₀ (length_nonneg _) (by norm_num [q])).mpr (data.radial i).2
    obtain ⟨charged,free⟩ := original_prices (p j) (p b) (p v) o Z z hitA hitB (norm ix) (norm ix')
      (ho j (by simp)) (ho b (by simp)) (ho v (by simp))
    have j1 : j≠1 := by dsimp [j]; omega
    have eq : chord j=(j,b) := by simp [chord,j1,b]
    have ra : rawArea p (fs w j)=triangleArea (p j) (p b) (p v) := by
      calc
        _ = rawArea p [v,j,b] := congrArg (rawArea p) vertices
        _ = _ := cyclic_area (p v) (p j) (p b)
    change -(credit w j:ℝ)≤edgeArea p j-10*angle p j-subtractArea w p j
    cases s : skipped w j with
    | false => simpa [credit,j1,edgeArea,angle,eq,subtractArea,s,ra] using charged
    | true => simpa [credit,j1,edgeArea,angle,eq,subtractArea,s] using free

private theorem over_list (w : List Int) (p : Nat→Point) (xs : List Nat)
    (atRow : ∀ j∈xs, -(credit w j:ℝ)≤edgeArea p j-10*angle p j-subtractArea w p j) :
    -((xs.map (credit w)).sum:ℝ) ≤ flux p (xs.map chord)-10*(xs.map (angle p)).sum-
      ((xs.filter (fun j => !skipped w j)).map (fun j => rawArea p (fs w j))).sum := by
  induction xs with
  | nil => simp [flux]
  | cons a xs ih =>
    have head := atRow a (by simp)
    have tail := ih (fun j hj => atRow j (by simp [hj]))
    have fee : flux p ((a::xs).map chord)=edgeArea p a+flux p (xs.map chord) := rfl
    rw [fee]
    cases e : skipped w a <;> simp [e,subtractArea] at head <;>
      simp only [List.map_cons,List.sum_cons,Rat.cast_add,List.filter_cons,e,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,ite_false,ite_true] <;> linarith only [head,tail]

theorem outer_lower {w : List Int} {p : Nat→Point} (data : Ring w p) (geometry : shape w=true)
    (spec : pricesFit w=true) :
    20*Real.pi-3433/100 ≤ flux p rim-((charged w).map (fun j => rawArea p (fs w j))).sum := by
  have b := over_list w p (1::ordinary) (row data geometry spec)
  have cost := of_decide_eq_true (Bool.and_eq_true_iff.mp spec).2
  rw [cost,closed_angles data] at b
  change -((3433/100:ℚ):ℝ) ≤ flux p rim-10*(2*Real.pi)-
    ((charged w).map (fun j => rawArea p (fs w j))).sum at b
  norm_num at b
  linarith only [b]

end DiskCovering.N29.Lower.B17.B17Unit22.TipChain
