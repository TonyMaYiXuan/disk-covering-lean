module

public import DiskCovering.N26.Lower.B16.K9.RepeatedTurns

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (edge)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.OriginalWinding DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.PocketTurns DiskCovering.N26.Lower.Classification Classification.ActualCentral Energy.SupportCapacity
open scoped BigOperators

abbrev V := Fin 27
abbrev Vec := V → ℚ
def e (j : V) : Vec := fun k => if k=j then 1 else 0
def halfId (i : Shell) (second : Bool) : V := ⟨2*i.val+(if second then 1 else 0),by
  have := i.isLt; split <;> omega⟩
def shareId (i : Shell) : V := ⟨18+i.val,by omega⟩

inductive Lin where
  | variableAt (i : V)
  | zero
  | plus (a b : Lin)
  | scale (w : ℚ) (a : Lin)
  deriving Inhabited

def Lin.vector : Lin → Vec
  | .zero => fun _ => 0
  | .variableAt j => e j
  | .plus a b => fun j => a.vector j+b.vector j
  | .scale w a => fun j => w*a.vector j

noncomputable def Lin.value (x : V → ℝ) : Lin → ℝ
  | .zero => 0
  | .variableAt j => x j
  | .plus a b => a.value x+b.value x
  | .scale w a => (w:ℝ)*a.value x

theorem Lin.linear (x : V → ℝ) (f : Lin) :
    f.value x=∑ i,(f.vector i:ℝ)*x i := by
  induction f with
  | zero => simp [Lin.value,Lin.vector]
  | variableAt j =>
    classical
    simp only [Lin.value,Lin.vector,e,apply_ite,Rat.cast_one,Rat.cast_zero,ite_mul,
      one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  | plus a b ha hb =>
    simp only [Lin.value,Lin.vector,Rat.cast_add,add_mul,Finset.sum_add_distrib,ha,hb]
  | scale w a ha =>
    simp only [Lin.value,Lin.vector,Rat.cast_mul,mul_assoc,←Finset.mul_sum,ha]

def sum (xs : List Lin) := xs.foldr Lin.plus Lin.zero

theorem sum_real (x : V → ℝ) (xs : List Lin) :
    (sum xs).value x=(xs.map (Lin.value x)).sum := by
  induction xs with
  | nil => rfl
  | cons h t ih => exact congrArg (fun q => h.value x+q) ih

def hVar (i : Shell) (d : Bool) := Lin.variableAt (halfId i d)
def aVar (i : Shell) := Lin.variableAt (shareId i)
def both (i : Shell) := Lin.plus (hVar i false) (hVar i true)
def path (i : Shell) : Nat → Lin
  | 0 => .zero
  | n+1 => .plus (path i n) (both (walk i n))

def allTurns := sum ((List.finRange 9).map both)

def before (i : Shell) : Shell := (finRotate 9).symm i

/-- The face on the left of the endpoint is indexed by its preceding shell
edge. The right face uses the edge beginning at that endpoint. -/
def endFace (i : Shell) (left : Bool) := if left then before i else i

def enter (i : Shell) (left : Bool) : Lin :=
  if left then hVar (before i) true else .scale (-1) (hVar i false)

def leave (j : Shell) (left : Bool) : Lin :=
  if left then .scale (-1) (hVar (before j) true) else hVar j false

def witnesses (i : Shell) (n : Nat) (l r : Bool) : Lin :=
  .plus (.plus (enter i l) (path i n)) (leave (walk i n) r)

def coords (f s a : Shell → ℝ) (i : V) : ℝ :=
  if h : i.val<18 then
    let j : Shell := ⟨i.val/2,by omega⟩
    if i.val%2=0 then f j else s j
  else a ⟨i.val-18,by omega⟩

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Frame D.center D.rho D.boundary) (s9 : A.rim.size=9)

def coord := coords (first A s9) (second A s9) (share A s9)

theorem coord_h (i : Shell) (d : Bool) : (hVar i d).value (coord A s9)=
    (if d then second A s9 i else first A s9 i) := by
  have hi := i.isLt
  cases d <;> simp [hVar,Lin.value,coord,coords,halfId,show 2*i.val<18 by omega,
    show 2*i.val+1<18 by omega,Nat.add_mod];
    congr 1; apply Fin.ext; simp; omega

theorem coord_a (i : Shell) : (aVar i).value (coord A s9)=share A s9 i := by
  simp [aVar,Lin.value,coord,coords,shareId]

theorem real_path (cap : R≤workingUpper) (i : Shell) (n : Nat) :
    (path i n).value (coord A s9)=along A s9 i n := by
  induction n with
  | zero => simp [path,along,Lin.value]
  | succ n ih =>
    rw [path,Lin.value,ih]
    simp only [both,Lin.value,coord_h,Bool.false_eq_true,ite_false,ite_true,edge_steps A s9 cap]
    simp only [along,Finset.sum_range_succ]
    rw [show walk i (n+1)=finRotate 9 (walk i n) from Function.iterate_succ_apply' _ _ _]

theorem real_total (cap : R≤workingUpper) (hm : D.m=26) (hb : D.B=16) :
    1≤allTurns.value (coord A s9) := by
  rw [allTurns,sum_real,List.map_map]
  simp only [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,Function.comp_def,both,Lin.value,coord_h,Bool.false_eq_true,ite_false,ite_true]
  exact signed_winding A s9 cap hm hb

theorem actual_endpoints (cap : R≤workingUpper) (i : Shell) (left : Bool) :
    (enter i left).value (coord A s9)=DiskCovering.Geometry.Basic.SignedAngle.turn (face A s9 (endFace i left)).witness (site A s9 i) ∧
    (leave i left).value (coord A s9)=DiskCovering.Geometry.Basic.SignedAngle.turn (site A s9 i) (face A s9 (endFace i left)).witness := by
  cases left
  · have ev := (reversed_edge_halves A s9 cap i).1
    simp [enter,leave,endFace,Lin.value,coord_h,ev,first]
  · have edge := reversed_edge_halves A s9 cap (before i)
    have next : finRotate 9 (before i)=i := (finRotate 9).apply_symm_apply i
    simp only [next] at edge
    simp [enter,leave,endFace,Lin.value,coord_h,edge.2,second,next]

theorem faces_touch (i : Shell) (side : Bool) : touches (endFace i side) i := by
  cases side
  · exact Or.inl rfl
  · exact Or.inr ((finRotate 9).apply_symm_apply i)

theorem real_witnesses (cap : R≤workingUpper) (i : Shell) (n : Nat) (l r : Bool) :
    (witnesses i n l r).value (coord A s9)=
      DiskCovering.Geometry.Basic.SignedAngle.turn (face A s9 (endFace i l)).witness (site A s9 i)+along A s9 i n+
        DiskCovering.Geometry.Basic.SignedAngle.turn (site A s9 (walk i n)) (face A s9 (endFace (walk i n) r)).witness := by
  simp only [witnesses,Lin.value,(actual_endpoints A s9 cap i l).1,real_path A s9 cap,
    (actual_endpoints A s9 cap (walk i n) r).2]

end
end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear
