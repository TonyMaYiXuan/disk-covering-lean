module

public import DiskCovering.N29.Lower.B15.Bridge.SourceCharge
meta import DiskCovering.N29.Lower.B15.Bridge.SourceCharge

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Chain
open DiskCovering.N29.Lower.Classification (triangle_shoelace_sharp)
open Geometry.Basic (cross length)
open Geometry.Radial (sqDist_swap)
open DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior (area10)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped Fin.NatCast BigOperators Classical
noncomputable section

abbrev Triangle := Site×Site×Site
abbrev Edge := Site×Site
def triangle (t : Triangle) : Finset Site := {t.1,t.2.1,t.2.2}
def boundary (t : Triangle) : List Edge := [(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]
def outside (g : Run→ℕ) : List Triangle := (List.finRange 12).flatMap fun j =>
  ((List.range (g j)).map fun k =>
    let i : Slot := ((startAt g j+k:ℕ):Slot)
    (inner (walk j),outer i,outer (i+1))) ++
  [(inner (walk (j+1)),inner (walk j),outer ((startAt g j+g j:ℕ):Slot))]
def shellRim : List Edge := List.ofFn (fun i : Fin 10 => (inner (shell i),inner (shell (i+1))))
def outerBack : List Edge := List.ofFn (fun i : Slot => (outer (i+1),outer i))
def cancel : List Edge→List Edge→List Edge
  | [],st => st
  | t::ts,st => cancel ts (if t.swap∈st then st.erase t.swap else t::st)
def test (i : Id) := let g := originalWord i;let faces := outside g
  decide (faces.length=27 ∧ (∀ t∈faces,triangle t∈centers g) ∧
    cancel (faces.flatMap boundary ++ shellRim ++ outerBack) []=[])
set_option maxHeartbeats 0 in
theorem verified : ∀ i : Id,test i=true := by native_decide

def value (z : Site→Point) (e : Edge) := cross (z e.1) (z e.2)/2
def integral (z : Site→Point) (l : List Edge) := (l.map (value z)).sum

theorem cancel_sum (z : Site→Point) (l st : List Edge) : integral z (cancel l st)=integral z l+integral z st := by
  induction l generalizing st with
  | nil => simp [integral,cancel]
  | cons t ts ih =>
    have rev : value z t.swap= -value z t := by dsimp [value,cross];ring
    by_cases hit : t.swap∈st
    · have eq := ((List.perm_cons_erase hit).map (value z)).sum_eq
      simp only [List.map_cons,List.sum_cons,rev] at eq
      rw [cancel,ite_eq_left hit,ih]
      simp only [integral,List.map_cons,List.sum_cons] at *;linarith only [eq]
    · rw [cancel,ite_eq_right hit,ih]
      simp only [integral,List.map_cons,List.sum_cons];ring

theorem triangles_paid {r : ℝ} {g : Run→ℕ} (U : ChargePlacement g r) (l : List Triangle)
    (inSource : ∀ t∈l,triangle t∈centers g) :
    integral U.center (l.flatMap boundary)≤(l.length:ℝ)*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
  induction l with
  | nil => simp [integral]
  | cons t l ih =>
    obtain ⟨w,pay⟩ := U.face (triangle t) (inSource t (by simp))
    have paid (i) (hi : i∈triangle t) : sqDist w (U.center i)≤r^2 := (sqDist_swap _ _).trans_le (pay i hi)
    have cap := triangle_shoelace_sharp w _ _ _ (paid t.1 (by simp [triangle]))
      (paid t.2.1 (by simp [triangle])) (paid t.2.2 (by simp [triangle]))
    have cost : integral U.center (boundary t)≤(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
      simp [integral,boundary,value,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
      linarith only [cap]
    have rest := ih (fun i m => inSource i (List.mem_cons_of_mem _ m))
    simp only [List.flatMap_cons,List.length_cons,Nat.cast_succ,integral,List.map_append,List.sum_append] at *
    linarith only [rest,cost]

/-- The signed exterior chain includes both traversals of the bridge. Those two directed
edges cancel exactly, also for zero-length outer fans. -/
theorem annulus {r : ℝ} (i : Id) (U : ChargePlacement (originalWord i) r) :
    outerArea (fun j => U.center (outer j))-area10 (fun j => U.center (inner (shell j)))≤27*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
  obtain ⟨len,faces,zero⟩ := of_decide_eq_true (verified i)
  let l := outside (originalWord i)
  have cost := triangles_paid U l faces
  have total := cancel_sum U.center (l.flatMap boundary ++ shellRim ++ outerBack) []
  rw [zero] at total
  have shellPay : integral U.center shellRim=area10 (fun j => U.center (inner (shell j))) := by
    simp only [integral,value,shellRim,List.map_ofFn,List.sum_ofFn,area10,Function.comp_apply,Finset.sum_div]
  have rimPay : integral U.center outerBack= -outerArea (fun j => U.center (outer j)) := by
    have rev (a b : Point) : cross b a/2= -(cross a b/2) := by dsimp [cross];ring
    simp only [integral,value,outerBack,List.map_ofFn,List.sum_ofFn,Function.comp_apply,outerArea,Finset.sum_div]
    calc
      _ = ∑ j : Slot, -(cross (U.center (outer j)) (U.center (outer (j+1)))/2) := Finset.sum_congr rfl (fun _ _ => rev _ _)
      _ = _ := by rw [Finset.sum_neg_distrib]
  have add (a b : List Edge) : integral U.center (a++b)=integral U.center a+integral U.center b := by simp [integral]
  simp only [add,shellPay,rimPay,show integral U.center []=0 from rfl,add_zero] at total
  rw [show l.length=27 from len] at cost
  norm_num only [Nat.cast_ofNat] at cost
  linarith only [total,cost]

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Chain
