module

public import DiskCovering.N29.Lower.B17.OuterStarWord
meta import DiskCovering.N29.Lower.B17.OuterStarWord

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.OuterStar
open Geometry.Basic (cross length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Fan.B17Unit22.FanCentral Fan.B17Unit22.FanWords Classification.B17Unit22.FanOuter Fan.B17Unit22.FanOuter
noncomputable section

def allFaces (w : List Int) := (tips.map (rowFor w))++currentRows w
def boundary (w : List Int) := tips.map (link w)
def layout (w : List Int) := tips.all (valid w) && decide
  ((((currentStars w).flatMap Fan.B17Unit22.FanCentral.Link.keys)++((boundary w).flatMap Fan.B17Unit22.FanCentral.Link.keys)).Perm ((allFaces w).flatMap Fan.B17Unit22.FanCentral.Payment.keys))

private theorem sum_add {α : Type} (l : List α) (f g : α→ℝ) :
    (l.map (fun x=>f x+g x)).sum=(l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih];ring

private theorem tight {α : Type} (xs : List α) (f : α→ℝ) (a : ℝ) (each : ∀ x∈xs,a≤f x)
    (total : (xs.map f).sum≤(xs.length:ℝ)*a) : ∀ x∈xs,f x=a := by
  induction xs with
  | nil => simp
  | cons s rest ih =>
    have h := each s (by simp)
    have e : ∀ z∈rest,a≤f z := fun z m=>each z (by simp [m])
    have restLo := sum_const_bound rest f a e
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at total
    have same : f s=a := by linarith only [h,restLo,total]
    intro x member
    rcases List.mem_cons.mp member with eq|tail
    · subst x;exact same
    · exact ih e (by linarith only [same,total]) x tail

theorem exact_stars {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (outer : outerRows T.word=true) (inside : insideCheck T.word=true) (ok : layout T.word=true) :
    ∀ s∈currentStars T.word,s.sweep (scaled d T.label)=2*Real.pi := by
  let w := T.word
  let p := scaled d T.label
  unfold insideCheck at inside
  have angleCheck := (Bool.and_eq_true_iff.mp inside).1
  unfold angleBook at angleCheck
  obtain ⟨rows,stars,num,rownum,_⟩ := of_decide_eq_true angleCheck
  unfold layout at ok
  obtain ⟨ports,hp⟩ := Bool.and_eq_true_iff.mp ok
  have matching : (((currentStars w).flatMap Fan.B17Unit22.FanCentral.Link.keys)++((boundary w).flatMap Fan.B17Unit22.FanCentral.Link.keys)).Perm
      ((allFaces w).flatMap Fan.B17Unit22.FanCentral.Payment.keys) := of_decide_eq_true hp
  have totalKeys := (matching.map (amt p)).sum_eq
  have keySum (l : List Link) : ((l.flatMap Fan.B17Unit22.FanCentral.Link.keys).map (amt p)).sum=(l.map fun s=>s.sweep p).sum := by
    rw [sum_flat];simp only [Fan.B17Unit22.FanCentral.Link.eval]
  rw [List.map_append,List.sum_append,keySum,keySum,sum_flat] at totalKeys
  have chart (f : Payment) (mem : f∈allFaces w) : (f.keys.map (amt p)).sum=Real.pi := by
    have geo : f.valid w=true := by
      rcases List.mem_append.mp mem with left|right
      · obtain ⟨j,m,rfl⟩ := List.mem_map.mp left;exact (read_row outer m).1
      · exact rows f right
    have t := f.actual_chart L D.incidences.recurs cap T.faces_mem geo
    simpa only [Fan.B17Unit22.FanCentral.Payment.keys,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,key_amount,←add_assoc] using t.1
  have n16 : tips.length=16 := by decide
  change (currentRows w).length=22 at rownum
  change (currentStars w).length=12 at num
  have n38 : (allFaces w).length=38 := by simp only [allFaces,List.length_append,List.length_map,n16,rownum]
  have triangles := sum_const_eq (allFaces w) (fun f=>(f.keys.map (amt p)).sum) Real.pi chart
  rw [n38] at triangles
  have unique : (tips.map prev).Perm tips := by native_decide
  have symm := (unique.map (backward p)).sum_eq
  have outerBudget := sum_const_bound tips
    (fun j=>(link w j).sweep p+backward p (prev j)+forward p j) (2*Real.pi)
    (fun j mem=>angle_budget T L cap outer mem (List.all_eq_true.mp ports j mem))
  rw [n16,sum_add,sum_add] at outerBudget
  simp only [List.map_map,Function.comp_def] at symm
  rw [symm] at outerBudget
  have ring_ := from_original w D.incidences.recurs L.covering cap T.arcs (Bool.and_eq_true_iff.mp outer).1 T.faces_mem
  have sectors : (tips.map fun j=>forward p j+backward p j)=(tips.map fun j=>Real.pi+DiskCovering.N29.Lower.B17.B17Unit22.TipChain.angle p j) := by
    apply List.map_congr_left
    intro j m
    have pos := consecutive_cross ring_ L T.order T.arcs m
    change 0<cross (p (chord j).1) (p (chord j).2) at pos
    simpa only [forward,backward,DiskCovering.N29.Lower.B17.B17Unit22.TipChain.angle,Geometry.Basic.SignedAngle.value,pos.le,ite_true] using pair pos
  have prices := congrArg List.sum sectors
  have closed := closed_angles ring_
  change (tips.map (DiskCovering.N29.Lower.B17.B17Unit22.TipChain.angle p)).sum=2*Real.pi at closed
  rw [sum_add,sum_add,closed] at prices
  have ones := sum_const_eq tips (fun _=>Real.pi) Real.pi (fun _ _=>rfl)
  rw [n16] at ones
  have star (s : Link) (m : s∈currentStars w) : 2*Real.pi≤s.sweep p :=
    s.actual_sweep L D.incidences.recurs T.faces_mem (stars s m)
  apply tight (currentStars w) (fun s=>s.sweep p) (2*Real.pi) star
  rw [num]
  simp only [boundary,List.map_map,Function.comp_def] at totalKeys
  push_cast at outerBudget triangles ones ⊢
  linarith only [outerBudget,triangles,ones,prices,totalKeys]
end
end DiskCovering.N29.Lower.B17.B17Unit22.OuterStar
