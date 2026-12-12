module

public import DiskCovering.N30.Lower.B18.K10.Degrees.Local
public import DiskCovering.N30.Lower.B18.Planar.ZeroShell

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenPrefixDegree
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarBudget
open scoped Classical

abbrev Tile := Finset Site

def outerFace (w : Word) (i : Fin 10) (j : Fin (w.width i)) :=
  let q:=«prefix» w i.val+offset w i j.val
  if w.skip i j then skippedRow i q else singleRow i q

private theorem read_outer (w : Word) (i : Fin 10) (j : Fin (w.width i)) {t : Tile}
    (member : t∈entryRows w i j) (on : shell i∈t) : outerFace w i j=t:=by
  cases h:w.skip i j with
  | false=>simpa [outerFace,entryRows,h,eq_comm] using member
  | true=>
    simp only [entryRows,h,ite_true,Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl
    · simp [earRow,shell,own] at on
    · simp [outerFace,h]

def inner (C : Finset Tile) (i : Fin 10) := (C.filter fun f=>shell i∈f).card

theorem upper (C : Finset Tile) (w : Word) (i : Fin 10) :
    degree (region C w) (.inl i)≤ inner C i+2+w.width i:=by
  let base:=C.filter fun t=>shell i∈t
  let rim:Finset Tile:={rimRow w i,rimRow w (i-1)}
  let edges:=Finset.univ.image (outerFace w i)
  have source:((region C w).filter (fun t=>shell i∈t))⊆(base∪rim)∪edges:=by
    intro t member
    obtain ⟨ent,on⟩:=Finset.mem_filter.mp member
    rcases Finset.mem_union.mp ent with core|collar
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨core,on⟩))
    rcases Finset.mem_union.mp collar with boundary|face
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp boundary
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      rcases (Planar.B18Actual.ZeroShell.rim_mem w i j).mp on with atI|previous
      · simp [rim,atI]
      · have atPrev:j=i-1:=by rw [previous];abel
        simp [rim,atPrev]
    · obtain ⟨j,_,near⟩:=Finset.mem_biUnion.mp face
      obtain ⟨k,_,present⟩:=Finset.mem_biUnion.mp near
      have same:=Planar.B18Actual.ZeroShell.entry w i j k present on
      subst j
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,read_outer w i k present on⟩)
  have rimSize:rim.card≤2:=by
    simpa only [rim,Finset.card_singleton] using Finset.card_insert_le (rimRow w i) ({rimRow w (i-1)}:Finset Tile)
  have wireCount:edges.card≤w.width i:=by
    simpa [edges] using (Finset.card_image_le (s:=Finset.univ) (f:=outerFace w i))
  have z:=Finset.card_le_card source
  have a:=Finset.card_union_le base rim
  have b:=Finset.card_union_le (base∪rim) edges
  change _≤base.card+2+w.width i
  change ((region C w).filter (fun t=>shell i∈t)).card≤_
  omega

def adjacency (C : Finset Tile) (i j : Fin 10) := decide (∃t∈C,shell i∈t ∧ shell j∈t)

structure Info where
  incidence : Fin 10→Nat
  next : Fin 10→Fin 10→Bool

def info (C : Finset Tile) : Info:=
  let ds:=Vector.ofFn (inner C)
  let edges:=Vector.ofFn (fun i=>Vector.ofFn (adjacency C i))
  ⟨ds.get,fun i j=>(edges.get i).get j⟩

theorem incidence_eq (C : Finset Tile) (i : Fin 10) : (info C).incidence i=inner C i:=by
  simp only [info,Exact.Certificate.FiniteTable.vector_get_ofFn]
theorem edge_eq (C : Finset Tile) (i j : Fin 10) : (info C).next i j=adjacency C i j:=by
  simp only [info,Exact.Certificate.FiniteTable.vector_get_ofFn]

def check (V : Info) (t : Option (Nat×Nat)) (p : List Nat) :=
  let w:=Fans.B18Actual.FanChart.word ⟨p,t⟩
  let top:=fun i=>V.incidence i+2+w.width i
  let seen:=(List.finRange 10).filter fun i=>decide (i.val<p.length)
  seen.all (fun i=>decide (4≤top i)) && seen.all (fun i=>decide (top i≠4) ||
    seen.all fun j=>i==j || decide (top j≠4) || !V.next i j)

theorem required (C : Finset Tile) (t : Option (Nat×Nat)) (p rest : List Nat)
    (good : DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenLocalDegrees.possible (region C (Fans.B18Actual.FanChart.word ⟨p++rest,t⟩))=true) : check (info C) t p=true:=by
  let w:=Fans.B18Actual.FanChart.word ⟨p++rest,t⟩
  let S:=region C w
  let seen:=(List.finRange 10).filter fun i=>decide (i.val<p.length)
  let top:=fun (i:Fin 10)=>inner C i+2+(Fans.B18Actual.FanChart.word ⟨p,t⟩).width i
  obtain ⟨low,free⟩:=Bool.and_eq_true_iff.mp good
  have degreeMin:∀i,4≤degree S i:=of_decide_eq_true low
  have bound (i:Fin 10) (used:i∈seen) : degree S (.inl i)≤top i:=by
    have short:i.val<p.length:=of_decide_eq_true (List.mem_filter.mp used).2
    have long:i.val<(p++rest).length:=by simp only [List.length_append];omega
    have equal:(p++rest).getD i.val 0=p.getD i.val 0:=by
      rw [List.getD_eq_getElem p 0 short,List.getD_eq_getElem (p++rest) 0 long,List.getElem_append_left short]
    have u:=upper C w i
    simpa only [S,top,w,Fans.B18Actual.FanChart.word,equal] using u
  have singleton (i:Fin 10) (mem:i∈seen) (atFour:top i=4) : (Sum.inl i:Interior)∈DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenLocalDegrees.four S:=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_antisymm ((bound i mem).trans atFour.le) (degreeMin _)⟩
  unfold check
  simp only [incidence_eq,edge_eq]
  change seen.all (fun i=>decide (4≤top i)) && seen.all (fun i=>decide (top i≠4) ||
    seen.all fun j=>i==j || decide (top j≠4) || !adjacency C i j)=true
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact List.all_eq_true.mpr fun i inside=>decide_eq_true ((degreeMin _).trans (bound i inside))
  · apply List.all_eq_true.mpr
    intro i vi
    by_cases a:top i=4
    · simp only [a,ne_self_iff_false,decide_false,Bool.false_or]
      apply List.all_eq_true.mpr
      intro j vj
      by_cases eq:i=j
      · simp [eq]
      by_cases b:top j=4
      · have h:¬∃f∈C,shell i∈f ∧ shell j∈f:=by
          rintro ⟨f,core,xi,xj⟩
          have both:=(Finset.checkAll_eq_true _ _).mp ((Finset.checkAll_eq_true _ _).mp free _ (singleton i vi a)) _ (singleton j vj b)
          have incomparable:(Sum.inl i:Interior)≠.inl j:=by simpa using eq
          have inside:S.checkAll (fun z=>decide (¬(shell i∈z ∧ shell j∈z)))=true:=by simpa [S,w,shell,incomparable] using both
          exact (of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp inside f (Finset.mem_union_left _ core))) ⟨xi,xj⟩
        simp [adjacency,h]
      · simp [b]
    · simp [a]

end DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenPrefixDegree
