module

public import DiskCovering.N30.Lower.B17.Base16.Geometry127
meta import DiskCovering.N30.Lower.B17.Base16.Geometry127
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell Priced arc minimum_price)
open DiskCovering.N30.Lower.B16.LongCells.Eight (left right)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Fin.NatCast
abbrev Triple:=Vertex×Vertex×Vertex

def packet (k : ℕ) (p : Shape) : List Triple:=
  let ear:=if p.ear=4 then [] else [((p.ear.val:Vertex),((p.ear.val+1:ℕ):Vertex),((p.ear.val+2:ℕ):Vertex))]
  let arc:=(List.range (k+1)).filter (remaining k p.ear)
  let side (ab : ℕ×ℕ) : Triple:=(ab.1,ab.2,if ab.2≤p.a.val then 6 else if ab.2≤p.b.val then 7 else 8)
  [(6,7,8)]++ear++(arc.zip arc.tail).map side++
    [(6,(p.a.val:Vertex),7),(7,(p.b.val:Vertex),8)]

def requested (k : ℕ) (p : Shape) (u v : Vertex) : Bool:=
  if u.val<6 then
    if v.val<6 then ownerWire p.ear u v else remaining k p.ear u.val &&
      (if v=6 then decide (u.val≤p.a.val) else if v=7 then decide (p.a.val≤u.val ∧ u.val≤p.b.val)
        else decide (p.b.val≤u.val))
  else if v.val<6 then remaining k p.ear v.val &&
      (if u=6 then decide (v.val≤p.a.val) else if u=7 then decide (p.a.val≤v.val ∧ v.val≤p.b.val)
        else decide (p.b.val≤v.val))
  else decide (u≠v)

def completePacket (k : ℕ) (p : Shape) : Prop:=
  (packet k p).length=k+3 ∧ ∀t∈packet k p,t.1∈live k ∧ t.2.1∈live k ∧ t.2.2∈live k ∧
    requested k p t.1 t.2.1=true ∧ requested k p t.2.1 t.2.2=true ∧ requested k p t.2.2 t.1=true

instance (k : ℕ) (p : Shape) : Decidable (completePacket k p):=by unfold completePacket;infer_instance

theorem packet_ok {k : ℕ} (size : k=4 ∨ k=5) (p : Shape) (hp : p∈shapes k) : completePacket k p:=by
  have all : ((shapes 4).all (fun q=>decide (completePacket 4 q)))=true ∧
      ((shapes 5).all (fun q=>decide (completePacket 5 q)))=true:=by native_decide
  have ok:=size.elim (fun e=>e.symm ▸ all.1) (fun e=>e.symm ▸ all.2)
  exact of_decide_eq_true (List.all_eq_true.mp ok p hp)

/-- The small table only requests edges subscribed by the contact masks.
All other true contacts in the cap may be ignored. -/
theorem wire_requested {k : ℕ} {r : Raw} {p : Shape} (hit : realizes k r p=true) {u v : Vertex}
    (req : requested k p u v=true) : wire r u v=true:=by
  obtain ⟨ear,list⟩:=Bool.and_eq_true_iff.mp hit
  have earEq : p.ear=4 ∨ p.ear=r.ear:=by simpa using ear
  have own {i j : Vertex} (o : ownerWire p.ear i j=true) : ownerWire r.ear i j=true:=by
    rcases earEq with none|same
    · simp only [ownerWire,decide_eq_true_eq] at o ⊢
      have v : p.ear.val=4:=congrArg Fin.val none
      omega
    · simpa only [same] using o
  have contact {i j : Vertex} (io : i.val<6) (outer : 6≤j.val)
      (mark : (remaining k p.ear i.val && (if j=6 then decide (i.val≤p.a.val) else if j=7 then
          decide (p.a.val ≤ i.val ∧ i.val≤p.b.val) else decide (p.b.val ≤ i.val)))=true) :
      Strip.hit (r.flap j) i=true:=by
    obtain ⟨rem,inside⟩:=Bool.and_eq_true_iff.mp mark
    let v : Fin 6:=⟨i.val,io⟩
    have h:=List.all_eq_true.mp list v (List.mem_finRange _)
    simp only [v,rem,Bool.not_true,Bool.false_or,Bool.and_eq_true_iff,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases inner_slots j with no|rfl|rfl|rfl
    · omega
    · change r.left.val.testBit i.val=true
      have bound : i.val≤p.a.val:=of_decide_eq_true inside
      exact h.1.1.resolve_left (by omega)
    · change r.center.val.testBit i.val=true
      have bound : p.a.val ≤ i.val ∧ i.val≤p.b.val:=of_decide_eq_true inside
      exact h.1.2.resolve_left (by omega)
    · change r.right.val.testBit i.val=true
      have bound : p.b.val ≤ i.val:=of_decide_eq_true inside
      exact h.2.resolve_left (by omega)
  by_cases a : u.val<6 <;> by_cases b : v.val<6
  · simpa only [wire,ite_eq_left a,ite_eq_left b] using own (by simpa only [requested,ite_eq_left a,ite_eq_left b] using req)
  · simpa only [wire,ite_eq_left a,ite_eq_right b] using contact a (by omega : 6≤v.val)
      (by simpa only [requested,ite_eq_left a,ite_eq_right b] using req)
  · simpa only [wire,ite_eq_right a,ite_eq_left b] using contact b (by omega : 6≤u.val)
      (by simpa only [requested,ite_eq_right a,ite_eq_left b] using req)
  · simpa only [requested,wire,ite_eq_right a,ite_eq_right b] using req

noncomputable section
variable {n : ℕ} (D : RadialStrictVoronoiCover n radius) {a : Fin D.B} {k : ℕ}
variable (G : Classification.ThreeEdge.Cut D a (path D a k)) (y : Fin D.m)

structure Faces (p : Shape) where
  original : ∀ _t : {t//t∈packet k p},D.Face
  marks : ∀t, (original t).val={label D G y t.val.1,label D G y t.val.2.1,label D G y t.val.2.2}

theorem actual {r : Raw} (rr : Reading D G y r) {p : Shape} (sub : realizes k r p=true)
    (size : k=4 ∨ k=5) (hp : p∈shapes k) : Nonempty (Faces D G y p):=by
  have made (t:{t//t∈packet k p}) : ∃f : D.Face,f.val={label D G y t.val.1,label D G y t.val.2.1,label D G y t.val.2.2}:=by
    obtain ⟨a,b,c,ab,bc,ca⟩:=(packet_ok size p hp).2 t.val t.property
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover D.prepared.private_points
      ((rr.contact _ _ a b).mp (wire_requested sub ab)) ((rr.contact _ _ b c).mp (wire_requested sub bc))
      ((rr.contact _ _ c a).mp (wire_requested sub ca))
  choose f t using made
  exact ⟨⟨f,t⟩⟩

open Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel B15.PositiveCells
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable (C : MinimumCell M w) (eight : C.band=.eight) (K : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.Original M C eight)

theorem physical (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) :
    let G:=rawCut M C eight K
    ∃ (y : Fin (original M).val.m) (p : Shape),y∈Classification.ThreeEdge.insideSites (original M).val G ∧
      p∈shapes (C.inside+1) ∧ Nonempty (Faces (original M).val G y p):=by
  let D:=(original M).val
  let G:=rawCut M C eight K
  obtain ⟨one,y,_,_,f,_,_,inner,_,_,_,face,_,_⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.FourTwo.sole_site M C eight K hn hb S
  have h:=minimum_price M hb S C
  have size : C.inside+1=4 ∨ C.inside+1=5:=by
    simp only [Priced,eight,reduceCtorEq,false_and,false_or,true_and] at h
    rcases h with h|h <;> omega
  obtain ⟨P,A⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.physical M hn hb
  have few : Classification.B17Profile.Outer.SeventeenProfile.ears D≤1:=by dsimp only [D];rw [M.trace_initial];exact A.ears_le_one
  have hmD : D.m≤30:=by dsimp only [D];rw [M.trace_initial];exact hn.le
  have hbD : D.B=16:=by dsimp only [D];rw [M.trace_initial];exact hb
  obtain ⟨r,read,held⟩:=raw_graph D G y hmD hbD size few one inner f face
  obtain ⟨p,legal,used⟩:=exhaustive _ size r held
  exact ⟨y,p,inner,legal,actual D G y read used size legal⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
open Root (radius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators Fin.NatCast Fin.CommRing
noncomputable section

variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m} {m : ℕ}
variable (R : Ring D a x m) (rev : Bool) (hb : D.B=16)

theorem along_digit {j : ℕ} (lt : j<R.K) : (runWord R rev)[j]! = R.count (along R rev j):=by
  have small : j<(runWord R rev).length:=by simpa [runWord] using lt
  rw [getElem!_pos (runWord R rev) j small]
  simp only [runWord,List.getElem_ofFn]
  exact congrArg (fun i=>R.count (order R rev i)) (Fin.ext (Nat.mod_eq_of_lt lt).symm)

theorem along_is_mark {j : ℕ} (lt : j<R.K) : along R rev j=R.mark ↔ j=4:=by
  rw [←along_mark R rev]
  have low : 4<R.K:=by have :=R.size;omega
  constructor
  · intro eq
    have same:=(order R rev).injective eq
    simpa only [Fin.mk.injEq,Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt lt] using same
  · rintro rfl;rfl

theorem phase_prefix (side : m=1 ∨ m=2) (j : ℕ) (hj : j≤R.K) :
    phase R rev j=(((runWord R rev).take j).sum:Fin 16)+(if 4<j then 1 else 0):=by
  induction j with
  | zero=>simp [phase]
  | succ j ih=>
    have lt : j<R.K:=by omega
    let v:=runWord R rev
    have ij : j<v.length:=by simpa [v,runWord] using lt
    have eq : v[j]=R.count (along R rev j):=by simpa only [v,getElem!_pos v j ij] using along_digit R rev lt
    have sub:=ih lt.le
    change (∑ k∈Finset.range (j+1),(steps R (along R rev k):Fin 16))=((v.take (j+1)).sum:Fin 16)+_
    rw [Finset.sum_range_succ,show (∑ k∈Finset.range j,(steps R (along R rev k):Fin 16))=phase R rev j from rfl,sub]
    change ((v.take j).sum:Fin 16)+_+_=_
    rw [List.take_succ_eq_append_getElem ij,List.sum_append,List.sum_cons,List.sum_nil,add_zero,eq,
      step_count R side]
    simp only [along_is_mark R rev lt]
    push_cast
    rcases lt_trichotomy j 4 with less|same|more
    · simp [show j≠4 by omega,show ¬4<j by omega,show ¬4<j+1 by omega]
    · subst j;norm_num;abel
    · simp [show j≠4 by omega,more,show 4<j+1 by omega];abel

private theorem prefix_sum (pre c post : List ℕ) (j : ℕ) (hj : j≤c.length) :
    ((pre++c++post).take (pre.length+j)).sum=pre.sum+(c.take j).sum:=by
  rw [List.append_assoc,List.take_append,List.take_of_length_le (by omega),
    show pre.length+j-pre.length=j by omega,List.take_append_of_le_length hj,List.sum_append]

structure Window (s : Strip) where
  pre : List ℕ
  core : List ℕ
  post : List ℕ
  split : runWord R rev=pre++core++post
  marked : pre.length+marker s=4
  map_index : routing core s=true
  complete : s.full=true → pre=[] ∧ post=[]

theorem window {s : Strip} (fit : Fits (runWord R rev) s) : Nonempty (Window R rev s):=by
  rcases fit with ⟨full,eq,route⟩|⟨bare,pre,c,post,split,mark,match'⟩
  · exact ⟨⟨[],runWord R rev,[],by simp,by simp [marker,full],route,fun _=>⟨rfl,rfl⟩⟩⟩
  · exact ⟨⟨pre,c,post,split,mark,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp match').2).2,fun h=>by simp_all⟩⟩

variable {s : Strip} (U : Window R rev s)

theorem window_base (side : m=1 ∨ m=2) (i : ℕ) (hi : i≤U.core.length) :
    signedBase R rev hb (along R rev (U.pre.length+i))=wordPhase U.core (marker s) i:=by
  have hmeta:=of_decide_eq_true (Bool.and_eq_true_iff.mp U.map_index).1
  obtain ⟨_,_,inside,_⟩:=hmeta
  have size : R.K=U.pre.length+U.core.length+U.post.length:=by
    simpa [runWord,Nat.add_assoc] using congrArg List.length U.split
  have leg:=phase_prefix R rev side (U.pre.length+i) (by omega)
  have mid:=phase_prefix R rev side 4 (by have :=R.size;omega)
  rw [signed_start R rev hb side,leg,mid,U.split,prefix_sum _ _ _ _ hi,
    ←U.marked,prefix_sum _ _ _ _ (by omega : marker s≤U.core.length)]
  simp only [wordPhase,Nat.add_lt_add_iff_left,lt_self_iff_false,ite_false,add_zero,Nat.cast_add]
  abel

theorem window_port (side : m=1 ∨ m=2) (j : ℕ) (hj : j<s.word.length) :
    let v:=along R rev (U.pre.length+j)
    let t:=signedBase R rev hb v
    skip U.core s j+s.word[j]!≤R.count v ∧
    ((beginOwner s j:ℕ):Fin 16)=t+(skip U.core s j:Fin 16) ∧
    (usesSSO s j=true → ((endOwner s j:ℕ):Fin 16)=t+(R.count v:Fin 16)):=by
  obtain ⟨shape,checks⟩:=Bool.and_eq_true_iff.mp U.map_index
  have k:=((of_decide_eq_true shape).1 : s.word.length=U.core.length)
  have loc : j<U.core.length:=k ▸ hj
  have found:=of_decide_eq_true (List.all_eq_true.mp checks j (List.mem_range.mpr loc))
  have size : R.K=U.pre.length+U.core.length+U.post.length:=by
    simpa [runWord,Nat.add_assoc] using congrArg List.length U.split
  have r : U.pre.length+j<R.K:=by omega
  have len_run : U.pre.length+j<(runWord R rev).length:=by simpa [runWord] using r
  have width:=along_digit R rev r
  rw [getElem!_pos (runWord R rev) (U.pre.length+j) len_run] at width
  simp only [U.split,List.append_assoc,
    List.getElem_append_right (show U.pre.length≤U.pre.length+j by omega),
    Nat.add_sub_cancel_left,List.getElem_append_left loc] at width
  dsimp only
  rw [window_base R rev hb U side j loc.le,←width]
  simpa only [getElem!_pos U.core j loc] using found

def OriginalPlacement (U : Window R rev s) : Prop:=∀ j : ℕ,j<s.word.length →
  let v:=along R rev (U.pre.length+j)
  let t:=signedBase R rev hb v
  skip U.core s j+s.word[j]!≤R.count v ∧
  ((beginOwner s j:ℕ):Fin 16)=t+(skip U.core s j:Fin 16) ∧
  (usesSSO s j=true → ((endOwner s j:ℕ):Fin 16)=t+(R.count v:Fin 16))

theorem matched_window {s : Strip} (side : m=1 ∨ m=2) (fit : Fits (runWord R rev) s) :
    ∃ U : Window R rev s, OriginalPlacement R rev hb U:=by
  obtain ⟨U⟩:=window R rev fit
  exact ⟨U,window_port R rev hb U side⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end
