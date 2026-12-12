module

public import DiskCovering.N29.Lower.B15.Four.RotateWalk
meta import DiskCovering.N29.Lower.B15.Four.RotateWalk

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v : Fin 10→Fin n} {N : Network D Q v}

def slotAt (s : Fin 10) (k : ℕ) : Fin 10:=s+(k:Fin 10)
def seam (T : Routed N) (s : Fin 10) (i : Corner N.k) := slotAt s (before (cursor T s) (i.val+1))

structure Cut (T : Routed N) where
  start : Fin 10
  perm : Fin 24
  offset : Corner N.k
  symmetry : preserves N.k perm
  sequence : read T start 10=canonical N.k perm offset
  start_live : start∈live (starts D Q v)
  total : cursor T start 10=(sourceWalk.get N.k).length
  proper : ∀ i : Fin 10,cursor T start i.val<(sourceWalk.get N.k).length
  supports : ∀ i : Fin 10,side N (start+i)=phase N.k perm offset ⟨cursor T start i.val,proper i⟩
  junctions : ∀ i : Corner N.k,insert (v (seam T start i)) ((sideEdge N.k perm offset i).image N.w)∈central D Q
  seams_live : ∀ i : Corner N.k,seam T start i∈live (starts D Q v)

theorem cut (T : Routed N) : Nonempty (Cut T) := by
  have length0 : 0<(sourceWalk.get N.k).length:=(by native_decide : ∀ k : Fin 4,0<(sourceWalk.get k).length) _
  let i0 : Corner N.k:=⟨0,length0⟩
  let s:=N.pos i0
  let e0:=walkEdge N.k i0
  have C:(T.word s).count e0=1:=by rw [T.count,ite_eq_left ((N.getSDD (walk_sides N.k i0)).mp (N.junctions.real i0))]
  have properS : s∈live (starts D Q v):=by
    by_contra absent
    have eAt:=(N.getSDD (walk_sides N.k i0)).mp (N.junctions.real i0)
    have touched : atCorner N.k i0∈N.U s:=(Finset.mem_filter.mp eAt).2 (Finset.mem_insert_self _ _)
    exact Finset.notMem_empty _ (T.tips s absent ▸ touched)
  obtain ⟨p,a,sym,first,steps⟩:=oriented T s
  have ncanon : (canonical N.k p a).length=(sourceWalk.get N.k).length:=by simp [canonical]
  have endp : cursor T s 10=(sourceWalk.get N.k).length:=(congrArg List.length steps).trans ncanon
  have cast (i : Fin 10) : (i.val:Fin 10)=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have strict (i : Fin 10) : cursor T s i.val<(sourceWalk.get N.k).length:=by
    have last:=cursor_succ T s 9
    change cursor T s 10=cursor T s 9+(T.word (s+9+1)).length at last
    rw [endp,(by decide : ∀ j : Fin 10,j+9+1=j) s] at last
    have width:=List.count_le_length (a:=e0) (l:=T.word s)
    have lo:=cursor_mono T s (show i.val≤9 by omega)
    omega
  have switches (j : Corner N.k) : sideEdge N.k p a j∈N.fanSides (seam T s j):=by
    obtain ⟨i,t,beforeAt,turn,width⟩:=cut_at T s endp j
    let u:=s+i+1
    let l:=read T s i.val
    obtain ⟨post,eq⟩:=extend T s (i.val+1) (10-(i.val+1))
    rw [show i.val+1+(10-(i.val+1))=10 by omega,steps] at eq
    have line : read T s (i.val+1)=l++T.word u:=by simp [l,read,chain,u,cast,add_assoc]
    rw [line] at eq
    let e:=(T.word u)[t]'width
    have atE : (T.word u)[t]?=some e:=by simp [e]
    have idx : l.length+t=j.val:=turn
    have h : (canonical N.k p a)[j.val]?=some e:=by
      rw [eq,←idx,List.append_assoc,List.getElem?_append_right (by omega),show l.length+t-l.length=t by omega,List.getElem?_append_left width,atE]
    have same : sideEdge N.k p a j=e:=Option.some.inj ((prefixes N.k p a j).2.symm.trans h)
    have used : (T.word u).count e≠0:=fun zero=>List.count_eq_zero.mp zero (List.mem_of_getElem? atE)
    have localE : e∈N.fanSides u:=by by_contra away; simp [T.count,away] at used
    have us : seam T s j=u:=by simp [seam,slotAt,beforeAt,cast,u,add_assoc]
    rw [same,us];exact localE
  refine ⟨⟨s,p,a,sym,steps,properS,endp,strict,?_,?_,?_⟩⟩
  · intro i
    let l:=read T s i.val
    obtain ⟨post,eq⟩:=extend T s i.val (10-i.val)
    rw [show i.val+(10-i.val)=10 by omega,steps] at eq
    have part : canonical N.k p a=l++post:=eq
    have atP:=(prefixes N.k p a (⟨l.length,strict i⟩ : Corner N.k)).1
    rw [show (canonical N.k p a).take l.length=l by simp [part]] at atP
    have atEnd:=ends T s i.val
    rw [cast,first] at atEnd
    exact Option.some.inj (atEnd.symm.trans atP)
  · intro i
    have loc:=switches i
    exact (N.getSDD (Finset.mem_filter.mp loc).1).mpr loc
  · intro i
    by_contra off
    have loc:=switches i
    have edgeNonempty : (sideEdge N.k p a i).Nonempty:=by
      have e : (walkEdge N.k (spin N.k a i)).Nonempty:=⟨_,Finset.mem_insert_self _ _⟩
      exact e.image _
    obtain ⟨z,zm⟩:=edgeNonempty
    exact Finset.notMem_empty _ (T.tips _ off ▸ (Finset.mem_filter.mp loc).2 zm)

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
