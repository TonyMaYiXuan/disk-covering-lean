module

public import DiskCovering.N29.Lower.B15.Four.Attach

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open scoped Fin.NatCast Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v : Fin 10→Fin n} {N : Network D Q v} {T : Routed N}

theorem stop_number (V : ℕ→ℕ) (mon : Monotone V) {t : Fin 10} {j : ℕ} (lo : V t.val≤j) (hi : j<V (t.val+1)) :
    before V (j+1)=t.val+1 := by
  have eq : Finset.univ.filter (fun i : Fin 10=>V i.val<j+1)=Finset.univ.filter (fun i : Fin 10=>i.val≤t.val) := by
    ext i;simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro low;by_contra! gt;have:=mon (show t.val+1≤ i.val by omega);omega
    · intro bound;have:=mon bound;omega
  rw [before,eq]
  exact (by decide : ∀ t : Fin 10,(Finset.univ.filter (fun i : Fin 10=>i.val≤t.val)).card=t.val+1) _

theorem occurrence (C : Cut T) (u : Fin 10) (e : U4) (present : e∈N.fanSides u) :
    ∃ j : Corner N.k,seam T C.start j=u ∧ sideEdge N.k C.perm C.offset j=e := by
  let i:=u-C.start-1
  have uEq : C.start+i+1=u:=by dsimp [i];abel
  have used : e∈T.word u:=(by
    by_contra away
    have z:=List.count_eq_zero.mpr away
    rw [T.count,ite_eq_left present] at z
    omega : e∈T.word u)
  obtain ⟨t,ht,atE⟩:=List.mem_iff_getElem.mp used
  let l:=read T C.start i.val
  let pos:=l.length+t
  have sc:=cursor_succ T C.start i.val
  have cast : (i.val:Fin 10)=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [cast,uEq] at sc
  have higher:=cursor_mono T C.start (show i.val+1≤10 by omega)
  rw [C.total] at higher
  have width : pos<(sourceWalk.get N.k).length:=by change cursor T C.start i.val+t<_ ;omega
  let j : Corner N.k:=⟨pos,width⟩
  have bounds : before (cursor T C.start) (j.val+1)=i.val+1:=stop_number _ (cursor_mono T C.start)
    (by change cursor T C.start i.val≤cursor T C.start i.val+t;omega)
    (by change cursor T C.start i.val+t<cursor T C.start (i.val+1);omega)
  have trueSeam : seam T C.start j=u:=by
    unfold seam slotAt
    rw [bounds,Nat.cast_add,cast,Nat.cast_one,←add_assoc,uEq]
  obtain ⟨post,eq⟩:=extend T C.start (i.val+1) (10-(i.val+1))
  rw [show i.val+1+(10-(i.val+1))=10 by omega,C.sequence] at eq
  have seg : read T C.start (i.val+1)=l++T.word u:=by simp [l,read,chain,cast,←uEq,add_assoc]
  rw [seg] at eq
  have lookup : (canonical N.k C.perm C.offset)[j.val]?=some e:=by
    change (canonical N.k C.perm C.offset)[l.length+t]?=some e
    rw [eq,List.append_assoc,List.getElem?_append_right (by omega),show l.length+t-l.length=t by omega,List.getElem?_append_left ht]
    simp [ht,atE]
  exact ⟨j,trueSeam,Option.some.inj ((prefixes _ _ _ j).2.symm.trans lookup)⟩

theorem all_DDS (C : Cut T) :
    Finset.univ.image (fun j : Corner N.k=>insert (v (atRank (starts D Q v) C.start (keptBelow C (j.val+1))))
      ((sideEdge N.k C.perm C.offset j).image N.w))=
    Finset.univ.image (junctionFace N.k N.w v N.pos) := by
  ext f
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    let e:=sideEdge N.k C.perm C.offset j
    have src : e∈sourceSides.get N.k := C.symmetry.1 ▸ Finset.mem_image_of_mem (fun f : U4=>f.image (rename C.perm))
      (walk_sides _ (spin _ C.offset j))
    have inC : seam T C.start j∈shellChoices (central D Q) v N.w e:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,C.junctions j⟩
    obtain ⟨i,im,pi⟩:=Finset.mem_image.mp ((N.junctions.positions e src).symm ▸ inC)
    exact ⟨i,by rw [source_seam];simp only [junctionFace,pi,(Finset.mem_filter.mp im).2,e]⟩
  · rintro ⟨i,rfl⟩
    let e:=walkEdge N.k i
    let s:=N.pos i
    have m : e∈N.fanSides s:=(N.getSDD (walk_sides N.k i)).mp (N.junctions.real i)
    obtain ⟨j,h,p⟩:=occurrence C s e m
    exact ⟨j,by rw [source_seam,h,p];rfl⟩
end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tour
