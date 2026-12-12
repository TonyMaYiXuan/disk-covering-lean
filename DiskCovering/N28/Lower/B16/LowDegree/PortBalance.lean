module

public import DiskCovering.N28.Lower.B16.LowDegree.CentralPorts
public import DiskCovering.N28.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.PortBalance
open Geometry.Basic (cross length)
open DiskCovering.N28.Lower.Energy.Area.Network B15.BoundaryBand DiskCovering.N28.Lower.B16.LowDegree.BoundaryBand
open scoped BigOperators

def key (e : Arc) : Site×Site := if e.i≤e.j then (e.i,e.j) else (e.j,e.i)
def signed (e : Arc) : Int := if e.i≤e.j then e.sign else -e.sign
def coefficient (l : List Arc) (k : Site×Site) : Int :=
  (l.map (fun e => if key e=k then signed e else 0)).sum

/-- Test the signed, unoriented edges present in either polygonal chain. -/
def agrees (left right : List Arc) : Bool :=
  (left++right).all fun e => coefficient left (key e)==coefficient right (key e)

private def toRawArc (a : Arc) : Lower.NativeKernel.RawArc := ⟨a.i, a.j, a.sign⟩

private theorem rawArcKey_inj {a b : Arc}
    (h : Lower.NativeKernel.rawArcKey (toRawArc a) = Lower.NativeKernel.rawArcKey (toRawArc b)) :
    key a = key b := by
  unfold Lower.NativeKernel.rawArcKey toRawArc at h
  dsimp only at h
  simp only [key, Fin.le_def]
  have hai := a.i.isLt; have haj := a.j.isLt; have hbi := b.i.isLt; have hbj := b.j.isLt
  by_cases ha : a.i.val ≤ a.j.val <;> by_cases hb : b.i.val ≤ b.j.val <;>
    (simp only [ha, hb, ↓reduceIte] at h ⊢; simp only [Prod.mk.injEq, Fin.ext_iff]; omega)

private theorem rawArcKey_eq_iff (a b : Arc) :
    Lower.NativeKernel.rawArcKey (toRawArc a) = Lower.NativeKernel.rawArcKey (toRawArc b) ↔
      key a = key b := by
  constructor
  · exact rawArcKey_inj
  · intro h
    simp only [key, Fin.le_def] at h
    unfold Lower.NativeKernel.rawArcKey toRawArc
    dsimp only
    have hai := a.i.isLt; have haj := a.j.isLt; have hbi := b.i.isLt; have hbj := b.j.isLt
    by_cases ha : a.i.val ≤ a.j.val <;> by_cases hb : b.i.val ≤ b.j.val <;>
      (simp only [ha, hb, ↓reduceIte] at h ⊢; simp only [Prod.mk.injEq, Fin.ext_iff] at h; omega)

private theorem rawArcKey_lt (a : Lower.NativeKernel.RawArc) :
    Lower.NativeKernel.rawArcKey a < 7396 := by
  unfold Lower.NativeKernel.rawArcKey
  have hi := a.i.isLt; have hj := a.j.isLt
  split <;> omega

private theorem rawArcSign_eq (a : Arc) :
    Lower.NativeKernel.rawArcSign (toRawArc a) = signed a := rfl

private theorem accumArcs_size (l : List Lower.NativeKernel.RawArc) (mult : Int) (acc : Array Int) :
    (Lower.NativeKernel.accumArcs l mult acc).size = acc.size := by
  induction l generalizing acc with
  | nil => rfl
  | cons a rest ih =>
    unfold Lower.NativeKernel.accumArcs
    dsimp only
    split
    · rw [ih, Array.size_set]
    · exact ih acc

private theorem accumArcs_getD (l : List Arc) (mult : Int) (acc : Array Int)
    (hsz : acc.size = 7396) (e : Arc) :
    (Lower.NativeKernel.accumArcs (l.map toRawArc) mult acc).getD
        (Lower.NativeKernel.rawArcKey (toRawArc e)) 0 =
      acc.getD (Lower.NativeKernel.rawArcKey (toRawArc e)) 0 + mult * coefficient l (key e) := by
  induction l generalizing acc with
  | nil => simp [Lower.NativeKernel.accumArcs, coefficient]
  | cons a rest ih =>
    simp only [List.map_cons, Lower.NativeKernel.accumArcs]
    have hlt : Lower.NativeKernel.rawArcKey (toRawArc a) < acc.size := by
      rw [hsz]; exact rawArcKey_lt _
    simp only [hlt, ↓reduceDIte]
    rw [ih _ (by simpa using hsz)]
    have hget : (acc.set (Lower.NativeKernel.rawArcKey (toRawArc a))
        (acc[Lower.NativeKernel.rawArcKey (toRawArc a)] +
          mult * Lower.NativeKernel.rawArcSign (toRawArc a))).getD
        (Lower.NativeKernel.rawArcKey (toRawArc e)) 0 =
      if Lower.NativeKernel.rawArcKey (toRawArc a) = Lower.NativeKernel.rawArcKey (toRawArc e) then
        acc.getD (Lower.NativeKernel.rawArcKey (toRawArc e)) 0 + mult * signed a
      else acc.getD (Lower.NativeKernel.rawArcKey (toRawArc e)) 0 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_set]
      split
      · rename_i heq
        have hlt_e : Lower.NativeKernel.rawArcKey (toRawArc e) < acc.size := heq ▸ hlt
        simp [heq, Array.getD_eq_getD_getElem?, hlt_e, rawArcSign_eq]
      · rename_i hne
        simp [Array.getD_eq_getD_getElem?]
    rw [hget]
    simp only [coefficient, List.map_cons, List.sum_cons]
    by_cases h : key a = key e
    · have hk : Lower.NativeKernel.rawArcKey (toRawArc a) = Lower.NativeKernel.rawArcKey (toRawArc e) :=
        (rawArcKey_eq_iff a e).mpr h
      simp only [h, hk, ↓reduceIte]; ring
    · have hk : Lower.NativeKernel.rawArcKey (toRawArc a) ≠ Lower.NativeKernel.rawArcKey (toRawArc e) :=
        fun eq => h ((rawArcKey_eq_iff a e).mp eq)
      simp only [h, hk, ↓reduceIte]; ring

/-- Evaluate signed edge balance in compiled pure-`Init` `NativeKernel`. -/
@[no_expose] def agreesCached (left right : List Arc) : Bool :=
  Lower.NativeKernel.portBalanceAgreesRaw (left.map toRawArc) (right.map toRawArc)

theorem agrees_eq_raw (left right : List Lower.NativeKernel.RawArc) :
    Lower.NativeKernel.portBalanceAgreesRaw left right =
      agrees (left.map DiskCovering.N28.Lower.Energy.Area.Network.fromRawArc) (right.map DiskCovering.N28.Lower.Energy.Area.Network.fromRawArc) := by
  have hmap (l : List Lower.NativeKernel.RawArc) :
      (l.map DiskCovering.N28.Lower.Energy.Area.Network.fromRawArc).map toRawArc = l := by
    induction l with
    | nil => rfl
    | cons a rest ih => simp [DiskCovering.N28.Lower.Energy.Area.Network.fromRawArc, toRawArc, ih]
  have hbase (L R : List Arc) :
      Lower.NativeKernel.portBalanceAgreesRaw (L.map toRawArc) (R.map toRawArc) = agrees L R := by
    unfold Lower.NativeKernel.portBalanceAgreesRaw agrees
    rw [← List.map_append, List.all_map]
    congr 1
    funext e
    dsimp only [Function.comp_def]
    have hsz1 : (Array.replicate 7396 (0 : Int)).size = 7396 := Array.size_replicate
    have hsz2 : (Lower.NativeKernel.accumArcs (L.map toRawArc) 1 (Array.replicate 7396 0)).size = 7396 := by
      rw [accumArcs_size, hsz1]
    rw [accumArcs_getD R (-1) _ hsz2 e, accumArcs_getD L 1 _ hsz1 e]
    have hrep : (Array.replicate 7396 (0 : Int)).getD (Lower.NativeKernel.rawArcKey (toRawArc e)) 0 = 0 := by
      simp [Array.getD_eq_getD_getElem?, rawArcKey_lt]
    rw [hrep]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    omega
  simpa only [hmap] using hbase (left.map DiskCovering.N28.Lower.Energy.Area.Network.fromRawArc) (right.map DiskCovering.N28.Lower.Energy.Area.Network.fromRawArc)

@[csimp] theorem agrees_eq_cached : agrees = agreesCached := by
  funext left right
  unfold agreesCached
  have h1 := agrees_eq_raw (left.map toRawArc) (right.map toRawArc)
  have hid (l : List Arc) : (l.map toRawArc).map DiskCovering.N28.Lower.Energy.Area.Network.fromRawArc = l := by
    induction l with
    | nil => rfl
    | cons a rest ih => simp [DiskCovering.N28.Lower.Energy.Area.Network.fromRawArc, toRawArc, ih]
  rw [hid, hid] at h1
  exact h1.symm

theorem sound (left right : List Arc) (h : agrees left right=true) (z : Site→Point) :
    area left z=area right z := by
  classical
  let eval (k : Site×Site):=cross (z k.1) (z k.2)
  have one (e : Arc) : (signed e:ℝ)*eval (key e)=(e.sign:ℝ)*cross (z e.i) (z e.j) := by
    by_cases s : e.i≤e.j
    · simp [signed,key,s,eval]
    · simp only [key,signed,s,ite_false,Int.cast_neg,eval]
      dsimp [cross]; ring
  have expand (l : List Arc) :
      2*area l z=∑ k : Site×Site,(coefficient l k:ℝ)*eval k := by
    induction l with
    | nil => simp [area,coefficient]
    | cons e l ih =>
      have c (k) : coefficient (e::l) k=(if key e=k then signed e else 0)+coefficient l k := by
        simp [coefficient]
      have oneArc : (∑ k : Site×Site,((if key e=k then signed e else 0:Int):ℝ)*eval k)=
          (signed e:ℝ)*eval (key e) := by
        simp [apply_ite,ite_mul]
      simp_rw [c,Int.cast_add,add_mul,Finset.sum_add_distrib]
      rw [oneArc,one,←ih]
      simp only [area,List.map_cons,List.sum_cons]; ring
  unfold agrees at h
  have eq (k : Site×Site) : coefficient left k=coefficient right k := by
    by_cases present : ∃ e∈left++right,key e=k
    · obtain ⟨e,he,rfl⟩:=present
      exact beq_iff_eq.mp ((List.all_eq_true.mp h) e he)
    · have zero (l : List Arc) (sub : ∀ e∈l,e∈left++right) : coefficient l k=0 := by
        induction l with
        | nil => simp [coefficient]
        | cons a l ih =>
          have ne : key a≠k := fun e => present ⟨a,sub a List.mem_cons_self,e⟩
          have z:=ih (fun e he=>sub e (List.mem_cons_of_mem _ he))
          simpa [coefficient,ne] using z
      rw [zero left (fun _ he=>List.mem_append_left _ he),zero right (fun _ he=>List.mem_append_right _ he)]
  have e:=expand left
  simp_rw [eq] at e
  linarith only [e,expand right]

def polygon (l : List Site) : List Arc :=
  (List.range l.length).map fun i => ⟨l.getD i 0,l.getD ((i+1)%l.length) 0,1⟩
def triangles (x : Site) (s : List (Site×Site)) : List Arc := s.flatMap fun e =>
  [⟨e.1,e.2,1⟩,⟨e.2,x,1⟩,⟨x,e.1,1⟩]

theorem area_append (x y : List Arc) (z : Site→Point) :
    area (x++y) z=area x z+area y z := by simp [area,add_div]

theorem sum_triangles (x : Site) (s : List (Site×Site)) (z : Site→Point) :
    area (triangles x s) z=(s.map fun e => shoelace (z e.1) (z e.2) (z x)).sum := by
  induction s with
  | nil => simp [area,triangles]
  | cons e s ih =>
    change area (_++triangles x s) z=_
    rw [area_append,ih]
    simp [area,shoelace,add_assoc]

end DiskCovering.N28.Lower.B16.LowDegree.PortBalance
