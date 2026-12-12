module

public import DiskCovering.N25.Lower.B16.Wheel.Sparse
public import DiskCovering.Exact.Certificate.PackedData

@[expose] public section

/-! A terminal negative cycle needs at most four priced chords. A chord
carries its actual center path and a chain of previous differences selecting
one side of the circular alternative. -/

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit
open Root (radius)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle sqNorm vsub)

open B15.K9.Exterior.NineExterior DiskCovering.N25.Lower.Classification DiskCovering.Energy.Graph.BoundaryResponse

structure Arc where
  start : Fin 16
  stop : Fin 16
  bound : Int
  deriving Inhabited

def Arc.Holds (d : Arc) (x : Fin 16→ℝ) : Prop := x d.stop-x d.start≤(d.bound:ℝ)

def get (rows : Array Arc) (i : Nat) : Arc :=
  if i<256 then
    let a : Fin 16 := ⟨(i/16)%16,by omega⟩
    let b : Fin 16 := ⟨i%16,by omega⟩
    ⟨a,b,DiskCovering.N25.Lower.B16.Wheel.Paths.base.get a b⟩
  else rows.getD (i-256) ⟨0,0,0⟩

def append (d e : Arc) : Option Arc :=
  if d.stop=e.start then some ⟨d.start,e.stop,d.bound+e.bound⟩ else none

def chain (rows : Array Arc) : List Nat → Option Arc
  | [] => none
  | i::is => is.foldlM (fun d j => append d (get rows j)) (get rows i)

def follows (h : DiskCovering.N25.Lower.B16.Wheel.Energy.Header) (stop : Fin 25) (v : Fin 25) : List (Fin 25) → Bool
  | [] => decide (v=stop)
  | a::rest => DiskCovering.N25.Lower.B16.Wheel.Energy.link h v a && follows h stop a rest

structure Cut where
  a : Fin 16
  b : Fin 16
  reverse : Bool
  left : Bool
  right : Bool
  path : List (Fin 25)
  guard : List Nat

def Cut.emit (d : Cut) (k : Fin 4) : Arc :=
  if d.reverse then ⟨d.b,d.a,DiskCovering.N25.Lower.B16.Wheel.Paths.ticks k-DiskCovering.N25.Lower.B16.Wheel.Paths.scale⟩ else ⟨d.a,d.b,DiskCovering.N25.Lower.B16.Wheel.Paths.ticks k⟩

def Cut.valid (h : DiskCovering.N25.Lower.B16.Wheel.Energy.Header) (rows : Array Arc) (d : Cut) : Option Arc := do
  let z ← chain rows d.guard
  if hk : d.path.length<4 then
    let k : Fin 4 := ⟨d.path.length,hk⟩
    let arc := d.emit k
    if follows h (DiskCovering.N25.Lower.B16.Wheel.Paths.endpoint d.b d.right) (DiskCovering.N25.Lower.B16.Wheel.Paths.endpoint d.a d.left) d.path &&
        decide (z.start=arc.start ∧ z.stop=arc.stop ∧
          (if d.reverse then DiskCovering.N25.Lower.B16.Wheel.Paths.ticks k≤ -z.bound else z.bound≤DiskCovering.N25.Lower.B16.Wheel.Paths.scale-DiskCovering.N25.Lower.B16.Wheel.Paths.ticks k))
    then return arc else none
  else none

structure Proof where
  cuts : List Cut
  loop : List Nat

def Proof.check (h : DiskCovering.N25.Lower.B16.Wheel.Energy.Header) (p : Proof) : Bool :=
  match p.cuts.foldlM (fun rows d => (d.valid h rows).map (Array.push rows)) #[] with
  | none => false
  | some rows => match chain rows p.loop with
    | none => false
    | some e => decide (e.start=e.stop ∧ e.bound<0)

private theorem lookup {x : Fin 16→ℝ} (base : DiskCovering.N25.Lower.B16.Wheel.Paths.Contains DiskCovering.N25.Lower.B16.Wheel.Paths.base x) (rows : Array Arc)
    (all : ∀ i : Fin rows.size,(rows[i]).Holds x) (j : Nat) : (get rows j).Holds x := by
  by_cases small : j<256
  · simp only [get,ite_eq_left small,Arc.Holds]
    exact base _ _
  · by_cases inside : j-256<rows.size
    · simpa [get,small,Array.getD,inside] using all ⟨j-256,inside⟩
    · simp [get,small,Array.getD,inside,Arc.Holds]

private theorem combine {x : Fin 16→ℝ} {a b c : Arc}
    (ha : a.Holds x) (hb : b.Holds x) (found : append a b=some c) : c.Holds x := by
  by_cases same : a.stop=b.start
  · have e : (⟨a.start,b.stop,a.bound+b.bound⟩:Arc)=c := by simpa only [append,ite_eq_left same,Option.some.injEq] using found
    rw [←e]
    dsimp only [Arc.Holds] at ha hb ⊢
    rw [same] at ha
    push_cast
    linarith only [ha,hb]
  · simp [append,same] at found

private theorem chain_sound {x : Fin 16→ℝ} {rows : Array Arc} (base : DiskCovering.N25.Lower.B16.Wheel.Paths.Contains DiskCovering.N25.Lower.B16.Wheel.Paths.base x)
    (all : ∀ i : Fin rows.size,(rows[i]).Holds x) (ids : List Nat) {e : Arc} (out : chain rows ids=some e) :
    e.Holds x := by
  have fold (js : List Nat) (a : Arc) (ha : a.Holds x)
      (found : js.foldlM (fun d j => append d (get rows j)) a=some e) : e.Holds x := by
    induction js generalizing a with
    | nil =>
      have eqn : a=e := by simpa using found
      simpa only [←eqn] using ha
    | cons j is ih =>
      cases t : append a (get rows j) with
      | none => simp [List.foldlM,t] at found
      | some v =>
        apply ih v (combine ha (lookup base rows all j) t)
        simpa [List.foldlM,t] using found
  cases ids with
  | nil => simp [chain] at out
  | cons j js => exact fold js _ (lookup base rows all j) out

variable {h : DiskCovering.N25.Lower.B16.Wheel.Energy.Header} {ρ : ℝ} (S : DiskCovering.N25.Lower.B16.Wheel.Energy.Placement h ρ) (positive : 0≤ρ) (below : ρ<radius)

include positive in
private theorem path_length (q v : Fin 25) (trail : List (Fin 25)) (connects : follows h q v trail=true) :
    length (vsub (S.center v) (S.center q))≤2*(trail.length:ℝ)*ρ := by
  induction trail generalizing v with
  | nil =>
    obtain rfl : v=q := of_decide_eq_true connects
    simp [length,vsub,sqNorm]
  | cons j rest ih =>
    obtain ⟨edge,path⟩ := Bool.and_eq_true_iff.mp connects
    have a := DiskCovering.N25.Lower.B16.Wheel.Energy.link_length S positive _ _ edge
    have b := ih j path
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith only [a,b,length_vsub_triangle (S.center v) (S.center j) (S.center q)]

include positive below in
private theorem chord (d : Cut) (k : Fin 4) (hk : k.val=d.path.length)
    (connects : follows h (DiskCovering.N25.Lower.B16.Wheel.Paths.endpoint d.b d.right) (DiskCovering.N25.Lower.B16.Wheel.Paths.endpoint d.a d.left) d.path=true) :
    (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*(S.turns d.b-S.turns d.a)<(DiskCovering.N25.Lower.B16.Wheel.Paths.ticks k:ℝ) ∨
      ((DiskCovering.N25.Lower.B16.Wheel.Paths.scale-DiskCovering.N25.Lower.B16.Wheel.Paths.ticks k:Int):ℝ)<(DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*(S.turns d.b-S.turns d.a) := by
  let a := circlePoint (S.turns d.a)
  let b := circlePoint (S.turns d.b)
  let u := S.center (DiskCovering.N25.Lower.B16.Wheel.Paths.endpoint d.a d.left)
  let v := S.center (DiskCovering.N25.Lower.B16.Wheel.Paths.endpoint d.b d.right)
  have first : length (vsub a u)≤ρ := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le positive (DiskCovering.N25.Lower.B16.Wheel.Energy.end_rod S d.a d.left)
  have last : length (vsub b v)≤ρ := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le positive (DiskCovering.N25.Lower.B16.Wheel.Energy.end_rod S d.b d.right)
  have mid : length (vsub u v)≤2*(k.val:ℝ)*ρ := by
    rw [hk]
    exact path_length S positive _ _ _ connects
  have left := length_vsub_triangle a u b
  have right := length_vsub_triangle u v b
  rw [length_vsub_swap v b] at right
  have near : length (vsub a b)≤2*((k.val+1:Nat):ℝ)*ρ := by push_cast; nlinarith only [first,mid,last,left,right]
  have pos : (0:ℝ)<DiskCovering.N25.Lower.B16.Wheel.Paths.scale := by norm_num [DiskCovering.N25.Lower.B16.Wheel.Paths.scale,B15.K9.Exterior.NineExterior.WindowReplay.scale]
  rw [Int.cast_sub,B15.K9.Exterior.NineExterior.WindowReplay.ticks_eq]
  rcases DiskCovering.N25.Lower.B16.Wheel.Energy.angle_of_chord S positive below d.a d.b k near with l|r
  · exact Or.inl (mul_lt_mul_of_pos_left l pos)
  · right; nlinarith only [mul_lt_mul_of_pos_left r pos]

include positive below in
private theorem cut_sound (d : Cut) (rows : Array Arc)
    (good : ∀ i : Fin rows.size,(rows[i]).Holds (fun j => (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*S.turns j))
    (a : Arc) (ok : d.valid h rows=some a) : a.Holds (fun j => (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*S.turns j) := by
  cases guard : chain rows d.guard with
  | none => simp [Cut.valid,guard] at ok
  | some z =>
    by_cases k : d.path.length<4
    · let len : Fin 4 := ⟨d.path.length,k⟩
      let arc := d.emit len
      let allowed := follows h (DiskCovering.N25.Lower.B16.Wheel.Paths.endpoint d.b d.right) (DiskCovering.N25.Lower.B16.Wheel.Paths.endpoint d.a d.left) d.path
      let condition := z.start=arc.start ∧ z.stop=arc.stop ∧
        (if d.reverse then DiskCovering.N25.Lower.B16.Wheel.Paths.ticks len≤ -z.bound else z.bound≤DiskCovering.N25.Lower.B16.Wheel.Paths.scale-DiskCovering.N25.Lower.B16.Wheel.Paths.ticks len)
      have reduced : (if allowed && decide condition then some arc else none)=some a := by
        simpa [Cut.valid,guard,k,allowed,condition,arc,len] using ok
      have result : allowed=true ∧ condition ∧ arc=a := by
        cases test : allowed && decide condition with
        | false => simp [test] at reduced
        | true =>
          obtain ⟨along,cond⟩ := Bool.and_eq_true_iff.mp test
          exact ⟨along,of_decide_eq_true cond,by simpa only [test,ite_true,Option.some.injEq] using reduced⟩
      have old := chain_sound S.base good _ guard
      have disj := chord S positive below d len rfl result.1
      obtain ⟨_,⟨hs,ht,hz⟩,rfl⟩ := result
      cases v : d.reverse
      · simp only [arc,Cut.emit,v,Bool.false_eq_true,ite_false] at hs ht hz ⊢
        have uh : (z.bound:ℝ)≤((DiskCovering.N25.Lower.B16.Wheel.Paths.scale-DiskCovering.N25.Lower.B16.Wheel.Paths.ticks len:Int):ℝ) := by exact_mod_cast hz
        dsimp only [Arc.Holds] at old ⊢
        rw [hs,ht] at old
        rcases disj with l|r
        · nlinarith only [l]
        · nlinarith only [r,old,uh]
      · simp only [arc,Cut.emit,v,ite_true] at hs ht hz ⊢
        have uh : (DiskCovering.N25.Lower.B16.Wheel.Paths.ticks len:ℝ)≤ -(z.bound:ℝ) := by exact_mod_cast hz
        dsimp only [Arc.Holds] at old ⊢
        rw [hs,ht] at old
        rcases disj with l|r
        · nlinarith only [l,old,uh]
        · push_cast at r ⊢; nlinarith only [r]
    · simp [Cut.valid,guard,k] at ok

include S positive below in
theorem impossible (p : Proof) (accept : p.check h=true) : False := by
  let x := fun j => (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*S.turns j
  have build (ds : List Cut) (rows out : Array Arc) (good : ∀i : Fin rows.size,rows[i].Holds x)
      (eqn : ds.foldlM (fun rows d => (d.valid h rows).map (Array.push rows)) rows=some out) :
      ∀ i : Fin out.size,out[i].Holds x := by
    induction ds generalizing rows with
    | nil =>
      have eqn' : rows = out := by simpa [List.foldlM] using eqn
      subst eqn'
      exact good
    | cons d ds ih =>
      cases e : d.valid h rows with
      | none => simp [List.foldlM,e] at eqn
      | some a =>
        apply ih (rows.push a) _ (by simpa [List.foldlM,e] using eqn)
        intro i
        by_cases inside : i.val<rows.size
        · simpa [Array.getElem_push,inside] using good ⟨i.val,inside⟩
        · have atEnd : i.val=rows.size := by
            have j : i.val < rows.size + 1 := by simpa [Array.size_push] using i.isLt
            omega
          simpa [Array.getElem_push,inside,atEnd] using cut_sound S positive below d rows good a e
  cases e : p.cuts.foldlM (fun rows d => (d.valid h rows).map (Array.push rows)) #[] with
  | none => simp [DiskCovering.N25.Lower.B16.Wheel.Circuit.Proof.check,e] at accept
  | some rows =>
    cases f : chain rows p.loop with
    | none => simp [DiskCovering.N25.Lower.B16.Wheel.Circuit.Proof.check,e,f] at accept
    | some c =>
      have closed : c.start=c.stop ∧ c.bound<0 := by simpa [DiskCovering.N25.Lower.B16.Wheel.Circuit.Proof.check,e,f] using accept
      have good := build p.cuts #[] rows (by intro i; exact Fin.elim0 i) e
      have bad := chain_sound S.base good _ f
      dsimp only [Arc.Holds] at bad
      rw [closed.1,sub_self] at bad
      exact (not_lt_of_ge bad (by exact_mod_cast closed.2)).elim

end DiskCovering.N25.Lower.B16.Wheel.Circuit
