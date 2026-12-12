module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords
meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenChain
open Geometry.Basic (length)
open K9.LeafNineTariff K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords

def shellRows : Faces := (List.range 10).flatMap fun a=>(List.range 10).flatMap fun b=>
  (List.range 10).filterMap fun c=>if a<b ∧ a<c ∧ b≠c then some (a,b,c) else none

def oriented (t : Triangle) : List Edge:=[(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]

def mark (f : Triangle) (a b : ℕ) : ℤ:=
  (if (a,b)∈oriented f then 1 else 0)-(if (b,a)∈oriented f then 1 else 0)

def shellStep (a b : ℕ) : ℤ:=(if b=(a+1)%10 then 1 else 0)-(if a=(b+1)%10 then 1 else 0)

def demand (f g : Triangle) (a b : ℕ) : ℤ := shellStep a b-mark f a b-mark g a b

def pairs : List Edge := (List.range 10).flatMap (fun a=>(List.range 10).map (fun b=>(a,b)))
def residual (f g : Triangle) := pairs.filter (fun (a,b)=>demand f g a b=1)

def compatible (f g : Triangle) : Bool:=
  decide (f≠g ∧ f≠K9.LeafNineWords.normalize (g.1,g.2.2,g.2.1)) &&
  (oriented f).all (fun e=>decide (e∉oriented g)) &&
  pairs.all (fun e=>decide (demand f g e.1 e.2≤1))

def colors (es : List Edge) (mask : ℕ) : Faces:=
  es.zipIdx.map fun ((a,b),j)=>(a,b,if mask.testBit j then 11 else 10)

def nameSwap (v : ℕ) := if v=10 then 11 else if v=11 then 10 else v
def swapFace (t : Triangle) : Triangle:=(nameSwap t.1,nameSwap t.2.1,nameSwap t.2.2)
def normalized (raw : Faces) : Faces:=
  let p:=ordered raw
  let q:=ordered (raw.map swapFace)
  if lesser p q then p else q

def atDeep (fs : Faces) (a : ℕ) : ℤ:=(fs.map (fun t=>mark t a 10)).sum

def source (f g : Triangle) (mask u v : ℕ) : Faces:=
  [f,g]++colors (residual f g) mask++[(u,11,10),(v,10,11)]

def balanced (ds : Faces) (u v : ℕ) : Bool:=
  decide (u≠v) && (List.range 10).all (fun a=>
    decide (atDeep ds a=(if a=u then 1 else 0)-(if a=v then 1 else 0)))

private def choices (f g : Triangle) : Bool:=
  let es:=residual f g
  if compatible f g && key f<key g then
    (decide (8≤es.length)) && (if es.length=8 then (List.range 256).all fun m=>
      let ds:=colors es m
      if (ds.filter (fun t=>t.2.2==10)).length=4 then
        let up:=(List.range 10).filter (fun a=>atDeep ds a=1)
        let down:=(List.range 10).filter (fun a=>atDeep ds a=(-1))
        up.all (fun u=>down.all (fun v=>if balanced ds u v then normalized (source f g m u v)∈models else true))
      else true else true)
  else true

@[no_expose] def check := shellRows.all (fun f=>shellRows.all (choices f))
set_option maxRecDepth 50000 in
private theorem complete : check=true:=by native_decide

theorem edge_lower {f g : Triangle} (frow : f∈shellRows) (grow : g∈shellRows)
    (smaller : key f<key g) (ok : compatible f g=true) : 8≤(residual f g).length:=by
  have h:=List.all_eq_true.mp (List.all_eq_true.mp complete f frow) g grow
  simp only [choices,ok,smaller,decide_true,Bool.and_self,ite_true,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  exact h.1

/-- A two-cap signed rim with exactly eight required DSS faces and two oppositely
oriented deep-edge sectors yields one of the 220 ten-shell rows. -/
theorem model_mem {f g : Triangle} (frow : f∈shellRows) (grow : g∈shellRows)
    (smaller : key f<key g) (ok : compatible f g=true) (eight : (residual f g).length=8)
    {m : ℕ} (byte : m<256) {u v : Fin 10}
    (four : ((colors (residual f g) m).filter (fun t=>t.2.2==10)).length=4)
    (flux : balanced (colors (residual f g) m) u.val v.val=true) :
      normalized (source f g m u.val v.val)∈models:=by
  let ds:=colors (residual f g) m
  have h:=List.all_eq_true.mp (List.all_eq_true.mp complete f frow) g grow
  simp only [choices,ok,smaller,decide_true,Bool.and_self,ite_true,Bool.and_eq_true_iff,decide_eq_true_eq,eight] at h
  have hit:=List.all_eq_true.mp h.2 m (List.mem_range.mpr byte)
  rw [ite_eq_left four] at hit
  have b:=Bool.and_eq_true_iff.mp flux
  have ne : u.val≠v.val:=of_decide_eq_true b.1
  have upper : atDeep ds u.val=1:=by
    simpa only [ite_true,ite_eq_right ne,sub_zero] using
      of_decide_eq_true (List.all_eq_true.mp b.2 u.val (List.mem_range.mpr u.isLt))
  have lower : atDeep ds v.val=(-1):=by
    simpa only [ite_true,ite_eq_right ne.symm,zero_sub] using
      of_decide_eq_true (List.all_eq_true.mp b.2 v.val (List.mem_range.mpr v.isLt))
  have select:=List.all_eq_true.mp (List.all_eq_true.mp hit u.val
    (List.mem_filter.mpr ⟨List.mem_range.mpr u.isLt,decide_eq_true upper⟩)) v.val
    (List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt,decide_eq_true lower⟩)
  simpa only [flux,ite_true,decide_eq_true_eq] using select

end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenChain
