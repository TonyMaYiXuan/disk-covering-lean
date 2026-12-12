module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanEmbed
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroFanPrices
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroFanPrices

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanClosure
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Exact.Root.IntegerDifferenceClosure DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanEmbed DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanFrame
open Leaves.K9.LeafNineTariff Leaves.K9.LeafNineMount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Fin.NatCast
variable {k : Nat} [NeZero k]

def grid : ℤ:=1000000000
abbrev Table:=Array (Array Int)
def value (t : Table) (i j : Fin 17):=matrixGet grid t i j
def basic (S : Source):Table:=
  let micro:=closed S.edges
  closeFrom 17 grid (matrixOfFn fun i j : Fin 17=>min (1000*matrixGet DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.scale micro i j)
    (((j-i).val:ℤ)*69966142-seam i j*grid))
def cut (t : Table) (i j : Fin 17) (v : Int):Table:=
  matrixOfFn (B:=17) (fun a b=>min (value t a b) (value t a i+v+value t j b))
def priceTick (w : Window):Int:=⌊w.low*grid⌋
def work (v : List Nat) (S : Source) (t : Table) (job : Window×Axis k) : Table:=
  let w:=job.1; let a:=job.2
  let e:=pair (first v a) a.back w.h
  let current:=value t e.1 e.2+seam e.1 e.2*grid
  if spells v a w && decide ((current:ℚ)/grid≤w.high ∧ w.low≤(priceTick w:ℚ)/grid) && fits S v a w
  then cut t e.1 e.2 (priceTick w-seam e.1 e.2*grid)
  else t
def jobs (k : Nat):List (Window×Axis k):=
  DiskCovering.N30.Lower.B17.Unmarked.ZeroFanPrices.windows.flatMap fun w=>(List.finRange k).flatMap fun a=>[(w,⟨a,false⟩),(w,⟨a,true⟩)]
def table (k : Nat) [NeZero k] (S : Source) (v : List Nat) :=(jobs k).foldl (work v S) (basic S)
def possible (k : Nat) [NeZero k] (S : Source) (v : List Nat) :=
  let m:=table k S v
  (List.finRange 17).all fun i=>decide (0≤value m i i)

noncomputable section
def Bounds (x : Fin 17→ℝ) (t:Table):Prop:=∀i j,(x j-x i)*(grid:ℝ)≤(value t i j:ℝ)

private theorem pair_forward : ∀i j : Fin 17,pair i false (j-i).val=(i,j):=by decide

theorem initial (S:Source) (x : Fin 17→ℝ) (posG:∀i,0≤gaps x i) (capG:∀i,gaps x i≤(DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow.cap:ℝ))
    (base:DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroArcPrices.Bounds (closed S.edges) x) : Bounds x (basic S):=by
  let y (i : Nat):=x (i:Fin 17)*(grid:ℝ)
  have atFin (i : Fin 17):y i.val=x i*(grid:ℝ):=by have eq:(i.val:Fin 17)=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt);dsimp only [y]; rw [eq]
  have narrow (i j : Fin 17):x j-x i+(seam i j:ℝ)≤((j-i).val:ℝ)*(DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow.cap:ℝ):=by
    let h:=(j-i).val
    have inc (b : Nat) (lt:b<h):0≤lifted x i false (b+1)-lifted x i false b ∧
        lifted x i false (b+1)-lifted x i false b≤(DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow.cap:ℝ):=by
      rw [increment x i false b (by have:=(j-i).isLt;dsimp [h] at lt;omega)];exact ⟨posG _,capG _⟩
    have bound:=(span_bound (lifted x i false) inc (Nat.zero_le h) le_rfl).2
    simpa [interval,pair_forward,h] using bound
  have out:=closeFrom_sound (B:=17) grid (matrixOfFn fun i j : Fin 17=>
    min (1000*matrixGet DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.scale (closed S.edges) i j) (((j-i).val:ℤ)*69966142-seam i j*grid)) y
    (by intro i j
        rw [atFin,atFin,matrixOfFn_get];push_cast
        apply le_min
        · dsimp [grid];push_cast;linarith only [base i j]
        · have bound:=narrow i j
          norm_num only [grid,DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow.cap,Int.cast_ofNat,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] at bound ⊢
          linarith only [bound])
  intro i j;have term:=out i j
  rw [atFin,atFin] at term;dsimp only [value,basic];linarith only [term]

theorem decrease (x : Fin 17→ℝ) (t:Table) (bound:Bounds x t) (i j : Fin 17) (upper:Int)
    (less:(x j-x i)*(grid:ℝ)≤(upper:ℝ)) : Bounds x (cut t i j upper):=by
  intro a b;unfold value cut;rw [matrixOfFn_get];push_cast
  exact le_min (bound a b) (by linarith only [bound a i,less,bound j b])

variable {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=17) {S:Source} (C:Chart D hb S)

theorem step (v:List Nat) (x : Fin 17→ℝ) (pins:∀j,point D hb C (node j.val)=boundaryPoint (x j))
    (posG:∀i,0≤gaps x i) (capG:∀i,gaps x i≤(DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow.cap:ℝ)) (rad:D.rho≤(U:ℝ))
    (t:Table) (old:Bounds x t) (w:Window) (a:Axis k) (verified:DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow.check w=true) :
    Bounds x (work v S t (w,a)):=by
  unfold work;dsimp only
  split
  next received=>
    obtain ⟨firstOK,shape⟩:=Bool.and_eq_true_iff.mp received
    obtain ⟨_,pricing⟩:=Bool.and_eq_true_iff.mp firstOK
    obtain ⟨endPrice,rounded⟩:=of_decide_eq_true pricing
    let e:=pair (first v a) a.back w.h
    have hi:(value t e.1 e.2:ℝ)+(seam e.1 e.2:ℝ)*1000000000≤(w.high:ℝ)*1000000000:=by
      have h:(value t e.1 e.2:ℝ)/1000000000+(seam e.1 e.2:ℝ)≤(w.high:ℝ):=by
        have p:( ((value t e.1 e.2+seam e.1 e.2*grid:ℤ):ℚ):ℝ)/1000000000≤(w.high:ℝ):=by exact_mod_cast endPrice
        norm_num [grid] at p;linarith only [p]
      linarith only [h]
    have old':=old e.1 e.2
    change (x e.2-x e.1)*1000000000≤_ at old'
    have major:x e.2-x e.1+(seam e.1 e.2:ℝ)≤(w.high:ℝ):=by linarith only [hi,old']
    have small:=occurrence D hb C v w a verified shape rad x pins posG capG major
    have ceil:(w.low:ℝ)≤(priceTick w:ℝ)/1000000000:=by exact_mod_cast rounded
    apply decrease x t old
    dsimp only [grid];push_cast
    change x e.2-x e.1+(seam e.1 e.2:ℝ)<(w.low:ℝ) at small
    linarith only [ceil,small]
  next _=>exact old

end

noncomputable section
theorem necessary {n : Nat} (D : RadialStrictVoronoiCover n radius) (hb : D.B=17)
    {S : Source} (C : Chart D hb S) (v : List Nat) (rad : D.rho≤(U:ℝ)) : possible k S v=true:=by
  obtain ⟨x,pins,posG,capG,base⟩:=DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.physical D hb C rad
  have one : ∀job∈jobs k,DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow.check job.1=true:=by
    intro job jm
    obtain ⟨w,inBank,mem⟩:=List.mem_flatMap.mp jm
    obtain ⟨i,_,atI⟩:=List.mem_flatMap.mp mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atI
    rcases atI with rfl|rfl <;> exact List.all_eq_true.mp DiskCovering.N30.Lower.B17.Unmarked.ZeroFanPrices.verified _ inBank
  have chain (q : List (Window×Axis k)) (good : ∀r∈q,DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow.check r.1=true)
      (t : Table) (b : Bounds x t) : Bounds x (q.foldl (work v S) t):=by
    induction q generalizing t with
    | nil=>exact b
    | cons r q ih=>exact ih (fun s sm=>good s (by simp [sm])) _ (step D hb C v x pins posG capG rad t b r.1 r.2
          (good r (by simp)))
  have result:=chain (jobs k) one (basic S) (initial S x posG capG base)
  apply List.all_eq_true.mpr;intro i _;apply decide_eq_true
  have h:=result i i
  rw [sub_self,zero_mul] at h;exact_mod_cast h

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanClosure
