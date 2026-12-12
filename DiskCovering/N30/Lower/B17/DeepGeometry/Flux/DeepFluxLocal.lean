module

public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxRates
public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxScalar

@[expose] public section

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length_sq sqNorm vsub)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog B18.K9.Shell.Ears.NinePath.Ring B18.K9.Shell.Ears.NinePath.Ring.Ledgers DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (C : Data M.diagram.center (originalBlock M.root))
variable (hk : C.size=11) (two : (deepSites M.diagram.center).card=2) (p : Placement)
local notation "v" => coord M C hk two p
local notation "face" => original M C hk two p
local notation "D" => M.diagram

def square (i : Site) (t : Tile) :=
  if hit : v i∈(face t).val then
    (oppositeLength (⟨face t,hit⟩ : IncidentFace M.diagram.center (v i))/upperRadius)^2 else 0

theorem named_square (T : Chart M C hk two p) (t : Tile) (ht : t∈tiles p.model)
    (i j l : Site) (names : t={i,j,l}) (_ij : i≠j) (_il : i≠l) (_jl : j≠l) :
    square M C hk two p i t=dist M C hk two p j l:=by
  have labels : (face t).val={v i,v j,v l}:=by rw [T.face _ ht,names];simp
  have hit : v i∈(face t).val:=by rw [labels];simp
  let f : IncidentFace M.diagram.center (v i):=⟨face t,hit⟩
  have pair (u : Fin 2) : other f u=v j ∨ other f u=v l:=by
    have present:=other_mem f u
    change other f u∈(face t).val at present
    rw [labels] at present
    simpa only [Finset.mem_insert,Finset.mem_singleton,other_ne f u,false_or] using present
  have dz : oppositeLength f^2=sqDist (M.diagram.center (v j)) (M.diagram.center (v l)):=by
    rcases pair 0 with a|a <;> rcases pair 1 with b|b
    · exact ((other_distinct f) (a.trans b.symm)).elim
    · rw [oppositeLength,length_sq,a,b]; rfl
    · rw [oppositeLength,length_sq,a,b]; exact sqDist_swap _ _
    · exact ((other_distinct f) (a.trans b.symm)).elim
  rw [square,dite_eq_left hit,div_pow];exact congrArg (·/upperRadius^2) dz

def localValue (R : Rates) (t : Tile) : ℝ :=
  (R.area t:ℝ)*areaAt M C hk two p t+
  ∑i∈t, ((R.angle i:ℝ)*theta M C hk two p t i+(R.side i:ℝ)*square M C hk two p i t)

def value (B : Payment) := localValue M C hk two p (originalRates B)

def lengths (key : ℕ×ℕ) : ℝ := 10000*dist M C hk two p (key.1:Site) (key.2:Site)

private theorem distance_symmetric (x y : Site) : dist M C hk two p x y=dist M C hk two p y x := by
  unfold dist sqDist
  ring

private theorem distance_named (x y : Site) :
    lengths M C hk two p (pair x.val y.val)=10000*dist M C hk two p x y := by
  have cast (i : Site) : (i.val:Site)=i:=Fin.ext (by simp only [Fin.val_natCast,Nat.mod_eq_of_lt i.isLt])
  by_cases e:x.val≤y.val
  · simp only [lengths,pair,min_eq_left e,max_eq_right e,cast]
  · have f:=le_of_not_ge e
    rw [lengths,pair,min_eq_right f,max_eq_left f,cast,cast,distance_symmetric M C hk two p y x]

private theorem squaredSide (x y : Site) : B18.TwoEars.Fan.Zero.sideSq D (v x) (v y)=dist M C hk two p x y:=by
  rw [B18.TwoEars.Fan.Zero.sideSq,div_pow,length_sq]
  dsimp only [dist,sqNorm,sqDist,vsub]

theorem charge_face (T : Chart M C hk two p) (R : Rates) (f : FacePayment)
    (q : B18.K9.Shell.Ears.NinePath.Ring.Faces.Row) (checked : B18.K9.Shell.Ears.NinePath.Ring.Faces.check q=true) (ht : f.tile∈tiles p.model) (ok : coversRow R f q=true) :
    localValue M C hk two p R f.tile+foldSum f.terms (cost (lengths M C hk two p))≤
      ((ceiling R f.tile*q.fare:ℤ):ℝ)/1000000 := by
  obtain ⟨xy,xz,yz,rx,ry,rz⟩:=of_decide_eq_true ok
  let t:=f.tile
  have names : t={f.x,f.y,f.z}:=rfl
  have belong {i : Site} (hi:i∈t) : v i∈(face t).val:=by rw [T.face _ ht];exact Finset.mem_image_of_mem _ hi
  have x : f.x∈t:=by rw [names];simp
  have y : f.y∈t:=by rw [names];simp
  have z : f.z∈t:=by rw [names];simp
  have separate {i j : Site} (ie:i∈t) (je:j∈t) (ne:i≠j) : v i≠v j:=fun e=>ne (T.distinct _ ht ie je e)
  have bound:=B18.K9.Shell.Ears.NinePath.Ring.Faces.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) q checked
    (face t) (belong x) (belong y) (belong z) (separate x y xy) (separate x z xz) (separate y z yz)
  let th:=theta M C hk two p t
  let d:=dist M C hk two p
  let a:=areaAt M C hk two p t
  have row : a+rate q.wx*th f.x+rate q.wy*th f.y+rate q.wz*th f.z+
      (rate q.kx/4)*d f.y f.z+(rate q.ky/4)*d f.x f.z+(rate q.kz/4)*d f.x f.y≤(q.fare:ℝ)/1000000 := by
    simp only [squaredSide] at bound
    rw [distance_symmetric M C hk two p f.z f.y,distance_symmetric M C hk two p f.y f.x] at bound
    dsimp only [a,areaAt,th,theta,d]
    linarith only [bound]
  have anglePositive (i : Site) : 0≤th i := by
    dsimp only [th,theta,angleAt]
    split
    · exact Real.arccos_nonneg _
    · exact le_rfl
  have d0 (i j : Site) : 0≤d i j:=by
    dsimp only [d,dist,sqDist];positivity
  have a0 : 0≤a:=by dsimp only [a,areaAt,area];positivity
  let m:ℝ:=ceiling R f.tile
  have am : (R.area t:ℝ)≤m:=Int.cast_le.mpr (le_max_right 1 (R.area t))
  have m0 : 0≤m:=Int.cast_nonneg ((by decide : (0:ℤ)≤1).trans (le_max_left _ _))
  have rate_ok (i : Site) (s w k : ℤ)
      (eq : (R.angle i:ℚ)≤(ceiling R f.tile:ℚ)*(w:ℚ)/10000 ∧
        (s:ℚ)+R.side i≤(ceiling R f.tile:ℚ)*(k:ℚ)/40000) :
      (R.angle i:ℝ)≤m*rate w ∧ (s:ℝ)+(R.side i:ℝ)≤m*(rate k/4):= by
    have A : (R.angle i:ℝ)≤m*(w:ℝ)/10000:=by
      have h:=(Rat.cast_le (K:=ℝ)).mpr eq.1
      push_cast at h
      exact h
    have K : (s:ℝ)+(R.side i:ℝ)≤m*(k:ℝ)/40000:=by
      have h:=(Rat.cast_le (K:=ℝ)).mpr eq.2
      push_cast at h
      exact h
    unfold rate
    constructor <;> linarith only [A,K]
  have X:=rate_ok _ _ _ _ rx;have Y:=rate_ok _ _ _ _ ry;have Z:=rate_ok _ _ _ _ rz
  have pay:=DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxScalar.triangle a (th f.x) (th f.y) (th f.z) (d f.y f.z) (d f.x f.z) (d f.x f.y)
    (R.area t) m _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨a0,anglePositive _,anglePositive _,anglePositive _,d0 _ _,d0 _ _,d0 _ _⟩
    m0 am ⟨X.1,Y.1,Z.1,X.2,Y.2,Z.2⟩ row
  have ox:=named_square M C hk two p T t ht f.x f.y f.z names xy xz yz
  have oy:=named_square M C hk two p T t ht f.y f.x f.z (by rw [names];ext i;simp [or_left_comm]) xy.symm yz xz
  have oz:=named_square M C hk two p T t ht f.z f.x f.y (by rw [names];ext i;simp [or_comm,or_left_comm]) xz.symm yz.symm xy
  change localValue M C hk two p R t+_≤_
  unfold localValue
  rw [show (∑i∈t,_)=(∑i∈({f.x,f.y,f.z}:Tile),_) from rfl,
    Finset.sum_insert (by simp [xy,xz]),Finset.sum_pair yz,ox,oy,oz]
  simp only [FacePayment.terms,foldSum,cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,distance_named,rate,Int.cast_mul]
  dsimp only [th,a,d,m,t] at pay
  linarith only [pay]

theorem local_paid (T : Chart M C hk two p) (B : Payment) (f : FacePayment)
    (ht : f.tile∈tiles p.model) (ok : admitted B f=true) :
    value M C hk two p B f.tile+foldSum f.terms (cost (lengths M C hk two p))≤
      ((major B f*(quote f).fare:ℤ):ℝ)/1000000 := by
  obtain ⟨valid,main⟩:=of_decide_eq_true ok
  exact charge_face M C hk two p T (originalRates B) f (quote f) (quote_checked f valid)
    ht (decide_eq_true main)

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
