module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGate
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansPortBank
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoutes
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFanEdgesGate
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansPortBank
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoutes

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (far)
open Geometry.Basic (length length_nonneg)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide Exact.Interval
open DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanProduct Fan.B17Unit22.FanCoarse Fan.B17Unit22.FanSample Fan.B17Unit22.FanPort
open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter
open scoped BigOperators Classical
abbrev Bin:=Port.Bin
def coarseBox (a:Radial):Bounds:=⟨rimEdge (4*a.val),rimEdge (4*(a.val+1))⟩
def options (i:Bin):List Radial:=(List.finRange 128).filter (fun a=>
    decide ((coarseBox a).lo≤(Port.owner i).hi ∧ (Port.owner i).lo≤(coarseBox a).hi))
def edgePrice (b:Bool) (i j:Bin):ℤ:=((options i).flatMap (fun a=>(options j).map (fun c=>10*DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFanEdges.fees b a c))).foldr min 0
def endpoint (i j:Bin):ℤ:=meet (fun s:Fin 256=>-(((Port.recorded s i >>> 35:Nat):ℤ)+((Port.recorded s j >>> 35:Nat):ℤ)))
def pricedEdge (b:Bool):Matrix 63:=Vector.ofFn (fun i=>Vector.ofFn (fun j=>edgePrice b i j))
def portFare:Matrix 63:=Vector.ofFn (fun i=>Vector.ofFn (fun j=>endpoint i j))

private theorem fold_le (xs:List ℤ) (x:ℤ) (h:x∈xs):xs.foldr min 0≤x:=by
  induction xs with
  | nil=>simp at h
  | cons y ys ih=>
    rcases List.mem_cons.mp h with eq|hit
    · subst x;exact min_le_left .. 
    · exact (min_le_right ..).trans (ih hit)

theorem price_le (b:Bool) (i j:Bin) {a c:Radial} (x:a∈options i) (y:c∈options j):
    edgePrice b i j≤10*DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFanEdges.fees b a c:=
  fold_le _ _ (List.mem_flatMap.mpr ⟨a,x,List.mem_map.mpr ⟨c,y,rfl⟩⟩)

theorem buffers : ∀ i:Fine,(coarseBox (parent i)).lo≤(rimCell i).lo ∧ (rimCell i).hi≤(coarseBox (parent i)).hi:=by native_decide
theorem overlap {x:ℝ} {i:Bin} {a:Fine} (s:Contains (Port.owner i) x) (u:Contains (rimCell a) x):
    parent a∈options i:=by
  apply List.mem_filter.mpr;refine ⟨List.mem_finRange _,decide_eq_true ?_⟩
  have aa:(coarseBox (parent a)).lo≤(Port.owner i).hi:=by
    exact_mod_cast (show ((coarseBox (parent a)).lo:ℝ)≤((Port.owner i).hi:ℝ) from
      (show ((coarseBox (parent a)).lo:ℝ)≤((rimCell a).lo:ℝ) by exact_mod_cast (buffers a).1).trans (u.1.trans s.2))
  have bb:(Port.owner i).lo≤(coarseBox (parent a)).hi:=by
    exact_mod_cast (s.1.trans (u.2.trans (by exact_mod_cast (buffers a).2 : ((rimCell a).hi:ℝ)≤((coarseBox (parent a)).hi:ℝ))))
  exact ⟨aa,bb⟩

noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
def realRadius (D:PhysicalDiagram d m r) (hb:(positiveOwners d).card=17) (i:Owner):ℝ:=length (scaled d (ownerAt D hb i))

theorem placement (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)):
    ∃ x:Owner→Bin,∀i,Contains (Port.owner (x i)) (realRadius D hb i):=by
  have bounds:=DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap
  have placed (i:Owner):∃ j:Bin,Contains (Port.owner j) (realRadius D hb i):=by
    have v:=bounds i
    have low : (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.ownerRange.lo:ℝ)=2809/800 := by
      change ((B18.Classification.Eighteen.Chord.q-1:ℚ):ℝ)=_
      norm_num [B18.Classification.Eighteen.Chord.q]
    have high : (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.ownerRange.hi:ℝ)=441631/100000 := by
      change (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.far:ℝ)=_
      norm_num [DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.far]
    obtain ⟨j,l,h⟩:=Fan.B17Unit22.FanProduct.bin (fun k=>(ownerGrid 64 k:ℝ)) (realRadius D hb i) (n:=63)
      (by norm_num [ownerGrid,grid,unit]; exact low ▸ v.1)
      (by norm_num [ownerGrid,grid,unit]; exact high ▸ v.2)
    exact ⟨j,l,h⟩
  choose x f using placed;exact ⟨x,f⟩

theorem actual_edge (M:CappedMinimum 29 n r d) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (E:K11.Classification.SeventeenEleven.Ear.Many.Packet D hb)
    (T:Orientation D.labels) (pos:∀f,0<tripleArea d (T.val f))
    (x:Owner→Bin) (fits:∀i,Contains (Port.owner (x i)) (realRadius D hb i))
    (i:Owner) (live:i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)):
    let j:=K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i
    (edgePrice (decide (i∈origins D hb)) (x i) (x j):ℝ)≤(unit:ℝ)*net E T i:=by
  let j:=K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i
  let b:=decide (i∈origins D hb)
  obtain ⟨a,la⟩:=fine_cover (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap i)
  obtain ⟨c,lc⟩:=fine_cover (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap j)
  have budget:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleWeighted.edge DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFanEdges.scheme E M coarse cap T pos i live la lc (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFanEdges.on_edges b a c)
  have allow: (edgePrice b (x i) (x j):ℝ)≤10*(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFanEdges.fees b (parent a) (parent c):ℝ):=by
    exact_mod_cast price_le b (x i) (x j) (overlap (fits i) la) (overlap (fits j) lc)
  dsimp only [DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFanEdges.scheme,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFanEdges.rate,Fan.B17Unit22.FanLedger.eta,trunc,den] at budget
  unfold net;norm_num [unit,trunc,den] at budget ⊢
  linarith only [budget,allow]

theorem original_shell (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Chart D S hb cv) (M:CappedMinimum 29 n r d) (coarse:10/49≤r)
    (cap:r≤(Root.cap:ℝ)) (T:Orientation D.labels) (pos:∀f,0<tripleArea d (T.val f))
    (x:Owner→Bin) (fits:∀i,Contains (Port.owner (x i)) (realRadius D hb i))
    (z:Fin n) (used:∃ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),C.ears.w i=z) :
    ∃ G:Owner→ℝ,∃ s:Fin 256,∀ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),C.ears.w i=z→
      let j:=K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i
      net C.ears T i=G j-G i ∧ (unit:ℝ)*|G i|≤((Port.recorded s (x i) >>> 35:Nat):ℝ) ∧
        (unit:ℝ)*|G j|≤((Port.recorded s (x j) >>> 35:Nat):ℝ):=by
  obtain ⟨sl,sh,G,ports⟩:=fixed_shell_domain M coarse cap C T pos z used
  let h:=length (scaled d z)
  obtain ⟨s,ls,rs⟩:=Fan.B17Unit22.FanProduct.bin (fun k=>(shellGrid 256 k:ℝ)) h (n:=255)
    (by norm_num [shellGrid,grid,unit,h] at sl ⊢; exact sl)
    (sh.trans (by norm_num [shellGrid,grid,unit]))
  refine ⟨G,s,?_⟩
  intro i live same
  let j:=K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i
  obtain ⟨eq,lp,rp⟩:=ports i live same
  have bound (k:Owner) (p:Fan.B17Unit22.FanOuter.EndpointDomain h (realRadius D hb k) (G k)):
      (unit:ℝ)*|G k|≤((Port.recorded s (x k) >>> 35:Nat):ℝ):=
    Port.sound _ _ _ (Port.actual_bill s (x k)) sh (length_nonneg _) (length_nonneg _) ⟨ls,rs⟩ (fits k) p
  exact ⟨(net_debit C.ears T i).trans eq,bound i lp,bound j rp⟩

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans
