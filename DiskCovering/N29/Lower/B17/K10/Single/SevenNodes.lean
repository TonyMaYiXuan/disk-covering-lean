module

public import DiskCovering.N29.Lower.B17.K10.Single.SevenProjection
meta import DiskCovering.N29.Lower.B17.K10.Single.SevenProjection
public import DiskCovering.N29.Lower.B17.K10.Single.ChordExit
meta import DiskCovering.N29.Lower.B17.K10.Single.ChordExit

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Adjacent Inner outside)
open Geometry.Basic (cross dot length vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open B17Unit22.SecondFrontier DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}

structure Source (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) where
  chart : DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Drawn C
  rim : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding chart.frame C
  ticket : Book
  listed : ticket∈bank
  reverse : Bool
  separate : (7/5:ℝ)<length (vsub (scaled d (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C 10)) (scaled d (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C 11)))
  zeros : ∀ i∈marked ticket.zeros,
    let j:=shellAt chart.swap reverse (9+i)
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose (j-1)=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j
  normal : ∀ i∈marked ticket.ordinary,
    Contact C (shellAt chart.swap reverse (9+i))
  circle : (177711/10000:ℝ)≤(∑ i:Slot,cross (crossing chart reverse i) (crossing chart reverse (i+1)))/2
  phases : (∀ (j:Slot) (h:Fin 5),let p:=SinglePair.Arc.bank.get h;let k:=j+((SinglePair.Arc.step h).val:Slot);
    -(p.cosine:ℝ)*dot (crossing chart reverse j) (crossing chart reverse k)-
      (p.sine:ℝ)*cross (crossing chart reverse j) (crossing chart reverse k)≤((q-2:ℚ):ℝ)^2*(p.intercept:ℝ))

theorem original (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (A:Autonomous d m r D.labels S)
    (M:CappedMinimum 29 n r d) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (inner:Inner D S) (near:Adjacent D S)
    (link:decide (∃ f∈Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.model C.key,10∈f ∧ 11∈f)=true) (one:(origins D hb).card=1) (lo:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=7) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=7) :
    Nonempty (Source C):=by
  have key:=only_sevens C.key lo hi
  obtain ⟨F⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.frame M cap near
  obtain ⟨R⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.original F C inner link
  obtain ⟨Z⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.winding C F R M cap
  obtain ⟨W,frame⟩:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.actual_with_frame C M A cap inner near F
  let Y:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C := frame.symm ▸ Z
  obtain ⟨E⟩:=ear_offset C one
  have chordLength:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.required_length C A M hn coarse cap inner one (by omega) (by omega) (by omega)
  have length' : (7/5:ℝ)<Geometry.Basic.length (vsub (scaled d (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C 10)) (scaled d (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C 11))) := by
    have seven:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.required C.key=7/5:=by rw [key];native_decide
    rw [seven] at chordLength
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chordLength
  have aligned : ∀ s b i,station s (reflected b i)=shellAt s b (9+i):=by decide
  have assemble (s:Book) (mem:s∈bank) (b:Bool)
      (zero:∀ j∈marks b s.zeros,let i:=station W.swap j;Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose (i-1)=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose i)
      (contact:∀ j∈marks b s.ordinary,Contact C (station W.swap j)) : Nonempty (Source C):=by
    refine ⟨⟨W,Y,s,mem,b,length',?_,?_,polygon W Y M coarse cap key b,arc W Y M coarse cap key b⟩⟩
    · intro i h;simpa only [aligned] using zero (reflected b i) (Finset.mem_image_of_mem _ h)
    · intro i h;simpa only [aligned] using contact (reflected b i) (Finset.mem_image_of_mem _ h)
  rcases actual_events C E W.swap with zero|ordinary
  · obtain ⟨j,_,equal⟩:=zero
    obtain ⟨s,mem,b,h⟩:=zero_event j
    obtain ⟨mark,no⟩:=of_decide_eq_true h
    apply assemble s mem b
    · intro i hi;rw [mark] at hi;obtain rfl:=Finset.mem_singleton.mp hi;exact equal
    · intro i hi
      have absent : i∉marks b s.ordinary := by simp [marks,marked,no]
      exact (absent hi).elim
  · obtain ⟨v,count,all⟩:=ordinary
    obtain ⟨s,mem,b,h⟩:=ordinary_event v count
    obtain ⟨no,_,subset⟩:=of_decide_eq_true h
    apply assemble s mem b
    · intro i hi
      have absent : i∉marks b s.zeros := by simp [marks,marked,no]
      exact (absent hi).elim
    · intro i hi;obtain ⟨single,outside⟩:=all i (subset hi)
      exact contact C E M cap _ single outside

theorem Source.unpaid {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv} (A:Source C) (v:Node→Point) :
    ∃ r∈A.ticket.lines,¬r.1.holds v:=by
  by_contra! all
  exact discharge A.ticket A.listed v all

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_sq sqNorm)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Geometry.Basic.OrthogonalPhase
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondFrontier DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv}

def Source.stations (A:Source C) := (List.finRange 10).filter (fun i=>A.ticket.ordinary.testBit i.val)
def Source.transform (A:Source C) (x:Point) := Geometry.Basic.OrthogonalPhase.reflected A.reverse (Geometry.Basic.OrthogonalPhase.reflected A.chart.direction x)
def Source.local (A:Source C) (i:Slot) := shellAt A.chart.swap A.reverse (9+i)
def Source.voronoiFace (_A:Source C) (j:Slot) :=
  ({Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose (j-1),Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j,indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.sh j)}:Finset (Fin n))
theorem Source.markedAt (A:Source C) (i:Fin A.stations.length) : A.stations.get i∈marked A.ticket.ordinary:=by
  have mem:=List.get_mem A.stations i
  change A.stations.get i∈(List.finRange 10).filter _ at mem
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(List.mem_filter.mp mem).2⟩

def Source.extra (A:Source C) (i:Fin A.stations.length) : Point×Point:=
  let s:=A.stations.get i;let j:=A.local s
  let real:=A.normal s (A.markedAt i)
  (A.transform (A.chart.frame.center ⟨A.voronoiFace j,real.1⟩),A.transform (Classical.choose real.2))

/-- The sparse slots following the ten second-circle contacts are precisely the true
SOO Voronoi points followed by the corresponding boundary switches. -/
def Source.points (A:Source C) (i:Node):Point:=
  if i.val<22 then sites A.chart A.reverse (i.val:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Node)
  else if i.val<44 then face A.chart A.reverse ((i.val-22:Nat):Slot)
  else if i.val<54 then crossing A.chart A.reverse ((i.val-44:Nat):Slot)
  else if h:i.val-54<A.stations.length then (A.extra ⟨i.val-54,h⟩).1
  else if h:i.val-54-A.stations.length<A.stations.length then (A.extra ⟨i.val-54-A.stations.length,h⟩).2
  else (0,0)

theorem Source.norm (A:Source C) (x:Point) : sqNorm (A.transform x)=sqNorm x:=by
  rw [Source.transform,←length_sq,Geometry.Basic.OrthogonalPhase.reflected_length,Geometry.Basic.OrthogonalPhase.reflected_length,length_sq]
theorem Source.distance (A:Source C) (x y:Point) : sqDist (A.transform x) (A.transform y)=sqDist x y:=by
  simp only [Source.transform,reflected_distance]

theorem Source.contacts (A:Source C) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) (i:Fin A.stations.length) :
    let j:=A.local (A.stations.get i);let f:=A.voronoiFace j;let y:=A.extra i
    (∀ t∈f,sqDist y.1 (A.transform (K11.Classification.SeventeenEleven.scaled d t))≤1 ∧
      ∀ k,sqDist y.1 (A.transform (K11.Classification.SeventeenEleven.scaled d t))≤sqDist y.1 (A.transform (K11.Classification.SeventeenEleven.scaled d k))) ∧
    sqNorm y.2=(q:ℝ)^2 ∧ ∀ k∈({Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose (j-1),Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j}:Finset (Fin n)),
      sqDist y.2 (A.transform (K11.Classification.SeventeenEleven.scaled d k))≤1 ∧
      ∀ l,sqDist y.2 (A.transform (K11.Classification.SeventeenEleven.scaled d k))≤sqDist y.2 (A.transform (K11.Classification.SeventeenEleven.scaled d l)):=by
  let j:=A.local (A.stations.get i);let f:=A.voronoiFace j
  let real:=A.normal _ (A.markedAt i)
  have paid:=Classical.choose_spec real.2
  have qeq : B17Unit22.DeepCircle.Q = (q : ℝ) := by norm_num [B17Unit22.DeepCircle.Q,q]
  have scale_eq (i : Fin n) : rho d i = K11.Classification.SeventeenEleven.scaled d i := by
    rw [rho,K11.Classification.SeventeenEleven.scaled,qeq]
  constructor
  · intro t inFace
    have tie:=A.chart.frame.nearest_paid ⟨f,real.1⟩ t inFace
    simp only [Source.extra,Source.distance]
    rw [←scale_eq]
    refine ⟨tie.2.trans (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.global_scale M cap),?_⟩
    intro k
    rw [←scale_eq]
    exact tie.1 k
  · simp only [Source.extra,Source.norm,Source.distance]
    exact paid

theorem Source.violated (A:Source C) :
    ∃ r∈A.ticket.lines,¬r.1.holds A.points:=A.unpaid A.points

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
