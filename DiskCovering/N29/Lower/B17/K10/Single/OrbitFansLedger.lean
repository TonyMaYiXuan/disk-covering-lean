module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansCentralBank
public import DiskCovering.N29.Lower.B17.K10.Single.WeightedPhysical

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner inner innerRows)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter Zero.Classification.SeventeenTen.FanLength.ZeroSource
open scoped BigOperators Classical

def roof (t:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.Ticket):ℚ:=
  let v:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t false+DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t true
  (∑ j,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.tc t j)+2*v*(if 0≤v then Exact.Interval.ScalarTrigInterval.piBounds.hi else Exact.Interval.ScalarTrigInterval.piBounds.lo)
def find (k:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.Cell):=tickets.find? (fun t=>decide (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.tk t=k ∧ DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.rate t=0))

noncomputable section
theorem turn_roof (t:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.Ticket) : 2*Real.pi*((DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t false:ℝ)+(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t true:ℝ))≤
      ((2*(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t false+DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t true)*(if 0≤DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t false+DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t true
        then Exact.Interval.ScalarTrigInterval.piBounds.hi else Exact.Interval.ScalarTrigInterval.piBounds.lo):ℚ):ℝ):=by
    split_ifs with h
    · push_cast;have p:=mul_le_mul_of_nonneg_left Exact.Interval.ScalarTrigInterval.pi_contains.2
        (show (0:ℝ)≤2*((DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t false:ℝ)+(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t true:ℝ)) by exact_mod_cast (by linarith : 0≤2*(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t false+DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t true)))
      linarith only [p]
    · push_cast;have p:=mul_le_mul_of_nonpos_left Exact.Interval.ScalarTrigInterval.pi_contains.1
        (show 2*((DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t false:ℝ)+(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t true:ℝ))≤0 by exact_mod_cast (by linarith : 2*(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t false+DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.td t true)≤0))
      linarith only [p]

variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
theorem original (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S)
    (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (inner:Inner D S) (T:Orientation D.labels)
    (pos:∀f,0<tripleArea d (T.val f)) (lo:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=6) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=6 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=7):
    ∃ t,find C.key=some t ∧ (∑ f∈innerRows D,area T d f)-(9/20:ℝ)*(∑ f∈innerRows D,ownerAngle d f)≤(roof t:ℝ):=by
  have listed:=coverage C.key lo hi
  have live:(find C.key).isSome:=by
    simpa [find,List.isSome_find?] using listed
  obtain ⟨t,found⟩:=Option.isSome_iff_exists.mp live
  have mem:=List.mem_of_find?_eq_some found
  let pred : DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.Ticket → Bool := fun t => decide (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.tk t=C.key ∧ DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.rate t=0)
  have row : pred t = true := List.find?_some (p:=pred) found
  obtain ⟨key,rate⟩ := of_decide_eq_true
    (show decide (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.tk t=C.key ∧ DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.rate t=0)=true from row)
  let k:SingleChord.Physical.FeeModel:=⟨t,List.all_eq_true.mp genuine t mem⟩
  have bill:=SingleChord.Physical.invoice_sum C A M hn coarse cap inner k key T pos
  have sum:=turn_roof t
  refine ⟨t,found,?_⟩
  simp only [k,SingleChord.Physical.ceiling,SingleChord.Physical.deep,rate,Rat.cast_zero,zero_mul,add_zero] at bill
  exact bill.trans (by simpa only [roof,Rat.cast_sum,Rat.cast_add] using add_le_add (le_refl (∑ j,(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleChord.tc t j:ℝ))) sum)
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner inner innerRows)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter Bridge.Classification.SeventeenBridgeCorner Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf Zero.Classification.SeventeenTen.FanLength.ZeroSource
open scoped Classical BigOperators
noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}

/-- Each charge uses the clipped polygon edge and its original SOO triangle. -/
def net (E:K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (T:Orientation D.labels) (i:Slot):ℝ:=
  let o:=ownerAt D hb
  wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i)) - area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i) -
    (463/50)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i-(9/20)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (K11.Classification.SeventeenEleven.Ear.Many.face E i) (E.w i)

theorem ledger (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S)
    (P:ShellPatch (positiveOwners d) S D.labels.1) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (E:K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (T:Orientation D.labels) (pos:∀f,0<tripleArea d (T.val f)) :
    2*(971/100)*Real.pi+(∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),net E T i)≤
        (∑ f∈innerRows D,area T d f)-(9/20)*(∑ f∈innerRows D,ownerAngle d f):=by
  let s:=origins D hb
  let K:=K11.Classification.SeventeenEleven.Ear.Many.kept s
  let o:=ownerAt D hb
  let v:=fun i:Slot=>wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next s i))
  have short:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ he=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le he
  have two:=(enumerate D hb P A short).1
  have counted:=all_faces D hb E two (outer_count D hb P A short)
  have paid:(∑ i∈K,area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i))=∑ f∈row D 2,area T d f:=by
    rw [←counted,Finset.sum_image (face_injective E)]
  have flux:=graded_area D hb two T pos
  change (∑ i∈K,v i)=(∑ f∈row D 0,area T d f)+(∑ f∈row D 1,area T d f)+(∑ f∈row D 2,area T d f) at flux
  have dis:Disjoint (row D 0) (row D 1):=Finset.disjoint_left.mpr (fun f x y=>by
    have a:=(Finset.mem_filter.mp x).2;have b:=(Finset.mem_filter.mp y).2;omega)
  have partition:(∑ f∈innerRows D,area T d f)=(∑ f∈row D 0,area T d f)+(∑ f∈row D 1,area T d f):=Finset.sum_union dis
  rw [←partition] at flux
  have angle:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.transfer M A P hn coarse cap E
  have turn:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.clipped_turns D hb M
  change 2*(971/100)*Real.pi+(∑ i∈K, (v i-area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i)-
      (463/50)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i-(9/20)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (K11.Classification.SeventeenEleven.Ear.Many.face E i) (E.w i)))≤_
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,paid]
  linarith only [angle,turn,flux]

theorem actual_limit (C:DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels S)
    (P:ShellPatch (positiveOwners d) S D.labels.1) (hn:n=29) (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ))
    (inner:Inner D S) (T:Orientation D.labels) (pos:∀f,0<tripleArea d (T.val f))
    (lo:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.low C.key=6) (hi:Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=6 ∨ Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key=7):
    ∃ t,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.find C.key=some t ∧ ∀ E:K11.Classification.SeventeenEleven.Ear.Many.Packet D hb,
      2*(971/100)*Real.pi+(∑ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),net E T i)≤(DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.roof t:ℝ):=by
  obtain ⟨t,found,top⟩:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Central.original C M A hn coarse cap inner T pos lo hi
  exact ⟨t,found,fun E=>(ledger M A P hn coarse cap E T pos).trans top⟩
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans
