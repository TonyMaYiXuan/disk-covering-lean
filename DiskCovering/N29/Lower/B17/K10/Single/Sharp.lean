module

public import DiskCovering.N29.Lower.B17.K10.Single.SharpGate
meta import DiskCovering.N29.Lower.B17.K10.Single.SharpGate

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSharp
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (innerRows)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound
open Bridge.Classification.SeventeenBridgeCorner Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide
open Exact.Interval
open scoped Classical BigOperators

theorem potentials_nonnegative : ∀ i:Idx,0≤u i.val := by native_decide

/-- The two edges on each side of the unique jump pay the signed vertex
potentials. The other eleven ordinary edges each pay the uniform tariff. -/
theorem cycle (x:Fin 16→Idx) :
    15*ordinary+bridge≤∑ i:Fin 16,charge (decide (i=0)) (x i) (x (i+1)) := by
  let p:=fun i:Fin 16=>if i=0 then -v (x i).val else if i=1 then v (x i).val else if i=2 then u (x i).val else if i=15 then -u (x i).val else 0
  have edges (i:Fin 16) : (if i=0 then bridge else ordinary)+p i-p (i+1)≤charge (decide (i=0)) (x i) (x (i+1)):=by
    have first:=potentials_nonnegative (x i)
    fin_cases i <;> norm_num [p,charge,demand] at * <;> omega
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>edges i)
  have same : (∑ i:Fin 16,p (i+1))=∑ i,p i:=Equiv.sum_comp (Equiv.addRight (1:Fin 16)) p
  have total : (∑ i:Fin 16,if i=0 then bridge else ordinary)=15*ordinary+bridge:=by native_decide
  simpa only [Finset.sum_sub_distrib,Finset.sum_add_distrib,same,total,add_sub_cancel_right] using paid

abbrev travel:=Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.Cycle.walk
theorem tours : ∀ a:Slot,
    let s:Finset Slot:={a};let seq:=fun i:Fin 16=>travel s a i.val
    Function.Injective seq ∧ Finset.univ.image seq=K11.Classification.SeventeenEleven.Ear.Many.kept s ∧
    (∀ i:Fin 16,K11.Classification.SeventeenEleven.Ear.Many.next s (seq i)=seq (i+1)) ∧ ∀ i:Fin 16,decide (seq i∈s)=decide (i=0):=by native_decide

noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17}
theorem edge {a b : Idx} (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (i : Slot) (live : i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb))
    (lx : Contains (cell a) (length (scaled d (ownerAt D hb i))))
    (ly : Contains (cell b) (length (scaled d (ownerAt D hb (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i)))))
    :
    (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter.cost:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i+(trunc (charge (decide (i∈origins D hb)) a b):ℝ) ≤
      wedge d (ownerAt D hb i) (ownerAt D hb (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i))-area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i) := by
  let j:=decide (i∈origins D hb)
  obtain ⟨l,h,m,n,al,ah,bl,bh,lower,used⟩:=settled j a b
  let w:=demand j (caps l (h-l)) (caps m (n-m))
  have lowFee : (trunc (charge j a b):ℝ)≤(trunc w:ℝ):=by
    unfold trunc;push_cast;apply div_le_div_of_nonneg_right _ (by norm_num [den]);exact_mod_cast lower
  have ax:=contains lx al ah;have bx:=contains ly bl bh
  rcases Bool.or_eq_true_iff.mp used with common|block
  · obtain ⟨skip,budget⟩:=Bool.and_eq_true_iff.mp common
    have plain : j=false:=by simpa [j] using skip
    obtain ⟨h,m,u,data,ang,value⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.original_edge M coarse cap E T pos i live
    change DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.Edge j h m u _ at data
    rw [plain] at data
    have domain : Contains (⟨0,1⟩ : Bounds) h := by
      change ((0:ℚ):ℝ)≤h ∧ h≤((1:ℚ):ℝ)
      norm_num only [Rat.cast_zero,Rat.cast_one]
      exact ⟨data.h0,data.h1⟩
    have bound:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.chords_sound data domain 17 DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter.ordinary
    rw [ang,value] at bound
    have g:w≤ordinary:=of_decide_eq_true budget
    have cast:(trunc w:ℝ)≤-(sharp:ℝ):=by
      have cast:(w:ℝ)≤(ordinary:ℝ):=by exact_mod_cast g
      norm_num [ordinary,trunc,den,sharp] at cast ⊢;linarith only [cast]
    linarith only [bound,cast,lowFee]
  · obtain ⟨conditions,table⟩:=Bool.and_eq_true_iff.mp block
    obtain ⟨goods,pos⟩:=Bool.and_eq_true_iff.mp conditions
    obtain ⟨ag,bg⟩:=Bool.and_eq_true_iff.mp goods
    obtain ⟨ap,bp⟩:=of_decide_eq_true pos
    obtain ⟨non,_,ang,low,high,eq,capFace,turn⟩:=Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.original E M coarse cap T i live
    have upper : K11.Classification.SeventeenEleven.Ear.Many.advance D hb i≤1 := by
      obtain ⟨_,_,k,_,_,_,top⟩:=subdivision E M coarse cap i live
      have h:=(of_decide_eq_true (band_valid k)).2.2.1
      exact top.trans (by exact_mod_cast h)
    have actual := ranges_sound ag bg ap bp ax bx (j:=j)
      (fun h=>turn (by simpa [j] using h)) eq low high (l:=0) (h:=8192) (by decide) (by decide)
      ⟨by simpa [tick] using non,by simpa [tick] using upper⟩ 13 table
    have flux:=Geometry.Basic.SignedAngle.cross_value (scaled d (ownerAt D hb i)) (scaled d (ownerAt D hb (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i)))
    rw [ang] at flux
    have real : K11.Classification.SeventeenEleven.Ear.Many.face E i∈D.labels.1 := E.actual i live
    have scale : area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i)=(B18.Classification.Eighteen.Chord.q:ℝ)^2*raw T d (K11.Classification.SeventeenEleven.Ear.Many.face E i) := by
      rw [area,raw,dite_eq_left real,dite_eq_left real]
      dsimp only [tripleArea,DiskCovering.N29.Lower.Classification.OriginalArea.p]
      rw [DiskCovering.N29.Lower.Classification.OriginalArea.scaled_orient]
      change (B18.Classification.Eighteen.Chord.q:ℝ)^2*_/2=(B18.Classification.Eighteen.Chord.q:ℝ)^2*(_/2)
      ring
    rw [scale,wedge,flux]
    linarith only [actual,capFace,lowFee]

theorem lower_area (D:PhysicalDiagram d m r) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels Q)
    (P:ShellPatch (positiveOwners d) Q D.labels.1) (hb:(positiveOwners d).card=17) (hn:n=29)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (T:Orientation D.labels) (pos:∀ f,0<tripleArea d (T.val f))
    (one:(origins D hb).card=1) : (268416/10000:ℝ)<∑ f∈innerRows D,area T d f := by
  let S:=origins D hb;let K:=K11.Classification.SeventeenEleven.Ear.Many.kept S;let o:=ownerAt D hb
  let flux:=fun i:Slot=>wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next S i))
  have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ h=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le h
  have packed:=enumerate D hb P A short
  obtain ⟨E⟩:=K11.Classification.SeventeenEleven.Ear.Many.packet D hb packed.1
  have listed:=all_faces D hb E packed.1 (outer_count D hb P A short)
  have totals : (∑ i∈K,area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i))=∑ f∈row D 2,area T d f := by
    rw [←listed,Finset.sum_image (face_injective E)]
  choose cellAt fit using fun i=>cover (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap i)
  let fee:=fun i:Slot=>charge (decide (i∈S)) (cellAt i) (cellAt (K11.Classification.SeventeenEleven.Ear.Many.next S i))
  obtain ⟨a,single⟩:=Finset.card_eq_one.mp one
  let seq:=fun i:Fin 16=>travel S a i.val
  have route : Function.Injective seq ∧ Finset.univ.image seq=K ∧ (∀ i,K11.Classification.SeventeenEleven.Ear.Many.next S (seq i)=seq (i+1)) ∧ ∀ i,decide (seq i∈S)=decide (i=0):=by
    simpa only [seq,K,S,single] using tours a
  have cycleCost:=cycle (fun i=>cellAt (seq i))
  have equal (i:Fin 16):fee (seq i)=charge (decide (i=0)) (cellAt (seq i)) (cellAt (seq (i+1))):=by
    dsimp only [fee]
    rw [route.2.2.1,route.2.2.2]
  have total : 15*ordinary+bridge≤∑ i∈K,fee i:=by rw [←route.2.1,Finset.sum_image route.1.injOn];simpa only [equal] using cycleCost
  have bill : (trunc (15*ordinary+bridge):ℝ)≤∑ i∈K,(trunc (fee i):ℝ):=by
    unfold trunc
    push_cast
    rw [←Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (by norm_num [den])
    have cast : ((15*ordinary+bridge:ℤ):ℝ)≤((∑ i∈K,fee i:ℤ):ℝ) := Int.cast_le.mpr total
    push_cast at cast
    exact cast
  have each (i:Slot) (hi:i∈K) : (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter.cost:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i+(trunc (fee i):ℝ)≤flux i-area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i) :=
    edge E M coarse cap T pos i hi (fit i) (fit _)
  have paid:=Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,totals] at paid
  have winding : 2*Real.pi≤∑ i∈K,K11.Classification.SeventeenEleven.Ear.Many.advance D hb i := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.clipped_turns D hb M
  have bound:=graded_area D hb packed.1 T pos
  change (∑ i∈K,flux i)=(∑ f∈row D 0,area T d f)+(∑ f∈row D 1,area T d f)+(∑ f∈row D 2,area T d f) at bound
  have dis : Disjoint (row D 0) (row D 1) := Finset.disjoint_left.mpr (fun f l r=>by
    have a:=(Finset.mem_filter.mp l).2;have b:=(Finset.mem_filter.mp r).2;omega)
  rw [innerRows,Finset.sum_union dis]
  norm_num [DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOuter.cost,Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.SharedSide.price,trunc,den] at paid
  norm_num [ordinary,bridge,trunc,den] at bill
  linarith only [bill,winding,paid,bound,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSharp
