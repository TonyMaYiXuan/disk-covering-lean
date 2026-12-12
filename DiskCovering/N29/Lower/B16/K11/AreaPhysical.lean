module

public import DiskCovering.N29.Lower.B16.K11.AreaChains
public import DiskCovering.N29.Lower.B16.NetFloor
public import DiskCovering.N29.Lower.B16.RingDegree

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (WholeTax)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PairLabels PhysicalDiagram Rim cycleNext onBlock positiveOwners)
open Geometry.Basic (cross vsub)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {w : S→Nat} {b : Bool} {a : S}

theorem area_ids (A : Full D Q v o) (auto : Autonomous d mark r D.labels Q)
    (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d) (stamp : Stamp w b a) (same : W.g=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw w b a)
    (Z : Placed W w b a) :
    ownerArea Z.z=(∑ e∈D.labels.2,cross (d e.1) (d e.2)/2) ∧
    ownerArea Z.z-rimArea w Z.z=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.rawNet A :=by
  let e:=addr W w b a
  have first (j : O) : Z.z (own j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (D.owner (if b then cycleNext (e j) else e j))):=by
    rw [own,Z.sites,(owner_ends W w b a j).1]
  have last (j : O) : Z.z (own (j+1))=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (D.owner (if b then e j else cycleNext (e j)))):=by
    rw [own,Z.sites,(owner_ends W w b a j).2]
  have third (j : O) : Z.z (apex w j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (d (A.third (e j))):=by
    rw [apex,inn,Z.sites,←actual_third A auto W none w b a stamp same]
  have pr (j : O) : cross (Z.z (own j)) (Z.z (own (j+1)))=cross (d (D.owner (e j))) (d (D.owner (cycleNext (e j)))):=by
    rw [first,last];cases b <;> dsimp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,cross]; ring
  have full : ownerArea Z.z=∑ t∈D.labels.2,cross (d t.1) (d t.2)/2:=by
    rw [ownerArea,←D.listed.2.2,PairLabels,Finset.sum_image (fun _ _ _ _ eq=>D.listed.1 (congrArg Prod.fst eq))]
    simp_rw [pr]
    exact e.sum_comp (fun j=>cross (d (D.owner j)) (d (D.owner (cycleNext j)))/2)
  have so (j : O) : Geometry.Rod.orient (Z.z (own j)) (Z.z (own (j+1))) (Z.z (apex w j))=
      Geometry.Rod.orient (d (D.owner (e j))) (d (D.owner (cycleNext (e j)))) (d (A.third (e j))):=by
    rw [first,last,third];cases b <;> dsimp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,Geometry.Rod.orient,cross,vsub]; ring
  refine ⟨full,?_⟩
  rw [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.rawNet,full,rimArea];congr 1
  simp_rw [so];exact e.sum_comp (fun j=>Geometry.Rod.orient (d (D.owner j)) (d (D.owner (cycleNext j))) (d (A.third j))/2)

theorem shell_abs (Z : Placed W w b a) : |shellArea Z.z|=|DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (d∘v)| := by
  obtain ⟨t,c,perm⟩:=W.circle
  let u:=fun j=>d (v (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin t c j))
  let s:=if b then a else -a
  have ord (j : S) : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell b a j=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b j:=by
    cases b <;> simp [s,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin]; abel
  have eq : Z.z∘inn=fun j=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b (u (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b j)):=by
    funext j;change Z.z (center (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j))=_
    rw [Z.sites,sourceLabel,label_shell,lab_shell,perm,ord]
  rw [shellArea,eq,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.abs_reflect,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.abs_spin]
  exact DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.abs_spin (d∘v) t c

structure AreaWallet (w : S→Nat) (z : Node→Point) (r : ℝ) : Prop where
  central : shellArea z≤13*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2
  whole : ownerArea z≤(40*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-27/100)*r^2
  interior : (137/5)*(Root.cap:ℝ)^2-11*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2≤shellArea z
  outside : ownerArea z-shellArea z≤(51*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-27/100-137/5)*r^2
  netUpper : ownerArea z-rimArea w z≤24*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2
  net : (137/5)*(Root.cap:ℝ)^2≤ownerArea z-rimArea w z

theorem area_wallet (A : Full D Q v o) (Y : Measured A) (auto : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (stamp : Stamp w b a) (same : W.g=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw w b a) (tiles : Tiles w) (Z : Placed W w b a)
    (count : (onBlock D.labels.1 Q).card≤13) (identity : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (tax : WholeTax D) : AreaWallet w Z.z r := by
  obtain ⟨outer,total⟩:=area_ids A auto none stamp same Z
  have net : (137/5:ℝ)*(Root.cap:ℝ)^2≤ownerArea Z.z-rimArea w Z.z:=by
    rw [total]
    simpa only [DiskCovering.N29.Lower.B16.Classification.SixteenNet.target,Rat.cast_div,Rat.cast_ofNat] using DiskCovering.N29.Lower.B16.Classification.SixteenNet.original A Y M cap hb
  have whole:=outer.trans_le tax
  have cs:=(le_abs_self _).trans ((shell_abs Z).trans_le (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.original_shell_cap M count identity))
  have stripBill:=strip Z tiles
  have grows : r^2≤(Root.cap:ℝ)^2:=sq_le_sq' (by linarith [M.covering.1]) cap
  have fcount : D.labels.1.card-(positiveOwners d).card≤24:=by
    have fc:=D.incidences.face_count;have hn:=M.count_le;omega
  have countR : ((D.labels.1.card-(positiveOwners d).card:Nat):ℝ)≤24:=by exact_mod_cast fcount
  have capPos : (0:ℝ)≤(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ):=by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
  have netHi:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right countR capPos) (sq_nonneg r)
  refine ⟨cs,whole,by linarith only [net,stripBill],?_,total.trans_le (Y.ownerNet.trans netHi),net⟩
  linarith only [net,stripBill,whole,grows]
end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular
