module

public import DiskCovering.N29.Lower.B15.Bridge.WordChain

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open Geometry.Basic (cross)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior (Carriers area10 sign)
open DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore (Shell boundary)

open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=15}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hk : P.size=10} {v : Fin P.size→Fin n}

private theorem area_mirror (f : Bool) (z : Shell→Point) :
    area10 (fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z j))=sign f*area10 z := by
  have each (i : Shell) : cross (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z i)) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z (i+1)))=sign f*cross (z i) (z (i+1)) := by
    cases f <;> simp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,sign,Residual.Receiver.mirror,cross]
    ring
  simp only [area10,each,←Finset.mul_sum];ring

private theorem shell_sign (Z : Carriers D Q hb P hk) {T : Frame} {Y : Realization D hb (rows T)}
    (p : Physical Z T Y) {g : Run→ℕ} (b f : Bool) (R : Ring D Z.x g) (U : ChargePlacement (sourceFor g f) r)
    (labelsEq : ∀ j,R.label j=Y.l (labels T g b j))
    (centersEq : U.center=(fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (R.label (oldSite g f j)))))
    (aligned : ∃ c : Bool,DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v=sign c*area10 (fun j => d (boundary P hk j))) :
    area10 (fun j => U.center (inner (shell j)))=DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v ∨
      area10 (fun j => U.center (inner (shell j)))= -DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v := by
  obtain ⟨a,named⟩ := p.shellOrder
  obtain ⟨c,known⟩ := aligned
  let rev := Bool.xor b f
  let z := fun j => d (boundary P hk j)
  have effect : ∀ (b f : Bool) (j : Shell),site b (site f (shell j))=shell (if Bool.xor b f then -j else j) := by decide +kernel
  have eq : (fun j => U.center (inner (shell j)))=fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.spin rev a j)) := by
    funext j;rw [centersEq]
    simp only [oldSite,labelsEq,labels,(by decide : ∀ i : Small,slotCode (inner i)=.inl i),effect]
    exact congrArg (fun x => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d x)) (named _).1
  rw [eq,area_mirror,DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.area_order,known]
  change sign f*(sign rev*area10 z)=sign c*area10 z ∨ sign f*(sign rev*area10 z)= -(sign c*area10 z)
  cases c <;> cases f <;> cases b <;> simp [rev,sign]

theorem central_le_whole (M : CappedMinimum 29 n r d)
    (stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) :
    DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v≤DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D := by
  obtain ⟨T,pos⟩ := D.incidences.recurs.original_orientation M
  have identity := stokes T
  unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at identity
  have mass : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v=∑ f∈onBlock D.labels.1 Q,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f := by
    rw [DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central,identity,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f hf
    have m := (Finset.mem_filter.mp hf).1
    rw [DiskCovering.N29.Lower.Classification.BlockStokes.mass,dite_eq_left m,abs_of_pos (pos ⟨f,m⟩),DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left m]
  rw [mass,DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole,←DiskCovering.N29.Lower.Classification.OriginalArea.raw_stokes T d]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro f m _
  rw [DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left m]
  exact div_nonneg (pos _).le (by norm_num)

def innerArea {w : Run→ℕ} (U : ChargePlacement w r) := area10 (fun j => U.center (inner (shell j)))
def ownerArea {w : Run→ℕ} (U : ChargePlacement w r) := outerArea (fun j => U.center (outer j))

structure Wallet {w : Run→ℕ} (U : ChargePlacement w r) : Prop where
  core : innerArea U≤14*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2
  whole : ownerArea U≤(41*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-119/100)*r^2
  shell : ownerArea U-innerArea U<(41*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-119/100-8991/500)*r^2

def Joint (eligible : Id→Prop) (Z : Carriers D Q hb P hk) := ∃ (i : Id) (g : Run→ℕ) (f : Bool)
    (R : Ring D Z.x g) (U : ChargePlacement (sourceFor g f) r),sourceFor g f=originalWord i ∧
    (price i=(-1) ∨ 0≤price i ∧ price i<208) ∧ eligible i ∧ Charges U D ∧ Wallet U ∧
    U.anchor=(fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (R.hand (oldHand g f j))) ∧
    U.center=(fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (R.label (oldSite g f j))))

theorem paid_area (Z : Carriers D Q hb P hk) (sourced : Sourced Z) (ports : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.Charges D P hk)
    (M : CappedMinimum 29 n r d) (stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (budget : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.Budgets D v)
    (aligned : ∃ c : Bool,DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v=sign c*area10 (fun j => d (boundary P hk j))) :
    Joint (fun _ => True) Z := by
  obtain ⟨T,Y,L,b,p,_,R,i,f,U,lab,_,eq,cls,anc,loc⟩ := sourced
  have charges := placed Z p b f R U lab loc ports
  have edge : ownerArea U-innerArea U≤27*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by
    have rule {w : Run→ℕ} (G : ChargePlacement w r) (matchId : w=originalWord i) :
        ownerArea G-innerArea G≤27*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2 := by subst w;exact Chain.annulus i G
    exact rule U eq
  have full : ownerArea U=DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D := charges.2
  have positive : innerArea U=DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v := by
    rcases shell_sign Z p b f R U lab loc aligned with eq|neg
    · exact eq
    · change innerArea U= -DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v at neg
      rw [neg,full] at edge
      have low := budget.lower
      have total := central_le_whole M stokes
      norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap] at edge
      exfalso;nlinarith only [low,total,edge,sq_nonneg r]
  refine ⟨i,word T L,f,R,U,eq,cls,True.intro,charges,⟨?_,?_,?_⟩,anc,loc⟩
  · rw [positive];exact budget.upper
  · rw [full];exact budget.rim
  · rw [positive,full];exact budget.annulus

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census
