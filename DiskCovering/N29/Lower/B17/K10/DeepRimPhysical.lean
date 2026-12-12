module

public import DiskCovering.N29.Lower.B17.K10.DeepRimGeometry
public import DiskCovering.N29.Lower.B17.Bridge.FaceMap

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim cycleNext positiveOwners switchPoint tripleArea)
open Geometry.Basic (cross length length_nonneg vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg)
open Energy.SupportCapacity.SupportCapacityGeometry Geometry.Basic.VectorAngle DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf
open K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}

theorem handover (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (i : Slot) :
    ∃ w,length w=(B18.Classification.Eighteen.Chord.q:ℝ) ∧ sqDist w (scaled d (ownerAt D hb i))≤1 ∧ sqDist w (scaled d (ownerAt D hb (tip i)))≤1 := by
  let j:=finCongr hb.symm i
  have shift {b : ℕ} (h : b=17) (s : Slot) : cycleNext (finCongr h.symm s)=finCongr h.symm (tip s) := by
    subst b;exact (show ∀ i : Slot,cycleNext i=tip i by decide) s
  obtain ⟨sq,tie,leg⟩:=D.arcs.closed_arcs.switch_incidence M.covering j
  rw [shift hb i] at tie
  let u:=switchPoint D.turns j
  let w:=vsmul (B18.Classification.Eighteen.Chord.q:ℝ) u
  refine ⟨w,?_,K11.Classification.SeventeenEleven.Domain.small M cap leg,K11.Classification.SeventeenEleven.Domain.small M cap (tie ▸ leg)⟩
  rw [show length w=(B18.Classification.Eighteen.Chord.q:ℝ)*length u from length_vsmul_nonneg _ _ (by norm_num [B18.Classification.Eighteen.Chord.q])]
  simp [u,length,sq]

theorem original_edge (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (i : Slot) (live : i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) :
    let s:=origins D hb
    let o:=ownerAt D hb
    ∃ h m x, Edge (decide (i∈s)) h m x (area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i)) ∧
      Real.arctan x=K11.Classification.SeventeenEleven.Ear.Many.advance D hb i ∧ (m^2-h^2)*x/2=Bridge.Classification.SeventeenBridgeCorner.wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next s i)) := by
  let s:=origins D hb;let o:=ownerAt D hb;let Z:=fun i : Slot=>scaled d (o i)
  let v:=K11.Classification.SeventeenEleven.Ear.Many.next s i;let f:=K11.Classification.SeventeenEleven.Ear.Many.face E i;let g:=K11.Classification.SeventeenEleven.Ear.Many.advance D hb i
  have data:=owner_radii D hb M coarse cap
  have radi (i : Slot) : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1≤length (Z i) := by
    simpa [Z,o,ownerRange,B18.Classification.Eighteen.Chord.q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q] using (data i).1
  have large (i : Slot) : 1<length (Z i) := by linarith only [radius_large data i]
  have genu : ({E.w i,o i,o v}:Finset (Fin n))∈D.labels.1 := by simpa [o,v,s,K11.Classification.SeventeenEleven.Ear.Many.ends] using E.actual i live
  have face : f={E.w i,o i,o v} := by simp [f,K11.Classification.SeventeenEleven.Ear.Many.face,o,v,s,K11.Classification.SeventeenEleven.Ear.Many.ends]
  have diff : i≠v := by by_cases k : i∈s <;> simp only [v,K11.Classification.SeventeenEleven.Ear.Many.next,k,ite_true,ite_false] <;>
    first | exact (by decide : ∀ i : Slot,i≠tip i) i | exact (by decide : ∀ i : Slot,i≠nextOwner (tip i)) i
  have own (j : Slot) : o j∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have ix (j : Slot) : E.w i≠o j := fun id=>E.non i live (id.symm ▸ own j)
  obtain ⟨R,_,r0,r1,angle,side,areaBound⟩:=DiskCovering.N29.Lower.Classification.AnnularPrice.original_apex D M cap T pos (ix i) (ix v) ((rim17 D hb).1.ne diff) genu
  let h:=edgeLength (Z i) (Z v)/2
  let θ:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d ({E.w i,o i,o v}:Finset (Fin n)) (E.w i)
  have half : h=R*Real.sin θ := by change length (vsub (p d (o i)) (p d (o v)))/2=_;linarith only [side]
  obtain ⟨h0,h1,ar⟩:=side_area r0 r1 ⟨angle.1.le,angle.2.le⟩ half areaBound
  have raw : Geometry.Basic.SignedAngle.value (Z i) (Z v)=g := by
    by_cases ear : i∈s
    · simpa [Z,o,g,v,s,K11.Classification.SeventeenEleven.Ear.Many.next,K11.Classification.SeventeenEleven.Ear.Many.advance,ear,tip,nextOwner,show i+1+1=i+2 by abel] using
        (DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars.skip data M cap ear).1
    · simpa [Z,o,g,v,s,K11.Classification.SeventeenEleven.Ear.Many.next,K11.Classification.SeventeenEleven.Ear.Many.advance,ear,tip] using (owner_step_of_large D M cap hb large i).2.1
  have gp : 0≤g := by
    dsimp [g,K11.Classification.SeventeenEleven.Ear.Many.advance];split <;> first
      | exact add_nonneg (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).1
      | rw [add_zero]
        change 0≤Geometry.Basic.VectorAngle.angle (scaled d (ownerAt D hb i)) (scaled d (ownerAt D hb (nextOwner i)))
        exact (angle_mem_Icc _ _).1
  have fangle : Geometry.Basic.VectorAngle.angle (Z i) (Z v)=g := by
    rw [←Geometry.Basic.SignedAngle.abs_value,raw,abs_of_nonneg gp]
  have cr : 0≤cross (Z i) (Z v) := by
    rw [Geometry.Basic.SignedAngle.cross_value,raw,←fangle]
    exact mul_nonneg (mul_nonneg (length_nonneg _) (length_nonneg _))
      (Real.sin_nonneg_of_nonneg_of_le_pi (angle_mem_Icc _ _).1 (angle_mem_Icc _ _).2)
  have common : decide (i∈s)=false → ∃ w,length w=(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) ∧ sqDist w (Z i)≤1 ∧ sqDist w (Z v)≤1 := by
    intro hj
    have hi : i∉s := by simpa using hj
    have foot := handover D hb M cap i
    have scale : (B18.Classification.Eighteen.Chord.q:ℝ)=(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) := by norm_num [B18.Classification.Eighteen.Chord.q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
    rw [scale] at foot
    simpa [v,K11.Classification.SeventeenEleven.Ear.Many.next,hi,Z,o] using foot
  obtain ⟨h',m,x,«local»,turn,line⟩:=coordinates (decide (i∈s)) (Z i) (Z v) (area T d f) ⟨radi i,radi v⟩ common cr h0 h1 (by simpa only [face] using ar)
  exact ⟨h',m,x,«local»,turn.trans fangle,congrArg (fun u : ℝ=>u/2) line⟩

theorem original_charge (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (e : Fin 3) (count : (origins D hb).card=e.val) (i : Slot) (live : i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) :
    let s:=origins D hb
    let o:=ownerAt D hb
    (rate.get e:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i-
      Bridge.Classification.SeventeenBridgeCorner.wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next s i))+area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i)<
      (if i∈s then jump.get e else ordinary.get e : ℚ) := by
  let s:=origins D hb
  obtain ⟨h,m,x,L,ang,net⟩:=original_edge M coarse cap E T pos i live
  have used (hj : decide (i∈s)=true) : e≠0 := by
    have yes : i∈s:=of_decide_eq_true hj
    have k := Finset.card_pos.mpr ⟨i,yes⟩
    intro id;rw [id] at count;change s.card=0 at count;omega
  have debit:=tariff e used L
  rw [ang,net] at debit
  by_cases hi : i∈s <;> simpa [s,hi] using debit

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim
