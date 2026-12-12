module

public import DiskCovering.N29.Lower.B17.K10.Single.ProviderWindows
meta import DiskCovering.N29.Lower.B17.K10.Single.ProviderWindows

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners switchPoint)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (far)
open Geometry.Basic (cross length vsmul)
open Geometry.Radial (length_vsmul_nonneg sqDist_swap)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource B17Unit22.SecondFrontier Geometry.Basic.OrthogonalPhase Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf
open scoped BigOperators Classical Fin.NatCast
open Fin.CommRing
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cv : covers n d r}
variable {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv}

def ownerStepCap : ℚ:=71151/1000000

theorem adjacent_cap (D:PhysicalDiagram d mark r) (hb:(positiveOwners d).card=17)
    (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) (i:Slot):
    ownerTurn D hb i≤2*Real.pi*(ownerStepCap:ℝ):=by
  let k := finCongr hb.symm i
  have shift {m : ℕ} (h : m=17) (i : Slot) :
      cycleNext (finCongr h.symm i)=finCongr h.symm (i+1) := by
    subst m;exact (by decide : ∀ i : Slot,cycleNext i=i+1) i
  have different : D.owner k≠D.owner (cycleNext k) := by
    rw [shift hb i];exact (rim17 D hb).1.ne ((by decide : ∀ i : Slot,i≠i+1) i)
  have cross' := DiskCovering.N29.Lower.Classification.B17Unit22.FanAdvance.actual_cross M D.arcs different
  rw [shift hb i] at cross'
  let o := ownerAt D hb
  let q : ℝ := B18.Classification.Eighteen.Chord.q
  have qp : 0<q := by norm_num [q,B18.Classification.Eighteen.Chord.q]
  have pos (j : Slot) : 0<length (d (o j)) := by
    have far := B15.Classification.FifteenOwner.owner_far M (i:=o j) ((rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    norm_num [Root.cap] at cap
    linarith only [far,cap]
  have sc : cross (scaled d (o i)) (scaled d (o (i+1)))=q^2*cross (d (o i)) (d (o (i+1))) := by
    dsimp [scaled,q,cross,vsmul];ring
  let z := switchPoint D.turns k
  obtain ⟨unit,tie,leg⟩ := D.arcs.closed_arcs.switch_incidence M.covering k
  rw [shift hb i] at tie
  have one : length z=1 := by simp [z,length,unit]
  have small : r<length z := by rw [one];exact cap.trans_lt (by norm_num [Root.cap])
  have a : sqDist (d (o i)) z≤r^2 := by rw [sqDist_swap];exact leg
  have b : sqDist (d (o (i+1))) z≤r^2 := by rw [sqDist_swap];exact tie ▸ leg
  have h := Geometry.Rod.AngularWitness.common_witness_angle M.covering.1 small a b
  rw [one,div_one] at h
  have enc:=DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound (by native_decide :
    DiskCovering.Exact.Interval.RationalTrig50.checkSinPi ownerStepCap ⟨2216706/10000000,2216708/10000000⟩=true)
  have left:r≤Real.sin (Real.pi*(ownerStepCap:ℝ)):=by
    have fee:=enc.1;norm_num [Root.cap] at cap;norm_num at fee;linarith only [cap,fee]
  have u : -1≤r:=by linarith only [M.covering.1]
  have v : r≤1:=cap.trans (by norm_num [Root.cap])
  have bounds : Real.pi*(ownerStepCap:ℝ)∈Set.Icc (-(Real.pi/2)) (Real.pi/2):=by
    norm_num [ownerStepCap];constructor <;> linarith only [Real.pi_pos]
  have lim := (Real.arcsin_le_iff_le_sin ⟨u,v⟩ bounds).mpr left
  change Geometry.Basic.VectorAngle.angle (vsmul q (d (o i))) (vsmul q (d (o (i+1))))≤_
  rw [Geometry.Wheel.RelativeLiftAngle.angle_smul qp qp (pos i) (pos (i+1))]
  linarith only [h,lim]

private theorem angle_path {P:Nat→Point} {k:Nat} (small:k≤4) (pos:∀ i,0<length (P i))
    (edges:∀ i,0≤Geometry.Basic.SignedAngle.value (P i) (P (i+1)) ∧ Geometry.Basic.SignedAngle.value (P i) (P (i+1))≤2*Real.pi*(ownerStepCap:ℝ)):
    Geometry.Basic.VectorAngle.angle (P 0) (P k)/(2*Real.pi)≤(k:ℝ)*(ownerStepCap:ℝ):=by
  let L:=Geometry.Basic.PrincipalAngleLift.actual (n:=k) P (fun i _=>pos i)
  let a:=∑ i∈Finset.range k,Geometry.Basic.SignedAngle.value (P i) (P (i+1))
  have lo:0≤a:=Finset.sum_nonneg (fun i _=>(edges i).1)
  have hi:a≤(k:ℝ)*(2*Real.pi*(ownerStepCap:ℝ)):=by
    have h:=Finset.sum_le_sum (s:=Finset.range k) (fun i _=>(edges i).2)
    simpa [a,nsmul_eq_mul] using h
  have phases:2*Real.pi*L.angle k-2*Real.pi*L.angle 0=a:=by
    have h:=L.total;unfold Geometry.Basic.PrincipalAngleLift.«prefix» Geometry.Basic.SignedAngle.turn at h
    rw [←Finset.sum_div] at h
    have eq:=(eq_div_iff (by positivity : 2*Real.pi≠0)).mp h;linarith only [eq]
  have lim:a<Real.pi:=by
    have k4:(k:ℝ)≤4:=by exact_mod_cast small
    have mx:=mul_le_mul_of_nonneg_right k4 (by norm_num [ownerStepCap]; positivity : 0≤2*Real.pi*(ownerStepCap:ℝ))
    norm_num [ownerStepCap] at mx hi;linarith only [hi,mx,Real.pi_pos]
  have val:=Geometry.Basic.SignedAngle.value_of_polar_lifts (pos 0) (pos k) (L.polar 0 (Nat.zero_le _)) (L.polar k le_rfl)
    (show 2*Real.pi*L.angle k-2*Real.pi*L.angle 0∈Set.Ioo (-Real.pi) Real.pi by
      rw [phases];exact ⟨(neg_lt_zero.mpr Real.pi_pos).trans_le lo,lim⟩)
  rw [←Geometry.Basic.SignedAngle.abs_value,val,phases,abs_of_nonneg lo]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hi]

private theorem span_cap (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=17) (a : Fin 17) (k : Nat) (small : k≤4) :
    Geometry.Basic.VectorAngle.angle (rho d (ownerAt D hb a)) (rho d (ownerAt D hb (a+(k:Fin 17))))/(2*Real.pi)≤(k:ℝ)*(ownerStepCap:ℝ) := by
  let P:=fun i : Nat=>scaled d (ownerAt D hb (a+(i:Fin 17)))
  have pos (i) : 0<length (P i):=by
    let o:=ownerAt D hb (a+(i:Fin 17))
    have q : (B18.Classification.Eighteen.Chord.q:ℝ)*r≤1:=(mul_le_mul_of_nonneg_left cap (by norm_num [B18.Classification.Eighteen.Chord.q])).trans (by norm_num [B18.Classification.Eighteen.Chord.q,Root.cap])
    have lb:=(DiskCovering.N29.Lower.Classification.EightPrice.owner_domain_at (by norm_num [B18.Classification.Eighteen.Chord.q]) M q
      (show o∈positiveOwners d from (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).1
    change 0<length (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) (d o))
    rw [length_vsmul_nonneg _ _ (by norm_num [B18.Classification.Eighteen.Chord.q])]
    norm_num [B18.Classification.Eighteen.Chord.q,DiskCovering.N29.Lower.Classification.EightPrice.radialAt] at lb ⊢;linarith
  have edge (i): 0≤Geometry.Basic.SignedAngle.value (P i) (P (i+1)) ∧ Geometry.Basic.SignedAngle.value (P i) (P (i+1))≤2*Real.pi*(ownerStepCap:ℝ):=by
    let v:=a+(i:Fin 17)
    have h:=DiskCovering.N29.Lower.B17.Classification.SeventeenFourChord.step D hb M cap v
    have nxt : (a+((i+1:Nat):Fin 17))=v+1:=by simp [v,add_assoc]
    have ne : nextOwner v=v+1:=(by decide : ∀ j : Fin 17,nextOwner j=j+1) v
    dsimp only [P];rw [nxt]
    unfold Geometry.Basic.SignedAngle.value;rw [ite_eq_left h.1]
    refine ⟨(Geometry.Basic.VectorAngle.angle_mem_Icc ..).1,?_⟩
    simpa only [ownerTurn,ne] using adjacent_cap D hb M cap v
  have h:=angle_path small pos edge
  have qeq : B17Unit22.DeepCircle.Q = (B18.Classification.Eighteen.Chord.q : ℝ) := by
    norm_num [B17Unit22.DeepCircle.Q,B18.Classification.Eighteen.Chord.q]
  simpa only [P,Nat.cast_zero,add_zero,rho,scaled,qeq] using h

theorem width_cap (A : Drawn C) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : EarOffset (origins D hb) C.frame C.cumulative) (short : ∀ j,paidRun C.cumulative j≤3) :
    ∀ j : Slot10,ownerGap A j≤(width C.cumulative C.pose (j+1):ℝ)*(ownerStepCap:ℝ) := by
  let V:=C.cumulative;let p:=C.pose;let rev:=backwards V.flip p
  let id:=fun j : Slot10=>(cut V p (j.val+1):Fin 17)
  let g:=width V p
  have endAt (i : Slot10) : id (i+1)=id i+(g (i+1):Fin 17):=by
    by_cases end' : i=9
    · subst i;change (cut V p 1:Fin 17)=(cut V p 10:Fin 17)+(g 0:Fin 17)
      rw [DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.raw_turn C E]
      simp [cut,g]
    · have nx:= (by decide : ∀ i : Slot10,i≠9→(i+1).val=i.val+1) i end'
      dsimp only [id];rw [step V p (i+1).val,Nat.cast_add,nx]
      simp [g]
  have width4 (j : Slot10) : g j≤4:=by
    change Central.Classification.SeventeenCentral.Annular.run V (sector V p j)≤4
    rw [E.gaps];split <;> have:=short (sector V p j) <;> omega
  let X:=fun j : Slot10=>rho d (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C p j)
  have xs (j) : X j=rho d (ownerAt D hb (place V p (id j))):=by
    dsimp [X,Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner,id];rw [owner_at_pose]
  obtain ⟨sites,_,_⟩:=owner_incidence A M coarse cap
  have positive:=edge_bill A M coarse cap E short
  intro j
  rw [←abs_of_nonneg (positive.1 j).1]
  change |Geometry.Basic.SignedAngle.turn _ _|≤_
  rw [Geometry.Basic.SignedAngle.abs_turn,show owners A j=reflected A.direction (X j) from sites j,
      show owners A (j+1)=reflected A.direction (X (j+1)) from sites (j+1)]
  have ang (u v:Point):Geometry.Basic.VectorAngle.angle (reflected A.direction u) (reflected A.direction v)=Geometry.Basic.VectorAngle.angle u v:=by
    cases A.direction <;> simp [reflected,reflect_angle]
  rw [ang,xs,xs,endAt]
  cases b:rev with
  | false=>
    have h:=span_cap D M cap hb (place V p (id j)) (g (j+1)) (width4 _)
    simpa [place,rev,show backwards V.flip p=false from b,add_assoc] using h
  | true=>
    let a:=place V p (id j+(g (j+1):Fin 17))
    have h:=span_cap D M cap hb a (g (j+1)) (width4 _)
    have same:a+(g (j+1):Fin 17)=place V p (id j):=by
      dsimp [a,place];simp only [show backwards V.flip p=true from b,ite_true];abel
    rw [same,Geometry.Basic.VectorAngle.angle_symm] at h
    exact h

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
