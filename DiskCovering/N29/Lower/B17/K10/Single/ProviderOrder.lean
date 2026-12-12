module

public import DiskCovering.N29.Lower.B17.K10.Single.OwnerArea
public import DiskCovering.N29.Lower.B17.K10.Single.SevenRuns
public import DiskCovering.N29.Lower.B17.FourChord

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross length vsmul)
open Geometry.Radial (length_vsmul_nonneg)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf B17Unit22.SecondFrontier Geometry.Basic.OrthogonalPhase
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

private theorem short_positive {P : Nat→Point} {k : Nat} (small : k≤4) (pos : ∀ i,0<length (P i))
    (edges : ∀ i,0≤Geometry.Basic.SignedAngle.value (P i) (P (i+1)) ∧ Geometry.Basic.SignedAngle.value (P i) (P (i+1))≤448/1000) :
    0≤cross (P 0) (P k) := by
  let L:=Geometry.Basic.PrincipalAngleLift.actual (n:=k) P (fun i _=>pos i)
  let a:=∑ i∈Finset.range k,Geometry.Basic.SignedAngle.value (P i) (P (i+1))
  have lo : 0≤a:=Finset.sum_nonneg (fun i _=>(edges i).1)
  have hi : a≤(k:ℝ)*(448/1000):=by
    have h:=Finset.sum_le_sum (s:=Finset.range k) (fun i _=>(edges i).2)
    simpa [a,nsmul_eq_mul] using h
  have phases : 2*Real.pi*L.angle k-2*Real.pi*L.angle 0=a:=by
    have h:=L.total
    unfold Geometry.Basic.PrincipalAngleLift.«prefix» Geometry.Basic.SignedAngle.turn at h
    rw [←Finset.sum_div] at h
    have eq:=(eq_div_iff (by positivity : 2*Real.pi≠0)).mp h
    linarith only [eq]
  have lim : a<Real.pi:=by
    have h : (k:ℝ)≤4:=by exact_mod_cast small
    linarith only [hi,h,Real.pi_gt_three]
  have val:=Geometry.Basic.SignedAngle.value_of_polar_lifts (pos 0) (pos k) (L.polar 0 (Nat.zero_le _)) (L.polar k le_rfl)
      (show 2*Real.pi*L.angle k-2*Real.pi*L.angle 0∈Set.Ioo (-Real.pi) Real.pi by
        rw [phases];exact ⟨(neg_lt_zero.mpr Real.pi_pos).trans_le lo,lim⟩)
  rw [Geometry.Basic.SignedAngle.cross_value,val,phases]
  exact mul_nonneg (mul_nonneg (pos 0).le (pos k).le) (Real.sin_nonneg_of_nonneg_of_le_pi lo lim.le)

private theorem owner_path (D : PhysicalDiagram d m r) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=17) (a : Fin 17) (k : Nat) (small : k≤4) :
    0≤cross (rho d (ownerAt D hb a)) (rho d (ownerAt D hb (a+(k:Fin 17)))) := by
  let P:=fun i : Nat=>scaled d (ownerAt D hb (a+(i:Fin 17)))
  have pos (i) : 0<length (P i):=by
    let o:=ownerAt D hb (a+(i:Fin 17))
    have q : (B18.Classification.Eighteen.Chord.q:ℝ)*r≤1:=(mul_le_mul_of_nonneg_left cap (by norm_num [B18.Classification.Eighteen.Chord.q])).trans (by norm_num [B18.Classification.Eighteen.Chord.q,Root.cap])
    have member : o∈positiveOwners d := by
      rw [←(rim17 D hb).2.1]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have lb:=(DiskCovering.N29.Lower.Classification.EightPrice.owner_domain_at (by norm_num [B18.Classification.Eighteen.Chord.q]) M q member).1
    change 0<length (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) (d o))
    rw [length_vsmul_nonneg _ _ (by norm_num [B18.Classification.Eighteen.Chord.q])]
    norm_num [B18.Classification.Eighteen.Chord.q,DiskCovering.N29.Lower.Classification.EightPrice.radialAt] at lb ⊢;linarith
  have edge (i): 0≤Geometry.Basic.SignedAngle.value (P i) (P (i+1)) ∧ Geometry.Basic.SignedAngle.value (P i) (P (i+1))≤448/1000:=by
    let v:=a+(i:Fin 17)
    have h:=DiskCovering.N29.Lower.B17.Classification.SeventeenFourChord.step D hb M cap v
    have nxt : (a+((i+1:Nat):Fin 17))=v+1:=by simp [v,add_assoc]
    have ne : nextOwner v=v+1:=(by decide : ∀ j : Fin 17,nextOwner j=j+1) v
    dsimp only [P];rw [nxt]
    unfold Geometry.Basic.SignedAngle.value;rw [ite_eq_left h.1]
    refine ⟨(Geometry.Basic.VectorAngle.angle_mem_Icc ..).1,?_⟩
    simpa only [ownerTurn,ne] using h.2
  have h:=short_positive small pos edge
  have eq : B17Unit22.DeepCircle.Q=(B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [B17Unit22.DeepCircle.Q,B18.Classification.Eighteen.Chord.q]
  simpa only [P,Nat.cast_zero,add_zero,rho,scaled,eq] using h

theorem provider_order (A : Drawn C) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (E : EarOffset (origins D hb) C.frame C.cumulative) (short : ∀ j,paidRun C.cumulative j≤3) :
    ∀ j : Slot10, 0≤cross (A.V (ownerNode j)) (A.V (ownerNode (j+1))) := by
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
  have path (j : Slot10) : 0≤orientation rev*cross (X j) (X (j+1)):=by
    rw [xs,xs,endAt]
    cases b:rev with
    | false=>
      have h:=owner_path D M cap hb (place V p (id j)) (g (j+1)) (width4 _)
      simpa [place,rev,show backwards V.flip p=false from b,orientation,add_assoc] using h
    | true=>
      let a:=place V p (id j+(g (j+1):Fin 17))
      have h:=owner_path D M cap hb a (g (j+1)) (width4 _)
      have same : a+(g (j+1):Fin 17)=place V p (id j):=by
        dsimp [a,place];simp only [show backwards V.flip p=true from b,ite_true];abel
      rw [same] at h;dsimp only [a] at h
      have flip (x y : Point) : -cross x y=cross y x:=by dsimp [cross];ring
      simpa only [orientation,ite_true,neg_one_mul,flip] using h
  obtain ⟨actual,_,_⟩:=owner_incidence A M coarse cap
  let z:=fun j : Slot10=>cross (A.V (ownerNode j)) (A.V (ownerNode (j+1)))
  have same (j : Slot10) : z j=orientation A.direction*cross (X j) (X (j+1)):=by
    dsimp only [z];rw [actual,actual]
    change cross (reflected A.direction (X j)) (reflected A.direction (X (j+1)))=_
    cases A.direction <;> simp [reflected,orientation,reflect_cross]
  have out : (∀ j,0≤z j) ∨ (∀ j,z j≤0):=by
    cases b:rev <;> cases a:A.direction
    · left;intro j;have h:=path j;rw [same];simpa [a,b,orientation] using h
    · right;intro j;have h:=path j;rw [same];simp [a,b,orientation] at h ⊢;linarith
    · right;intro j;have h:=path j;rw [same];simp [a,b,orientation] at h ⊢;linarith
    · left;intro j;have h:=path j;rw [same];simpa [a,b,orientation] using h
  rcases out with good|bad
  · exact good
  · exact False.elim ((not_lt_of_ge (Finset.sum_nonpos (s:=Finset.univ) fun j _=>bad j)) (owner_area A M coarse cap))
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
