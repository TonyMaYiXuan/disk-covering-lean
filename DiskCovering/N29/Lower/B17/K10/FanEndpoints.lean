module

public import DiskCovering.N29.Lower.B17.K10.FanOrientation

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (Rotation cross length length_nonneg length_sq length_vsub_triangle sqDist_pos sqNorm vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain K11.Classification.SeventeenEleven.Domain
open Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter Fan.B17Unit22.FanLedger Fan.B17Unit22.FanProduct Central.Classification.SeventeenCentral DiskCovering.N29.Lower.Classification.OriginalArea Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry Geometry.Basic.VectorAngle
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

private theorem radial (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (i : Fin n) :
    length (scaled d i)≤441631/100000 := by
  change length (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) (d i))≤_
  rw [length_vsmul_nonneg _ _ (by norm_num [B18.Classification.Eighteen.Chord.q])]
  have wall:=mul_le_mul_of_nonneg_left (M.radial_wall i) (sq_nonneg (B18.Classification.Eighteen.Chord.q:ℝ))
  rw [←length_sq] at wall
  have k:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10/49) coarse 2
  norm_num [B18.Classification.Eighteen.Chord.q] at wall ⊢;nlinarith only [wall,k,length_nonneg (d i)]

private theorem owner_range (a : ℝ) (h : Exact.Interval.Contains ownerRange a) :
    (351125/100000 : ℝ) ≤ a ∧ a ≤ 441631/100000 := by
  rcases h with ⟨lo,hi⟩
  have low : ((ownerRange.lo : ℚ) : ℝ) = 351125/100000 := by
    norm_num [ownerRange,B18.Classification.Eighteen.Chord.q]
  rw [low] at lo
  exact ⟨lo,by simpa [ownerRange,DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.far] using hi⟩

def debitAtApex (e:ℝ) (D:PhysicalDiagram d mark r) (hb:(positiveOwners d).card=17)
    (E:K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (T:Orientation D.labels) (i:Slot):ℝ:=
  let o:=ownerAt D hb
  Bridge.Classification.SeventeenBridgeCorner.wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i))-area T d (K11.Classification.SeventeenEleven.Ear.Many.face E i)-
    (slope:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i-e*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (K11.Classification.SeventeenEleven.Ear.Many.face E i) (E.w i)

/-- The same aligned frame and endpoint potential are used for every kept
SOO at this original shell, including the genuine skipped ear chord. -/
theorem fixed_shell_with_price (e:ℝ) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (C : Central.Classification.SeventeenCentral.Annular.Chart D Q hb M.covering) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (z : Fin n) (used : ∃ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),C.ears.w i=z) :
    let x:=fun k:Slot=>scaled d (ownerAt D hb k)
    let s:=length (scaled d z)
    (151125/100000:ℝ)≤s ∧ s≤441631/100000 ∧ ∃ G : Slot→ℝ,∀ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),C.ears.w i=z →
      let v:=K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i
      debitAtApex e D hb C.ears T i=G v-G i ∧ Fan.B17Unit22.FanOuter.DomainFor e s (length (x i)) (G i) ∧
        Fan.B17Unit22.FanOuter.DomainFor e s (length (x v)) (G v) := by
  let o:=ownerAt D hb;let x:=fun k=>scaled d (o k);let Z:=scaled d z;let S:=origins D hb
  have data:=DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap
  have radi (j : Slot) : (351125/100000:ℝ)≤length (x j) ∧ length (x j)≤441631/100000:=by
    exact owner_range _ (data j)
  have owns (j : Slot):o j∈positiveOwners d:=(rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨i₀,live₀,w₀⟩:=used
  have zo (j : Slot) : z≠o j:=by intro eq; exact C.ears.non i₀ live₀ ((w₀.trans eq).symm ▸ owns j)
  have face (i) (live : i∈K11.Classification.SeventeenEleven.Ear.Many.kept S) (wi : C.ears.w i=z) :
      ({z,o i,o (K11.Classification.SeventeenEleven.Ear.Many.next S i)}:Finset (Fin n))∈D.labels.1:=by
    simpa [K11.Classification.SeventeenEleven.Ear.Many.ends,o,S,wi] using C.ears.actual i live
  have leg (i) (live : i∈K11.Classification.SeventeenEleven.Ear.Many.kept S) (wi : C.ears.w i=z) (j : Slot) (hit : j=i ∨ j=K11.Classification.SeventeenEleven.Ear.Many.next S i) :
      length (vsub (x j) Z)≤2 := by
    apply edge_legs D M.covering cap
    apply adjacent_of_face (face i live wi) (zo j).symm
    · rcases hit with rfl|rfl <;> simp
    · simp
  have tr : length (x i₀)≤length (vsub (x i₀) Z)+length Z:=by simpa [vsub] using length_vsub_triangle (x i₀) Z (0,0)
  have sl : 151125/100000≤length Z := by linarith only [tr,(radi i₀).1,leg i₀ live₀ w₀ i₀ (Or.inl rfl)]
  have sp : 0<length Z:=by linarith only [sl]
  have ns : 0<sqNorm Z:=by rw [←length_sq];exact sq_pos_of_pos sp
  let rot:=Geometry.Basic.Rotation.align Z ns
  have axisE : rot.apply Z=(length Z,0):=Geometry.Basic.Rotation.align_axis Z ns
  let G:=fun k=>potentialFor e (length Z) (rot.apply (x k))
  refine ⟨sl,radial M coarse z,G,?_⟩
  intro i live wi
  let v:=K11.Classification.SeventeenEleven.Ear.Many.next S i
  let f:=K11.Classification.SeventeenEleven.Ear.Many.face C.ears i
  have mem:=face i live wi
  have id : f={z,o i,o v}:=by simp [f,K11.Classification.SeventeenEleven.Ear.Many.face,K11.Classification.SeventeenEleven.Ear.Many.ends,wi,v,o,S]
  have dif : i≠v:=by by_cases cut : i∈S <;> simp only [v,K11.Classification.SeventeenEleven.Ear.Many.next,cut,ite_true,ite_false] <;> first | exact (by decide : ∀ j : Slot,j≠tip j) i | exact (by decide : ∀ j : Slot,j≠nextOwner (tip j)) i
  have ip:=(rim17 D hb).1.ne dif
  have y (j : Slot) : length (rot.apply (x j))=length (x j):=by simp only [length,Geometry.Basic.Rotation.sqNorm_apply]
  have near (j : Slot) (m : j=i ∨ j=v) : sqDist (rot.apply (x j)) (length Z,0)≤4:=by
    rw [←axisE,Geometry.Basic.Rotation.sqDist_apply]
    change sqNorm (vsub (x j) Z) ≤ 4
    simpa only [length_sq,show (2:ℝ)^2=4 by norm_num] using (pow_le_pow_left₀ (length_nonneg _) (leg i live wi j m) 2 : length (vsub (x j) Z)^2≤(2:ℝ)^2)
  have costs (j : Slot) (m : j=i ∨ j=v) : Fan.B17Unit22.FanOuter.DomainFor e (length Z) (length (x j)) (G j):=by
    rw [←y j]
    exact Fan.B17Unit22.FanOuter.domain_for e sp (by rw [y];linarith only [(radi j).1]) (near j m)
  refine ⟨?_,costs i (Or.inl rfl),costs v (Or.inr rfl)⟩
  have sub (a b : Point) : rot.apply (vsub a b)=vsub (rot.apply a) (rot.apply b):=by ext <;> dsimp only [Geometry.Basic.Rotation.apply,vsub] <;> ring
  obtain ⟨forward,sgn⟩:=positive_step M coarse cap C i live
  rw [wi] at sgn
  change 0<orient Z (x i) (x v) at sgn
  have right (j) (m : j=i ∨ j=v) : 0<(rot.apply (x j)).1:=endpoint_right (s:=length Z) sp.le
    (by rw [y];linarith only [(radi j).1]) (near j m)
  have «local»:=endpoint_step_for e (length Z) (rot.apply (x i)) (rot.apply (x v)) (right i (Or.inl rfl)) (right v (Or.inr rfl))
    (by rw [Geometry.Basic.SignedAngle.rotation_cross];exact forward)
    (by rw [←axisE,←sub,←sub,Geometry.Basic.SignedAngle.rotation_cross];exact sgn)
  have ang : Geometry.Basic.VectorAngle.angle (vsub (rot.apply (x i)) (length Z,0)) (vsub (rot.apply (x v)) (length Z,0))=
      DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z := by
    have eq:=congrArg abs (Geometry.Basic.SignedAngle.rotation_value rot (vsub (x i) Z) (vsub (x v) Z))
    rw [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.SignedAngle.abs_value,sub,sub,axisE] at eq
    rw [eq,id,DiskCovering.N29.Lower.Classification.OriginalAngles.corner_three d (zo i) (zo v) ip]
    have scale (a b : Point) : vsub (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) a) (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) b)=vsmul (B18.Classification.Eighteen.Chord.q:ℝ) (vsub a b):=by ext <;> dsimp [vsmul,vsub] <;> ring
    change Geometry.Basic.VectorAngle.angle (vsub (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) _) (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) _)) (vsub (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) _) (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) _))=_
    rw [scale,scale]
    exact Geometry.Wheel.RelativeLiftAngle.angle_smul (by norm_num [B18.Classification.Eighteen.Chord.q]) (by norm_num [B18.Classification.Eighteen.Chord.q])
      (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne (zo i).symm))) (Real.sqrt_pos.mpr (sqDist_pos (M.distinct.ne (zo v).symm)))
  have step : Geometry.Basic.SignedAngle.value (x i) (x v)=K11.Classification.SeventeenEleven.Ear.Many.advance D hb i:=by
    by_cases cut : i∈S
    · simpa [x,o,v,S,K11.Classification.SeventeenEleven.Ear.Many.next,K11.Classification.SeventeenEleven.Ear.Many.advance,cut,tip,nextOwner,show i+1+1=i+2 by abel] using (DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars.skip data M cap cut).1
    · simpa [x,o,v,S,K11.Classification.SeventeenEleven.Ear.Many.next,K11.Classification.SeventeenEleven.Ear.Many.advance,cut,tip] using (owner_step_of_large D M cap hb (fun j=>by linarith only [DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.radius_large data j]) i).2.1
  rw [Geometry.Basic.SignedAngle.rotation_value,ang,step] at «local»
  have areaId : area T d f=orient Z (x i) (x v)/2:=by
    rw [id,area_three T pos mem];change |orient Z (x i) (x v)|/2=_;rw [abs_of_pos sgn]
  have det (j) : cross Z (x j)=length Z*(rot.apply (x j)).2:=by rw [←Geometry.Basic.SignedAngle.rotation_cross rot Z (x j),axisE];simp [cross]
  have geo : cross (x i) (x v)/2-orient Z (x i) (x v)/2=(cross Z (x v)-cross Z (x i))/2:=by dsimp [cross,orient,vsub];ring
  change cross (x i) (x v)/2-area T d f-(slope:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i-e*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f (C.ears.w i)=_
  rw [wi,areaId,geo,det,det]
  change _=potentialFor e (length Z) (rot.apply (x v))-potentialFor e (length Z) (rot.apply (x i))
  norm_num [slope,Fan.B17Unit22.FanLedger.price,eta] at «local» ⊢
  linarith only [«local»]

theorem fixed_shell_domain (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (C : Central.Classification.SeventeenCentral.Annular.Chart D Q hb M.covering) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (z : Fin n) (used : ∃ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),C.ears.w i=z) :
    let x:=fun k:Slot=>scaled d (ownerAt D hb k)
    let s:=length (scaled d z)
    (151125/100000:ℝ)≤s ∧ s≤441631/100000 ∧ ∃ G : Slot→ℝ,∀ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),C.ears.w i=z →
      let v:=K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i
      debit D hb C.ears T i=G v-G i ∧ Fan.B17Unit22.FanOuter.EndpointDomain s (length (x i)) (G i) ∧
        Fan.B17Unit22.FanOuter.EndpointDomain s (length (x v)) (G v) := by
  exact fixed_shell_with_price (eta:ℝ) M coarse cap C T pos z used

theorem fixed_shell (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (C : Central.Classification.SeventeenCentral.Annular.Chart D Q hb M.covering) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (z : Fin n) (used : ∃ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),C.ears.w i=z) :
    ∃ G : Slot→ℝ,∀ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),C.ears.w i=z →
      let v:=K11.Classification.SeventeenEleven.Ear.Many.next (origins D hb) i
      debit D hb C.ears T i=G v-G i ∧ |G i|≤366511/100000 ∧ |G v|≤366511/100000 := by
  obtain ⟨sl,sh,G,fees⟩:=fixed_shell_domain M coarse cap C T pos z used
  have radius (k : Slot) : (351125/100000:ℝ)≤length (scaled d (ownerAt D hb k)) ∧ length (scaled d (ownerAt D hb k))≤441631/100000:=by
    exact owner_range _ (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap k)
  refine ⟨G,?_⟩
  intro i live hit
  obtain ⟨eq,left,right⟩:=fees i live hit
  exact ⟨eq,endpoint_cap sl sh (radius i).1 (radius i).2 left,endpoint_cap sl sh (radius _).1 (radius _).2 right⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength
