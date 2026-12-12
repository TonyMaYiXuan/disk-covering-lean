module

public import DiskCovering.N29.Lower.B17.Bridge.Sector
public import DiskCovering.N29.Lower.B17.Bridge.NormalExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (cross dot length length_vsub_swap length_vsub_triangle sqDist_pos sqNorm vsmul vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open K10.Classification.SeventeenTen.BridgeChain Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}

/-- Number of original rim arcs, maximum endpoint leg length, and apex
capacity are taken from the same physical local replacement. -/
structure EdgeGeometry (span : ℕ) (virt : Bool) (v w t b score : ℝ) : Prop where
  nonnegative : 0≤t
  turnπ : t≤Real.pi
  footprint : t≤beta B18.Classification.Eighteen.Chord.q v+beta B18.Classification.Eighteen.Chord.q w+2*((span:ℝ)-1)*Real.arcsin (1/(B18.Classification.Eighteen.Chord.q:ℝ))
  chord : b^2=(v-w)^2+4*v*w*(Real.sin (t/2))^2
  length0 : 0<b
  length_cap : b ≤ (if virt then 4 else 2)
  advance_cap : t≤2*Real.arcsin ((if virt then 2 else 1)/((B18.Classification.Eighteen.Chord.q:ℝ)-1))
  price : if virt then v*w*Real.sin t/2-(slope:ℝ)*t-DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.endpoint DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta b≤score else
    ∃ R β A : ℝ,0≤R ∧ R≤1 ∧ β∈Set.Ioo 0 Real.pi ∧ b=2*R*Real.sin β ∧
      A≤R^2*(Real.sin (2*β)/2+Real.sin β) ∧ score=v*w*Real.sin t/2-(slope:ℝ)*t-(A+(DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta:ℝ)*β)

private theorem scale_len_pos {i j : Fin n} (M : CappedMinimum 29 n r d) (ij : i≠j) :
    0<length (vsub (scaled d i) (scaled d j)) := by
  apply Real.sqrt_pos.mpr
  have s : sqDist (scaled d i) (scaled d j)=(B18.Classification.Eighteen.Chord.q:ℝ)^2*sqDist (d i) (d j) := by dsimp [sqDist,scaled,vsmul];ring
  change 0<sqDist (scaled d i) (scaled d j);rw [s];exact mul_pos (by norm_num [B18.Classification.Eighteen.Chord.q]) (sqDist_pos (M.distinct.ne ij))

private theorem common_turn {v w p : Point} {g l b : ℝ} (v0 : l<length v) (w0 : l<length w) (p0 : 0≤l)
    (base : 0<b) (vl : b≤length v) (wl : b≤length w) (gs : Geometry.Basic.SignedAngle.value v w=g)
    (left : sqDist p v≤l^2) (right : sqDist p w≤l^2) : g≤2*Real.arcsin (l/b) := by
  have dl := Geometry.Basic.SignedAngle.dot_pos_of_common_disk p0 v0 left
  have dr := Geometry.Basic.SignedAngle.dot_pos_of_common_disk p0 w0 right
  have center : 0<dot p p := by simpa [dot,sqNorm,pow_two] using Geometry.Basic.SignedAngle.norm_pos_of_dot_pos dl
  have plus := Geometry.Basic.SignedAngle.value_add_of_halfPlane dl center dr
  have x := Energy.Analytic.RadialEndpointCapacity.rod_angle_cap p0 v0 left
  have y := Energy.Analytic.RadialEndpointCapacity.rod_angle_cap p0 w0 right
  have l := le_abs_self (Geometry.Basic.SignedAngle.value v p)
  have r := le_abs_self (Geometry.Basic.SignedAngle.value p w)
  rw [Geometry.Basic.SignedAngle.abs_value] at l;rw [Geometry.Basic.SignedAngle.abs_value,angle_symm p _] at r
  have ua := Real.arcsin_le_arcsin (div_le_div_of_nonneg_left p0 base vl)
  have ub := Real.arcsin_le_arcsin (div_le_div_of_nonneg_left p0 base wl)
  linarith only [gs,plus,x,y,l,r,ua,ub]

theorem original_edge (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb)
    (ori : Orientation D.labels) (pos : ∀ f,0<tripleArea d (ori.val f)) (i : Slot) (real : i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)) :
    let S := origins D hb
    let Z := fun j : Slot => scaled d (ownerAt D hb j)
    let j := K11.Classification.SeventeenEleven.Ear.Many.next S i
    EdgeGeometry (if i∈S then 2 else 1) false (length (Z i)) (length (Z j)) (K11.Classification.SeventeenEleven.Ear.Many.advance D hb i)
      (length (vsub (Z i) (Z j))) (ordinaryCost E ori i) := by
  let S := origins D hb
  let Z := fun j : Slot => scaled d (ownerAt D hb j)
  let j := K11.Classification.SeventeenEleven.Ear.Many.next S i
  let o := ownerAt D hb
  let v := length (Z i)
  let w := length (Z j)
  let f := K11.Classification.SeventeenEleven.Ear.Many.face E i
  let g := K11.Classification.SeventeenEleven.Ear.Many.advance D hb i
  let k := E.w i
  have pairs := (by decide : ∀ s : Slot,s≠tip s ∧ s≠nextOwner (tip s)) i
  have ij : i≠j := by by_cases u : i∈S <;> simp [j,K11.Classification.SeventeenEleven.Ear.Many.next,u,pairs.1,pairs.2]
  have form : f={k,o i,o j} := by simp [f,k,K11.Classification.SeventeenEleven.Ear.Many.face,K11.Classification.SeventeenEleven.Ear.Many.ends,j,o,S]
  have own (u : Slot) : o u∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have kn := E.non i real
  change k∉positiveOwners d at kn
  have ne (u : Slot) : k≠o u := fun e => kn (e.symm ▸ own u)
  have mf : ({k,o i,o j}:Finset (Fin n))∈D.labels.1 := by
    rw [←form]
    exact E.actual i real
  obtain ⟨R,bp,R0,R1,apexAngle,side,fee⟩ := DiskCovering.N29.Lower.Classification.AnnularPrice.original_apex D M cap ori pos (ne i) (ne j) ((rim17 D hb).1.ne ij) mf
  rw [←form] at apexAngle side fee
  let β := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f k
  have apex : innerAngle d f=β := by
    have outside : f\positiveOwners d={k} := by
      rw [form];ext h;simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨rfl|rfl|rfl,m⟩
        · rfl
        · exact (m (own i)).elim
        · exact (m (own j)).elim
      · rintro rfl;exact ⟨Or.inl rfl,kn⟩
    change (∑ u∈f\positiveOwners d,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f u)=_;rw [outside,Finset.sum_singleton]
  have radii := DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.owner_radii D hb M coarse cap
  have far (s : Slot) : 2<length (Z s) := DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Ear.Compound.radius_large radii s
  have step (s : Slot) := owner_step_of_large D M cap hb (fun u => by linarith only [far u]) s
  have non (s : Slot) : 0≤ownerTurn D hb s := (angle_mem_Icc _ _).1
  have bound : Geometry.Basic.SignedAngle.value (Z i) (Z j)=g ∧ 0≤g ∧
      g≤beta B18.Classification.Eighteen.Chord.q v+beta B18.Classification.Eighteen.Chord.q w+2*(((if i∈S then 2 else 1:ℕ):ℝ)-1)*Real.arcsin (1/(B18.Classification.Eighteen.Chord.q:ℝ)) := by
    dsimp only [v,w,g,j,S,K11.Classification.SeventeenEleven.Ear.Many.next,K11.Classification.SeventeenEleven.Ear.Many.advance]
    by_cases cut : i∈origins D hb
    · have h := DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars.skip radii M cap cut
      have e₁ := (step i).2.2
      have e₂ := (step (tip i)).2.2
      have foot := footprint_upper (by linarith only [far (tip i)] : 0<length (Z (tip i)))
      have endEq : nextOwner (tip i)=i+2 := by dsimp [nextOwner,tip];abel
      simp only [ite_eq_left cut,Nat.cast_ofNat,show (2:ℝ)-1=1 by norm_num,mul_one]
      refine ⟨?_,add_nonneg (non _) (non _),?_⟩
      · rw [endEq,show tip i=i+1 from rfl]
        exact h.1
      · change ownerTurn D hb i≤beta B18.Classification.Eighteen.Chord.q (length (Z i))+beta B18.Classification.Eighteen.Chord.q (length (Z (tip i))) at e₁
        change ownerTurn D hb (tip i)≤beta B18.Classification.Eighteen.Chord.q (length (Z (tip i)))+beta B18.Classification.Eighteen.Chord.q (length (Z (nextOwner (tip i)))) at e₂
        change beta B18.Classification.Eighteen.Chord.q (length (Z (tip i)))≤Real.arcsin (1/(B18.Classification.Eighteen.Chord.q:ℝ)) at foot
        linarith only [e₁,e₂,foot]
    · simp only [ite_eq_right cut,add_zero,Nat.cast_one,sub_self,mul_zero,zero_mul]
      exact ⟨(step i).2.1,non i,(step i).2.2⟩
  have agree : angle (Z i) (Z j)=g := by rw [←Geometry.Basic.SignedAngle.abs_value,bound.1,abs_of_nonneg bound.2.1]
  have rim : wedge d (o i) (o j)=v*w*Real.sin g/2 := by change cross (Z i) (Z j)/2=_;rw [Geometry.Basic.SignedAngle.cross_value,bound.1]
  have li : o i∈({k,o i,o j}:Finset (Fin n)) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have lj : o j∈({k,o i,o j}:Finset (Fin n)) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have rod : length (vsub (Z i) (Z j))≤2 := edge_legs D M.covering cap (adjacent_of_face mf ((rim17 D hb).1.ne ij) li lj)
  obtain ⟨u,_,rods⟩ := D.face_rods M.covering mf
  let W := vsmul (B18.Classification.Eighteen.Chord.q:ℝ) u
  have scaleRod (s : Slot) (mem : o s∈({k,o i,o j}:Finset (Fin n))) : sqDist W (Z s)≤(1:ℝ)^2 := by
    rw [sqDist_swap W (Z s),one_pow]
    change sqDist (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) (d (o s))) (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) u)≤1
    exact K11.Classification.SeventeenEleven.Domain.small M cap (rods (o s) mem).1
  have l := scaleRod i li
  have rr := scaleRod j lj
  have base (u : Slot) : (B18.Classification.Eighteen.Chord.q:ℝ)-1≤length (Z u) := by simpa [DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain.ownerRange] using (radii u).1
  have endCap := common_turn (by linarith only [far i] : 1<length (Z i)) (by linarith only [far j] : 1<length (Z j))
    (by norm_num) (by norm_num [B18.Classification.Eighteen.Chord.q] : 0<(B18.Classification.Eighteen.Chord.q:ℝ)-1) (base i) (base j) bound.1 l rr
  change EdgeGeometry (if i∈S then 2 else 1) false v w g (length (vsub (Z i) (Z j))) (ordinaryCost E ori i)
  have turnCap : g≤Real.pi := by rw [←agree]; exact (angle_mem_Icc _ _).2
  have law := DiskCovering.N29.Lower.Classification.AnnularPrice.sector_law (Z i) (Z j)
  rw [agree] at law
  refine ⟨bound.2.1,turnCap,bound.2.2,law,bp,rod,endCap,?_⟩
  refine ⟨R,β,area ori d f,R0,R1,apexAngle,side,fee,?_⟩
  change wedge d (o i) (o j)-(area ori d f+(DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta:ℝ)*innerAngle d f)-(slope:ℝ)*g=_
  rw [rim,apex];ring


theorem virtual_edge (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) {z p : Fin n} (zo : z∉positiveOwners d)
    {a : Slot} {t : Fin 6} (small : t.val≤3) (fit : Fits (ownerSlots D hb z) a t)
    (actual : sideFaces D.labels.1 (positiveOwners d) z=(sides (ownerSlots D hb z)).image (siteFace D hb z))
    (m : Metric (scaled d p) (scaled d (ownerAt D hb a)) (scaled d z) (scaled d (ownerAt D hb (finish a t)))) :
    let Z := fun j : Slot => scaled d (ownerAt D hb j)
    let j := finish a t
    EdgeGeometry t.val true (length (Z a)) (length (Z j)) (mergeTurn D hb z) (length (vsub (Z a) (Z j)))
      (virtualCost D hb z p a t) := by
  let Z := fun j : Slot => scaled d (ownerAt D hb j)
  let j := finish a t
  let P := scaled d p
  let A := Z a
  let B := Z j
  let g := mergeTurn D hb z
  obtain ⟨sg,g0,gpi,lo,hi⟩ := sector D hb M coarse cap zo small fit actual m
  have agree : angle A B=g := by rw [←Geometry.Basic.SignedAngle.abs_value,sg,abs_of_nonneg g0]
  have rim : wedge d (ownerAt D hb a) (ownerAt D hb j)=length A*length B*Real.sin g/2 := by
    change cross A B/2=_;rw [Geometry.Basic.SignedAngle.cross_value,sg]
  have mass : length (vsub A B)≤length (vsub A P)+length (vsub B P) := by simpa only [length_vsub_swap P B] using length_vsub_triangle A P B
  have distinct := (rim17 D hb).1.ne ((by decide : ∀ (a : Slot) (k : Fin 6),2≤k.val → a≠finish a k) a t fit.1)
  change EdgeGeometry t.val true (length A) (length B) g (length (vsub A B)) (virtualCost D hb z p a t)
  have law := DiskCovering.N29.Lower.Classification.AnnularPrice.sector_law A B
  rw [agree] at law
  refine ⟨g0,gpi,lo,law,scale_len_pos M distinct,by change length (vsub A B)≤4;linarith only [mass,m.leftRod,m.rightRod],hi,?_⟩
  have fee := DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.endpoint_sound m (show 0≤(DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta:ℝ) by norm_num [DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta])
  change length A*length B*Real.sin g/2-(slope:ℝ)*g-DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.endpoint DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta (length (vsub A B))≤
    wedge d (ownerAt D hb a) (ownerAt D hb j)-orient P A B/2-(DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price.eta:ℝ)*omega P A (scaled d z) B-(slope:ℝ)*g
  rw [rim];linarith only [fee]

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Dynamics
