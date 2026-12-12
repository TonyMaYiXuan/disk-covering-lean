module

public import DiskCovering.N29.Lower.B17.K11.Shell
public import DiskCovering.N29.Lower.B17.K11.Tree

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def OutsideProbe (T : Original D Q) (hb : (positiveOwners d).card=17) (w : Slot→Fin n) (i : Slot) : Prop :=
  w i∈neighbors D.labels.1 T.x ∨ ¬atProbe (w i) (ownerAt D hb i) (ownerAt D hb (nextOwner i)) d

def NoEarFailure (D : PhysicalDiagram d mark r) (T : Original D Q) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) : Prop :=
  ∃ (a : Orientation D.labels) (E : Residual.Twelve.Receiver.BridgeLeaf.Exterior D Q hb P),
    (∀ f,0<tripleArea d (a.val f)) ∧
    ((∃ i,shellNet a T i < -(tol 1:ℝ) ∧ ¬(i∈T.marked ∧ finRotate 11 i∈T.marked ∧ shellHit markedProbe T i)) ∨ ∃ i,rimNet a T hb E.w i < -(tol 0:ℝ) ∧ OutsideProbe T hb E.w i)

theorem observed_no_ear (D : PhysicalDiagram d mark r) (T : Original D Q) (L : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=11)
    (hn : n=29) (hb : (positiveOwners d).card=17) (q : Q.card=12) (full : Q=Finset.univ \ positiveOwners d)
    (empty : ∀ f∈D.labels.1,¬f⊆positiveOwners d) : NoEarFailure D T hb P := by
  obtain ⟨a,pos⟩ := D.incidences.recurs.original_orientation L
  obtain ⟨ext⟩ := Residual.Twelve.Receiver.BridgeLeaf.exterior_of_sizes D P hn hb (Or.inr (Or.inr hs)) full empty
  obtain ⟨w,non,mem,bad⟩ := no_ear_failed_face D L T P hs hn hb q full empty a
  obtain ⟨v,notO,faces,unique⟩ := rim_thirds_of_no_owner_face D hb empty
  have rimOwn (i) : ownerAt D hb i∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have same (u : Slot→Fin n) (on : ∀ i,rimTriple D hb u i∈D.labels.1) (i : Slot) :
      rimTriple D hb u i=rimTriple D hb v i := unique i _ (on i) (by simp [rimTriple]) (by simp [rimTriple])
  have eq : w=ext.w := by
    funext i
    have f := (same w mem i).trans (same ext.w ext.side i).symm
    have k : w i∈rimTriple D hb ext.w i := f ▸ (by simp [rimTriple])
    have l : w i≠ownerAt D hb i := fun eq => non i (eq ▸ rimOwn i)
    have r' : w i≠ownerAt D hb (nextOwner i) := fun eq => non i (eq ▸ rimOwn _)
    simpa [rimTriple,l,r'] using k
  subst w
  refine ⟨a,ext,pos,?_⟩
  rcases bad with b|⟨i,fail⟩
  · obtain ⟨i,fail⟩ := b
    refine Or.inl ⟨i,fail,?_⟩
    rintro ⟨old,new,hit⟩
    have proved := shell_probe T L full a pos i old new hit
    have slack : 0≤(tol 1:ℝ) := by
      unfold tol
      push_cast
      positivity
    linarith only [proved,fail,slack]
  · refine Or.inr ⟨i,fail,?_⟩
    by_cases mark : ext.w i∈neighbors D.labels.1 T.x
    · exact Or.inl mark
    · apply Or.inr;intro hit
      have h := rim_probe D a T L hu hb ext.w i (non i) (ext.side i) mark hit
      have slack : 0≤(tol 0:ℝ) := by
        unfold tol
        push_cast
        positivity
      linarith only [slack,h,fail]
end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
open DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain (far ownerRange)
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch cycleNext positiveOwners switchPoint tripleArea)
open DiskCovering.N29.Lower.B17.Classification.SeventeenEleven (MarkedRing)
open Geometry.Basic (cross dot length length_nonneg length_sq length_vsub_triangle sqNorm sqNorm_nonneg sqNorm_scale vsmul vsub)
open Geometry.Radial (sqDist_vsmul)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Exact.Interval Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators
noncomputable section
variable {k : ℕ}
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

theorem small (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) {a b : Point} (near : sqDist a b≤r^2) :
    sqDist (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) a) (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) b)≤1 := by
  rw [sqDist_vsmul]
  exact (mul_le_mul_of_nonneg_left (near.trans (pow_le_pow_left₀ L.covering.1 hu 2)) (sq_nonneg (B18.Classification.Eighteen.Chord.q:ℝ))).trans
    (by norm_num [B18.Classification.Eighteen.Chord.q,Root.cap])

theorem circle {f : Finset (Fin n)} (L : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (mem : f∈D.labels.1) {i j k : Fin n} (hi : i∈f) (hj : j∈f) (hk : k∈f)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∃ o : Point,sqDist o (scaled d i)=sqDist o (scaled d j) ∧ sqDist o (scaled d i)=sqDist o (scaled d k) ∧
      sqDist o (scaled d i)≤1 := by
  obtain ⟨w,_,_,e1,e2,rad,_⟩ := D.incidences.recurs.physical_triangle L mem hi hj hk ij ik jk
  exact ⟨vsmul (B18.Classification.Eighteen.Chord.q:ℝ) w,by simp only [scaled,sqDist_vsmul,e1],by simp only [scaled,sqDist_vsmul,e2],small L hu rad⟩

private theorem outside_owners (full : Q=Finset.univ \ positiveOwners d) {s : Fin n}
    (member : s∈Q) : s∉positiveOwners d := by
  rw [full] at member
  exact (Finset.mem_sdiff.mp member).2

theorem ring_shell_range (T : MarkedRing D Q k) {s : Fin n} (hs : s∈shell Q (positiveOwners d) D.labels.1) :
    Contains (shellRange (decide (s∈neighbors D.labels.1 T.x))) (length (scaled d s)) := by
  have lower := T.shell_low s hs
  refine ⟨by simpa [shellRange] using lower,?_⟩
  by_cases h : s∈neighbors D.labels.1 T.x
  · have near := T.rods _ h
    have tri := length_vsub_triangle (scaled d s) (scaled d T.x) (0,0)
    rw [length_vsub_zero,length_vsub_zero] at tri
    have ecc := T.ecc
    simp only [eccentricity,Rat.cast_sub,Rat.cast_ofNat] at ecc
    simp [h,shellRange];linarith only [tri,near,ecc]
  · simpa [shellRange,h,far] using T.bound s

theorem shell_range (T : Original D Q) {s : Fin n} (hs : s∈shell Q (positiveOwners d) D.labels.1) :
    Contains (shellRange (decide (s∈neighbors D.labels.1 T.x))) (length (scaled d s)) := by
  exact ring_shell_range (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Original.toMarked T) hs

theorem ring_owner_range (T : MarkedRing D Q k) {o : Fin n} (h : o∈positiveOwners d) :
    Contains ownerRange (length (scaled d o)) := ⟨by simpa [ownerRange] using T.owner_low _ h,by simpa [ownerRange,far] using T.bound o⟩

theorem scale_sign (i j k : Fin n) :
    orient (scaled d i) (scaled d j) (scaled d k)=(B18.Classification.Eighteen.Chord.q:ℝ)^2*orient (d i) (d j) (d k) := by
  dsimp [orient,vsub,cross,scaled,vsmul];ring

theorem owner_range (T : Original D Q) {o : Fin n} (h : o∈positiveOwners d) :
    Contains ownerRange (length (scaled d o)) := ring_owner_range (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Original.toMarked T) h

theorem ring_shell_chart (T : MarkedRing D Q k) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (full : Q=Finset.univ \ positiveOwners d) (i : Fin k) :
    let j := finRotate k i
    let x := T.v i
    let z := T.v j
    let h := T.o i
    let Z := scaled d
    let t := physical true (Z h) (Z x) (Z z)
    let p := decide (i∈T.marked)
    let q := decide (j∈T.marked)
    Inside (root .shell p q) t ∧ Edges t ∧ Extra .shell p q t ∧
      MarkDebit .shell p t (length (vsub (Z x) (Z T.x))) (sqNorm (Z T.x)) := by
  let j := finRotate k i
  let h := T.o i
  let x := T.v i
  let z := T.v j
  let Z := scaled d
  let t := physical true (Z h) (Z x) (Z z)
  have ms (a) : T.v a∈shell Q (positiveOwners d) D.labels.1 := T.labels.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have mn (a) : T.v a∉positiveOwners d := outside_owners full (Finset.mem_filter.mp (ms a)).1
  have marked (k : Fin k) : T.v k∈neighbors D.labels.1 T.x ↔ k∈T.marked := by rw [T.marks];simp
  have own : h∈positiveOwners d := T.labels.2.2.1 i
  have hx : h≠x := fun e => mn i (show x∈positiveOwners d by rw [←e]; exact own)
  have hz : h≠z := fun e => mn j (show z∈positiveOwners d by rw [←e]; exact own)
  have xz : x≠z := T.labels.1.ne (T.step_ne i)
  have face : ({x,z,h}:Finset (Fin n))∈D.labels.1 := T.labels.2.2.2 i
  have e (a : Fin n) (ha : a∈({x,z,h}:Finset (Fin n))) (ne : a≠h) :=
    edge_legs D L.covering cap (adjacent_of_face face ne ha (by simp : h∈({x,z,h}:Finset (Fin n))))
  have f := T.owner_low h own
  have hp : 0<length (Z h) := by norm_num [B18.Classification.Eighteen.Chord.q] at f;linarith only [f]
  have rng (a : Fin k) := ring_shell_range T (ms a)
  simp only [marked] at rng
  have angles : Inside (root .shell (decide (i∈T.marked)) (decide (j∈T.marked))) t :=
    ⟨ring_owner_range T own,rng i,rng j,spoke_bound f (e x (by simp) hx.symm),spoke_bound f (e z (by simp) hz.symm)⟩
  obtain ⟨o,ha,hb,rad⟩ := circle (D:=D) L cap face (i:=h) (j:=x) (k:=z) (by simp) (by simp) (by simp) hx hz xz
  have direction : 0≤ -orient (Z h) (Z x) (Z z) := by
    have sw : -orient (Z h) (Z x) (Z z)=orient (Z z) (Z x) (Z h) := by dsimp [orient,cross,vsub];ring
    rw [sw,scale_sign];exact mul_nonneg (sq_nonneg _) (T.oriented i)
  refine ⟨angles,edges_of_circle true hp direction ha hb rad,⟨?_,?_,?_⟩,?_⟩
  · intro eq
    cases eq
  · intro _ old new
    have ob : i∈T.marked := of_decide_eq_true old
    have nb : j∈T.marked := of_decide_eq_true new
    have F : ({T.x,x,z}:Finset (Fin n))∈D.labels.1 := T.doubleFace i ob nb
    have dx : T.x≠x := by
      intro eq
      have near : x∈neighbors D.labels.1 T.x := (marked i).mpr ob
      rw [←eq] at near
      exact not_self _ T.x near
    have dz : T.x≠z := by
      intro eq
      have near : z∈neighbors D.labels.1 T.x := (marked j).mpr nb
      rw [←eq] at near
      exact not_self _ T.x near
    obtain ⟨o,ox,oz,rd⟩ := circle (D:=D) L cap F (i:=T.x) (j:=x) (k:=z) (by simp) (by simp) (by simp) dx dz xz
    have tri := length_vsub_triangle o (Z T.x) (0,0)
    rw [length_vsub_zero,length_vsub_zero] at tri
    have leg := length_le_radius_of_sqDist_le (show (0:ℝ)≤1 by norm_num) (by simpa using rd : sqDist o (Z T.x)≤(1:ℝ)^2)
    have up := pow_le_pow_left₀ (length_nonneg o) (show length o≤1+(eccentricity:ℝ) by linarith only [tri,T.ecc,leg]) 2
    rw [length_sq] at up
    exact witness_of_pair true hp ⟨by simpa [innerRange] using sqNorm_nonneg o,by simpa [innerRange] using up⟩ (ox.symm.trans oz) (ox ▸ rd)
  · simp
  · intro _ mark
    have ob := of_decide_eq_true mark
    have near := (marked i).mpr ob
    have tri := length_vsub_triangle (Z x) (Z T.x) (0,0)
    have rev := length_vsub_triangle (Z x) (0,0) (Z T.x)
    rw [length_vsub_zero,length_vsub_zero] at tri
    rw [length_vsub_zero,length_zero_vsub] at rev
    let dist := length (vsub (Z x) (Z T.x))
    have lo : |length (Z x)-dist|≤length (Z T.x) := _root_.abs_le.mpr ⟨by linarith only [rev],by linarith only [tri]⟩
    have squared := pow_le_pow_left₀ (abs_nonneg _) lo 2
    have upto := pow_le_pow_left₀ (length_nonneg _) T.ecc 2
    rw [sq_abs,length_sq] at squared
    rw [length_sq] at upto
    change length (Z x)-(eccentricity:ℝ)≤dist ∧ dist≤2 ∧
      (length (Z x)-dist)^2≤sqNorm (Z T.x) ∧ sqNorm (Z T.x)≤(eccentricity:ℝ)^2
    exact ⟨by dsimp only [dist]; linarith only [tri,T.ecc],T.rods _ near,squared,upto⟩

theorem shell_chart (T : Original D Q) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (full : Q=Finset.univ \ positiveOwners d) (i : Fin 11) :
    let j := finRotate 11 i
    let x := T.v i
    let z := T.v j
    let h := T.o i
    let Z := scaled d
    let t := physical true (Z h) (Z x) (Z z)
    let p := decide (i∈T.marked)
    let q := decide (j∈T.marked)
    Inside (root .shell p q) t ∧ Edges t ∧ Extra .shell p q t ∧
      MarkDebit .shell p t (length (vsub (Z x) (Z T.x))) (sqNorm (Z T.x)) := by
  exact ring_shell_chart (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Original.toMarked T) L cap full i

theorem ring_ordinary_chart (T : MarkedRing D Q k) (L : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (full : Q=Finset.univ \ positiveOwners d) (hb : (positiveOwners d).card=17)
    (a : Orientation D.labels) (pos : ∀ f,0<tripleArea d (a.val f)) (w : Slot→Fin n) (i : Slot)
    (non : w i∉positiveOwners d) (mem : rimTriple D hb w i∈D.labels.1) :
    let Z := scaled d
    let s := w i
    let j := ownerAt D hb i
    let k := ownerAt D hb (nextOwner i)
    let t := physical false (Z s) (Z j) (Z k)
    let p := decide (s∈neighbors D.labels.1 T.x)
    Inside (root .ordinary p p) t ∧ Edges t ∧ Extra .ordinary p p t := by
  let s := w i
  let j := ownerAt D hb i
  let k := ownerAt D hb (nextOwner i)
  let Z := scaled d
  let m := finCongr hb.symm i
  have transfer {b : ℕ} (h : b=17) (i : Slot) : cycleNext (finCongr h.symm i)=finCongr h.symm (nextOwner i) := by
    subst b;exact (show ∀ i : Slot, cycleNext i=nextOwner i by decide) i
  have k' : D.owner (cycleNext m)=k := by rw [transfer hb i];rfl
  have own (t : Slot) : ownerAt D hb t∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t)
  have oj := own i
  have ok := own (nextOwner i)
  have ne : j≠k := (rim17 D hb).1.ne ((show ∀ i : Slot,i≠nextOwner i by decide) i)
  have nd : m≠cycleNext m := fun h => ne ((congrArg D.owner h).trans k')
  have sj : s≠j := fun h => non (show s∈positiveOwners d by rw [h]; exact oj)
  have sk : s≠k := fun h => non (show s∈positiveOwners d by rw [h]; exact ok)
  have f : ({s,j,k}:Finset (Fin n))∈D.labels.1 := mem
  have sj' := adjacent_of_face f sj (by simp) (by simp)
  have sk' := adjacent_of_face f sk (by simp) (by simp)
  have shell : s∈shell Q (positiveOwners d) D.labels.1 := Finset.mem_filter.mpr
    ⟨full.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,non⟩,j,oj,mem_neighbors.mp sj'⟩
  have h := ring_shell_range T shell
  have j' := ring_owner_range T oj
  have k'' := ring_owner_range T ok
  have lj := edge_legs D L.covering cap sj'
  have lk := edge_legs D L.covering cap sk'
  have lowj := T.owner_low _ oj
  have lowk := T.owner_low _ ok
  have hp : 0<length (Z s) := by have l:=T.shell_low _ shell;norm_num [B18.Classification.Eighteen.Chord.q] at l;linarith only [l]
  have rawF : ({j,k,s}:Finset (Fin n))∈D.labels.1 := by
    convert f using 1
    ext t
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have border : (j,k)∈D.labels.2 := (rim17 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have area := DiskCovering.N29.Lower.Classification.OriginalArea.rim_raw a ne sj.symm sk.symm border rawF
  rw [DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left rawF] at area
  have sign : 0≤orient (Z s) (Z j) (Z k) := by
    rw [scale_sign,Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_rotate (d k) (d s) (d j),Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_rotate (d j) (d k) (d s)]
    exact mul_nonneg (sq_nonneg _) (by linarith only [area,pos ⟨_,rawF⟩])
  obtain ⟨o,e1,e2,rad⟩ := circle (D:=D) L cap f (i:=s) (j:=j) (k:=k) (by simp) (by simp) (by simp) sj sk ne
  refine ⟨⟨h,j',k'',spoke_bound lowj lj,spoke_bound lowk lk⟩,edges_of_circle false hp sign e1 e2 rad,?_,by simp,?_⟩
  · intro _
    let u := switchPoint D.turns m
    obtain ⟨eq,tie,arm⟩ := D.arcs.closed_arcs.switch_incidence L.covering m
    rw [k'] at tie
    let U := vsmul (B18.Classification.Eighteen.Chord.q:ℝ) u
    apply witness_of_pair false hp (o:=U)
    · have p : sqNorm U=(B18.Classification.Eighteen.Chord.q:ℝ)^2 := by dsimp [U];rw [sqNorm_scale,eq,mul_one]
      rw [p]
      have h := pointBounds_contains (B18.Classification.Eighteen.Chord.q^2)
      unfold Contains at h ⊢
      simpa only [seamRange,Rat.cast_pow] using h
    · change sqDist (vsmul _ (switchPoint D.turns m)) (vsmul _ (d (D.owner m)))=
          sqDist (vsmul _ (switchPoint D.turns m)) (vsmul _ (d k))
      rw [sqDist_vsmul,sqDist_vsmul,tie]
    · exact small L cap arm
  · intro _
    have d1 : 0<dot (Z s) (Z j) := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=2) (by norm_num)
      (by norm_num [B18.Classification.Eighteen.Chord.q] at lowj;linarith) (by simpa only [sqDist,Z,length_sq,sqNorm,vsub] using pow_le_pow_left₀ (length_nonneg _) lj 2)
    have d2 : 0<dot (Z s) (Z k) := Geometry.Basic.SignedAngle.dot_pos_of_common_disk (r:=2) (by norm_num)
      (by norm_num [B18.Classification.Eighteen.Chord.q] at lowk;linarith) (by simpa only [sqDist,Z,length_sq,sqNorm,vsub] using pow_le_pow_left₀ (length_nonneg _) lk 2)
    have self : 0<dot (Z s) (Z s) := by simpa only [dot,sqNorm,pow_two] using Geometry.Basic.SignedAngle.norm_pos_of_dot_pos d1
    have advance := DiskCovering.N29.Lower.Classification.B17Unit22.FanAdvance.actual_cross L D.arcs (D.listed.1.ne nd)
    rw [k'] at advance
    have cs : 0≤cross (Z j) (Z k) := by
      have scale : cross (Z j) (Z k)=(B18.Classification.Eighteen.Chord.q:ℝ)^2*cross (d j) (d k) := by dsimp [Z,scaled,vsmul,cross];ring
      rw [scale];exact mul_nonneg (sq_nonneg _) advance.le
    have add := Geometry.Basic.SignedAngle.value_add_of_halfPlane self d1 d2
    rw [show Geometry.Basic.SignedAngle.value (Z j) (Z k)=Geometry.Basic.VectorAngle.angle (Z j) (Z k) from ite_eq_left cs] at add
    have step : Geometry.Basic.SignedAngle.value (Z s) (Z k)-Geometry.Basic.SignedAngle.value (Z s) (Z j)=Geometry.Basic.VectorAngle.angle (Z j) (Z k) := by linarith only [add]
    have orig : ({s,D.owner m,D.owner (cycleNext m)}:Finset (Fin n))∈D.labels.1 := k'.symm ▸ f
    obtain ⟨R,loc,_,_,_⟩ := DiskCovering.N29.Lower.Classification.AnnularPrice.original_local D L coarse cap a pos m non nd orig
    have foot := loc.common
    rw [k'] at foot
    change 0≤Geometry.Basic.SignedAngle.value (Z s) (Z k)-Geometry.Basic.SignedAngle.value (Z s) (Z j) ∧
      Geometry.Basic.SignedAngle.value (Z s) (Z k)-Geometry.Basic.SignedAngle.value (Z s) (Z j)≤_+0
    rw [step,add_zero];exact ⟨(Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1,foot⟩

theorem ordinary_chart (T : Original D Q) (L : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (full : Q=Finset.univ \ positiveOwners d) (hb : (positiveOwners d).card=17)
    (a : Orientation D.labels) (pos : ∀ f,0<tripleArea d (a.val f)) (w : Slot→Fin n) (i : Slot)
    (non : w i∉positiveOwners d) (mem : rimTriple D hb w i∈D.labels.1) :
    let Z := scaled d
    let s := w i
    let j := ownerAt D hb i
    let k := ownerAt D hb (nextOwner i)
    let t := physical false (Z s) (Z j) (Z k)
    let p := decide (s∈neighbors D.labels.1 T.x)
    Inside (root .ordinary p p) t ∧ Edges t ∧ Extra .ordinary p p t := by
  exact ring_ordinary_chart (DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Original.toMarked T) L coarse cap full hb a pos w i non mem

theorem exclude_no_ear {fuel : Fuel} (cert : noEarRun fuel=true) (T : Original D Q)
    (L : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (full : Q=Finset.univ \ positiveOwners d) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (h : NoEarFailure D T hb P) : False := by
  obtain ⟨a,E,pos,bad⟩ := h
  rcases bad with ⟨i,fail,_⟩|⟨i,fail,_⟩
  · obtain ⟨box,geom,extra,m⟩ := shell_chart T L cap full i
    have ck := triggered cert .shell (decide (i∈T.marked)) (decide (finRotate 11 i∈T.marked)) (Or.inr rfl)
    have lower := run_sound box geom extra m fuel.outer ck
    rw [shell_price T L full a pos i] at fail
    exact (not_lt_of_ge lower) fail
  · have inQ : E.w i∈Q := (Finset.mem_filter.mp (P.vertex_set ▸ E.shell i)).1
    have non : E.w i∉positiveOwners d := outside_owners full inQ
    obtain ⟨box,geom,extra⟩ := ordinary_chart T L coarse cap full hb a pos E.w i non (E.side i)
    let p := decide (E.w i∈neighbors D.labels.1 T.x)
    have ck := triggered cert .ordinary p p (Or.inl ⟨rfl,rfl⟩)
    have lower := run_sound (l:=0) (y:=0) box geom extra (by intro e;cases e) fuel.outer ck
    simp [fee,tag] at lower
    rw [rim_price D a T L cap hb E.w i non (E.side i)] at fail
    exact (not_lt_of_ge lower) fail

def Missed (T : Original D Q) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) : Prop :=
  ∃ (a : Orientation D.labels) (ext : Residual.Twelve.Receiver.BridgeLeaf.Exterior D Q hb P), (∀ f,0<tripleArea d (a.val f)) ∧
    ((∃ i,shellNet a T i < -(tol 1:ℝ) ∧ ¬(i∈T.marked ∧ finRotate 11 i∈T.marked ∧
      Inside (address (root .shell true true) markedPath) (physical true (scaled d (T.o i))
        (scaled d (T.v i)) (scaled d (T.v (finRotate 11 i)))))) ∨
    ∃ i,rimNet a T hb ext.w i < -(tol 0:ℝ) ∧ ¬(ext.w i∉neighbors D.labels.1 T.x ∧
      (let t := physical false (scaled d (ext.w i)) (scaled d (ownerAt D hb i)) (scaled d (ownerAt D hb (nextOwner i)))
       Inside (address (root .ordinary false false) ordinaryPath) t ∨
       Inside (address (root .ordinary false false) ordinaryParentPath) t ∨
       Inside (address (root .ordinary false false) ordinaryCenteredPath) t)))

theorem missed (T : Original D Q) (L : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (full : Q=Finset.univ \ positiveOwners d) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (h : NoEarFailure D T hb P) : Missed T hb P := by
  obtain ⟨a,E,positive,alternatives⟩ := h
  refine ⟨a,E,positive,?_⟩
  rcases alternatives with ⟨i,violates,_⟩|⟨i,violates,_⟩
  · refine Or.inl ⟨i,violates,?_⟩
    rintro ⟨old,new,hit⟩
    obtain ⟨_,geo,ext,tax⟩ := shell_chart T L cap full i
    simp only [old,new,decide_true] at ext tax
    have price := run_sound hit geo ext tax 0 marked_address
    rw [shell_price T L full a positive i] at violates
    simp only [old,new,decide_true] at violates
    exact (not_lt_of_ge price) violates
  · refine Or.inr ⟨i,violates,?_⟩
    rintro ⟨nonmark,hit⟩
    have member : E.w i∈Q := (Finset.mem_filter.mp (P.vertex_set ▸ E.shell i)).1
    have non := outside_owners full member
    obtain ⟨_,geo,ext⟩ := ordinary_chart T L coarse cap full hb a positive E.w i non (E.side i)
    simp only [nonmark,decide_false] at ext
    let t := physical false (scaled d (E.w i)) (scaled d (ownerAt D hb i)) (scaled d (ownerAt D hb (nextOwner i)))
    have price : -(tol (tag .ordinary):ℝ)≤fee .ordinary false false t 0 0 := by
      rcases hit with base|parent|centered
      · exact run_sound base geo ext (by intro e;cases e) 0 ordinary_address
      · exact run_sound parent geo ext (by intro e;cases e) 3 ordinary_parent
      · exact Centered.sound centered (by intro e;cases e) ordinary_centered
    simp [fee,tag] at price
    rw [rim_price D a T L cap hb E.w i non (E.side i)] at violates
    exact (not_lt_of_ge price) (by simpa only [t,physical,signed,Bool.false_eq_true,ite_false,nonmark,decide_false] using violates)

def scheduled : Fuel := ⟨120,12,22⟩
end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain
