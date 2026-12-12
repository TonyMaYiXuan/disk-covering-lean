module

public import DiskCovering.N29.Lower.B17.K10.Zero.JointRowData
meta import DiskCovering.N29.Lower.B17.K10.Zero.JointRowData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength («prefix» raw)
open Geometry.Basic (cross)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {g : Shell → Nat} {r : ℝ}
def basis (g : Shell→Nat) (t : Shell) : Slot:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g (t.val+1)
def outside (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (t : Shell) :=
  twice (shellPoint U (t+1)) (shellPoint U t) (owner U (basis g t))/2
def outsideO (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (i : Slot) :=
  twice (shellPoint U (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.support g i)) (owner U i) (owner U (i+1))/2
def complement (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) :=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (shellPoint U)+∑ t,outside U t

theorem split (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (last : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g 10=17) :
    complement P+∑ i,outsideO P i=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (owner P):=by
  let O:=owner P;let S:=shellPoint P
  let K:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g
  let start:=fun t : Shell=>(K t.val:Slot)
  let endAt:=fun t : Shell=>(K (t.val+1):Slot)
  let X:=fun t : Shell=>∑ i∈Finset.range (g t),twice (S t) (O ((K t.val+i:Nat):Slot)) (O (((K t.val+i:Nat):Slot)+1))
  let Y:=fun t : Shell=>twice (S (t+1)) (S t) (O (endAt t))
  have nxt (t : Shell) : K (t.val+1)=K t.val+g t:=by simp only [K,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix,Finset.sum_range_succ,Fin.cast_val_eq_self]
  have raw (t : Shell) : X t=(∑ i∈Finset.range (g t),cross (O ((K t.val+i:Nat):Slot)) (O (((K t.val+i:Nat):Slot)+1)))+
      cross (S t) (O (start t))-cross (S t) (O (endAt t)):=by
    have telescope (k : Nat) : (∑ i∈Finset.range k,twice (S t) (O ((K t.val+i:Nat):Slot)) (O (((K t.val+i:Nat):Slot)+1)))=
        (∑ i∈Finset.range k,cross (O ((K t.val+i:Nat):Slot)) (O (((K t.val+i:Nat):Slot)+1)))+
        cross (S t) (O ((K t.val):Slot))-cross (S t) (O ((K t.val+k:Nat):Slot)):=by
      induction k with
      | zero=>simp
      | succ k ih=>
        rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
        simp only [twice,Nat.add_succ,Nat.cast_succ]
        dsimp [cross];ring
    simpa only [X,start,endAt,nxt] using telescope (g t)
  have seam (t : Shell) : X t+Y t=(∑ i∈Finset.range (g t),cross (O ((K t.val+i:Nat):Slot)) (O (((K t.val+i:Nat):Slot)+1)))-
      cross (S t) (S (t+1))+cross (S t) (O (start t))-cross (S (t+1)) (O (start (t+1))):=by
    rw [raw];dsimp only [Y,twice];rw [show endAt t=start (t+1) from shells g last t];dsimp [cross];ring
  have circles : (∑ t : Shell,∑ i∈Finset.range (g t),cross (O ((K t.val+i:Nat):Slot)) (O (((K t.val+i:Nat):Slot)+1)))=
      ∑ i : Slot,cross (O i) (O (i+1)) :=by
    let f:=fun i : Nat=>cross (O (i:Slot)) (O ((i:Slot)+1))
    have h:=glue g f 10;rw [last] at h
    rw [←Fin.sum_univ_eq_sum_range (fun j : Nat=>∑ i∈Finset.range (g (j:Shell)),f (K j+i)) 10,
        ←Fin.sum_univ_eq_sum_range f 17] at h
    simpa only [K,f,Fin.cast_val_eq_self] using h
  have cancel : (∑ t : Shell,cross (S (t+1)) (O (start (t+1))))=∑ t : Shell,cross (S t) (O (start t)):=
    Equiv.sum_comp (Equiv.addRight (1:Shell)) (fun t=>cross (S t) (O (start t)))
  have net : (∑ t,(X t+Y t))=2*(area O-area S):=by
    simp_rw [seam];rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,circles,cancel]
    unfold area;ring

  have mono:Monotone K:=by apply monotone_nat_of_le_succ;intro i;dsimp only [K,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix];rw [Finset.sum_range_succ];omega
  have tag (t : Shell) (k : Nat) (small : k<g t) : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.support g ((K t.val+k:Nat):Slot)=t:=by
    let i : Slot:=((K t.val+k:Nat):Slot);let s:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.support g i
    have bound:=mono (show t.val+1≤10 by have h:=t.isLt;omega)
    change K 10=17 at last
    have iv:i.val=K t.val+k:=by change (K t.val+k)%17=_;apply Nat.mod_eq_of_lt;rw [nxt,last] at bound;omega
    have used:=(Finset.mem_filter.mp (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.supports g last i)).2
    change K s.val≤ i.val ∧ i.val<K (s.val+1) at used;rw [iv] at used
    change s=t
    apply Fin.ext;rcases lt_trichotomy t.val s.val with l|e|h
    · have f:=mono (show t.val+1≤s.val by omega);rw [nxt] at f;omega
    · exact e.symm
    · have f:=mono (show s.val+1≤t.val by omega);omega
  let z:=fun j : Nat=>2*outsideO P (j:Slot)
  have loc (t : Shell) : X t=∑ k∈Finset.range (g t),z (K t.val+k):=by
    apply Finset.sum_congr rfl;intro k mem;dsimp only [z,outsideO]
    rw [tag t k (Finset.mem_range.mp mem)];ring
  have total: (∑ t,X t)=∑ i : Slot,2*outsideO P i:=by
    simp_rw [loc]
    have h:=glue g z 10;rw [last] at h
    rw [←Fin.sum_univ_eq_sum_range (fun j : Nat=>∑ i∈Finset.range (g (j:Shell)),z (K j+i)) 10,←Fin.sum_univ_eq_sum_range z 17] at h
    simpa only [K,z,Fin.cast_val_eq_self] using h
  have sea (t : Shell) : Y t=2*outside P t:=by dsimp only [Y,outside,S,O,K,endAt,basis];ring
  rw [Finset.sum_add_distrib,total] at net;simp_rw [sea] at net;rw [←Finset.mul_sum,←Finset.mul_sum] at net
  unfold complement;linarith only [net]
theorem seam_cap (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (t : Shell) : outside U t≤(top:ℝ)*r^2:=by
  have trueFace:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.ss g t∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces g:=Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have eq:({Central.Classification.SeventeenCentral.Annular.sh (t+1),Central.Classification.SeventeenCentral.Annular.sh t,Central.Classification.SeventeenCentral.Annular.o (basis g t)}:Finset DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Site)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.ss g t:=by ext x;simp [basis,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.ss,or_left_comm]
  have f:=face U _ _ _ (eq.symm ▸ trueFace)
  change twice (shellPoint U (t+1)) (shellPoint U t) (owner U (basis g t))≤_ at f
  unfold outside;linarith only [f]
theorem complement_upper (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (prices : Costs U i) : complement U≤22*(top:ℝ)*r^2:=by
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>seam_cap U t)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  unfold complement;linarith only [prices.shell_bound,h]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum DiagramLabels Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (innerRows)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix
open Bridge.Classification.SeventeenBridgeCorner DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
def outerFace (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Slot):=
  (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.support (width C.cumulative p) j) j).map (indexAt C p)
theorem outer_real (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (z : origins D hb=∅) (j : Slot) : outerFace C p j∈D.labels.1:=by
  let g:=width C.cumulative p;let s:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.support g j
  apply DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.actual_faces C z p
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,Finset.mem_image.mpr ⟨j,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.supports g (full_turn C.cumulative p z).2 j,rfl⟩⟩)
theorem outer_injective (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) : Function.Injective (outerFace C p):=by
  intro i j same
  have eq:=Finset.map_injective (indexAt C p) same
  exact (by decide : ∀ i j : Slot,∀ u v : Central.Classification.SeventeenCentral.Annular.ShellSlot,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os u i=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os v j→i=j) i j _ _ eq
theorem partition (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (z : origins D hb=∅) (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) :
    D.labels.1=innerRows D ∪ Finset.univ.image (outerFace C p) ∧ Disjoint (innerRows D) (Finset.univ.image (outerFace C p)):=by
  let o:=fun j : Slot=>indexAt C p (Central.Classification.SeventeenCentral.Annular.o j)
  have own (i : Slot):o i∈positiveOwners d:=by
    rw [show o i=_ from owner_at_pose C p i];exact (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have inj:Function.Injective o:=(indexAt C p).injective.comp (by decide : Function.Injective Central.Classification.SeventeenCentral.Annular.o)
  have included:Finset.univ.image (outerFace C p)⊆outerRows D:=by
    intro f m;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp m
    refine Finset.mem_filter.mpr ⟨outer_real C p z i,?_⟩
    have both : ({o i,o (i+1)}:Finset (Fin n))⊆outerFace C p i∩positiveOwners d:=by
      intro v mem;rcases Finset.mem_insert.mp mem with rfl|other
      · exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨Central.Classification.SeventeenCentral.Annular.o i,by simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os],rfl⟩,own i⟩
      · obtain rfl:=Finset.mem_singleton.mp other
        exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨Central.Classification.SeventeenCentral.Annular.o (i+1),by simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os],rfl⟩,own _⟩
    have h:=Finset.card_le_card both
    rw [Finset.card_pair (inj.ne ((by decide : ∀ i : Slot,i≠i+1) i))] at h;omega
  have short:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  have eq:=Finset.eq_of_subset_of_card_le included (by rw [outer_count D hb C.patch A short,Finset.card_image_of_injective _ (outer_injective C p)];decide)
  rw [eq];refine ⟨?_,?_⟩
  · ext f
    simp only [innerRows,outerRows,B15.Classification.FifteenOuter.row,Finset.mem_filter,Finset.mem_union]
    constructor
    · intro hit
      rcases Nat.lt_trichotomy (f∩positiveOwners d).card 1 with zero|one|many
      · exact Or.inl (Or.inl ⟨hit,by omega⟩)
      · exact Or.inl (Or.inr ⟨hit,one⟩)
      · exact Or.inr ⟨hit,many⟩
    · rintro ((⟨hit,_⟩|⟨hit,_⟩)|⟨hit,_⟩) <;> exact hit
  · apply Finset.disjoint_left.mpr;intro f h k
    simp only [innerRows,outerRows,B15.Classification.FifteenOuter.row,Finset.mem_filter,Finset.mem_union] at h k;omega

theorem mirror_area (b : Bool) {K J : DiagramLabels n} (eq : J.1=K.1) (T : Orientation K) (V : Orientation J)
    (pos : ∀ f,0<tripleArea d (T.val f)) (other : ∀ f,0<tripleArea (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d) (V.val f)) {f : Finset (Fin n)} (hf : f∈K.1) :
    (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2*DiskCovering.N29.Lower.Classification.OriginalArea.raw V (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d) f=area T d f:=by
  let e:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d;let t:=V.val ⟨f,eq.symm ▸ hf⟩
  have vert : ({t.1,t.2.1,t.2.2}:Finset (Fin n))=f:=(V.property.1 ⟨f,eq.symm ▸ hf⟩).1
  have same:=area_three T pos (vert.symm ▸ hf)
  rw [vert] at same;rw [same,DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left (eq.symm ▸ hf)]
  change (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2*(orient (e t.1) (e t.2.1) (e t.2.2)/2)=
    |orient (DiskCovering.N29.Lower.Classification.OriginalArea.p d t.1) (DiskCovering.N29.Lower.Classification.OriginalArea.p d t.2.1) (DiskCovering.N29.Lower.Classification.OriginalArea.p d t.2.2)|/2
  have positive:0<orient (e t.1) (e t.2.1) (e t.2.2):=other ⟨f,eq.symm ▸ hf⟩
  have absEq:|orient (d t.1) (d t.2.1) (d t.2.2)|=orient (e t.1) (e t.2.1) (e t.2.2):=by
    cases b with
    | false=>exact abs_of_pos positive
    | true=>
      have flip:orient (e t.1) (e t.2.1) (e t.2.2)= -orient (d t.1) (d t.2.1) (d t.2.2):=by
        dsimp [e,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.sites,Geometry.Basic.OrthogonalPhase.reflect,orient,cross,vsub];ring
      rw [flip] at positive ⊢;exact abs_of_neg (by linarith)
  simp only [DiskCovering.N29.Lower.Classification.OriginalArea.p,scaled_orient,abs_mul,abs_of_nonneg (sq_nonneg (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)),absEq];ring
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum DiagramLabels Listed Orientation PairLabels PhysicalDiagram Rim positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (inner innerRows)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix
open Bridge.Classification.SeventeenBridgeCorner DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
theorem unit_area {K : DiagramLabels n} (T : Orientation K) {f : Finset (Fin n)} (hf : f∈K.1):
    DiskCovering.N29.Lower.Classification.OriginalArea.area T d f=(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2*DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f:=by
  rw [DiskCovering.N29.Lower.Classification.OriginalArea.area,DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left hf,dite_eq_left hf]
  simp only [tripleArea,DiskCovering.N29.Lower.Classification.OriginalArea.p,scaled_orient];ring

theorem original_areas (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (z : origins D hb=∅) (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r) (loc : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U) :
    ∃ T : Orientation D.labels,(∀ f,0<tripleArea d (T.val f)) ∧
      (∑ f∈innerRows D,DiskCovering.N29.Lower.Classification.OriginalArea.area T d f)=(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2*complement U ∧
      (∑ f∈D.labels.1,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U) ∧
      (∑ f∈innerRows D,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f)=complement U:=by
  let g:=width C.cumulative p;let b:=backwards C.cumulative.flip p;let e:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d
  let label:=indexAt C p;let o:=rimOrder label;let s:=fun i=>label (Central.Classification.SeventeenCentral.Annular.sh (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.support g i))
  obtain ⟨H,faces,border⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.actual_diagram D M cap b
  have L:CappedMinimum 29 n r e:=by
    cases eq : b with
    | false=>simpa [e,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers,eq] using M
    | true=>simpa [e,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers,eq] using DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum M
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M;obtain ⟨V,other⟩:=H.incidences.recurs.original_orientation L
  obtain ⟨_,list,_,sites,_⟩:=loc
  have listed:Listed (positiveOwners e) H.labels.2 o:=border.symm ▸ list
  have own (i : Slot) : label (Central.Classification.SeventeenCentral.Annular.o i)=o i:=by congr 1;exact (by decide : ∀ i : Slot,Central.Classification.SeventeenCentral.Annular.o i=site i.val) i
  have same (i : Slot) : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U i=e (o i):=by rw [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner,sites,own]
  have rim:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U)=(∑ edge∈H.labels.2,cross (e edge.1) (e edge.2)/2):=by
    unfold DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area;rw [←listed.2.2,PairLabels,Finset.sum_image (fun i _ j _ eq=>listed.1 (congrArg Prod.fst eq))]
    simp only [same,←Finset.sum_div];rfl
  have id (i : Slot) : outerFace C p i=({o i,o (i+1),s i}:Finset (Fin n)):=by
    simp only [outerFace,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.os,Finset.map_insert,Finset.map_singleton];rw [own,own]
  have area (i : Slot) : DiskCovering.N29.Lower.Classification.OriginalArea.raw V e (outerFace C p i)=outsideO U i:=by
    have truth:=faces.symm ▸ outer_real C p z i;rw [id] at truth
    have diff : o i≠o (i+1):=listed.1.ne ((by decide : ∀ i : Slot,i≠i+1) i)
    have non (j : Slot) : o j≠s i:=by
      rw [←own];exact label.injective.ne ((by decide : ∀ (j : Slot) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot),Central.Classification.SeventeenCentral.Annular.o j≠Central.Classification.SeventeenCentral.Annular.sh t) j _)
    rw [id,rim_raw V diff (non i) (non (i+1)) (listed.2.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) truth]
    simp only [outsideO,same,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint,sites];dsimp [s,orient,vsub,cross,twice];ring
  obtain ⟨all,dis⟩:=partition C p z M A hn coarse cap
  have sum:=raw_stokes V e;rw [faces,all,Finset.sum_union dis,Finset.sum_image (outer_injective C p).injOn,←rim] at sum
  simp_rw [area] at sum
  have net:=split U (full_turn C.cumulative p z).2
  have paid:(∑ f∈innerRows D,DiskCovering.N29.Lower.Classification.OriginalArea.raw V e f)=complement U:=by linarith only [sum,net]
  have conv : (∑ f∈innerRows D,DiskCovering.N29.Lower.Classification.OriginalArea.area T d f)=(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2*complement U:=by
    rw [←paid,Finset.mul_sum];apply Finset.sum_congr rfl;intro f mem
    have mf:f∈D.labels.1:=all ▸ Finset.mem_union_left _ mem
    exact (mirror_area b faces T V pos other mf).symm
  have sameRaw (f : Finset (Fin n)) (hf:f∈D.labels.1):DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f=DiskCovering.N29.Lower.Classification.OriginalArea.raw V e f:=by
    have q:=mirror_area b faces T V pos other hf
    rw [unit_area T hf] at q
    exact (mul_left_cancel₀ (show (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2≠0 by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]) q).symm
  have outer : (∑ f∈D.labels.1,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f)=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.owner U):=by
    calc
      _=∑ f∈D.labels.1,DiskCovering.N29.Lower.Classification.OriginalArea.raw V e f:=Finset.sum_congr rfl (fun f hf=>sameRaw f hf)
      _=_:=by rw [←faces,raw_stokes,rim]
  have inner:(∑ f∈innerRows D,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f)=complement U:=by
    rw [←paid];apply Finset.sum_congr rfl;intro f hf
    exact sameRaw f (all ▸ Finset.mem_union_left _ hf)
  exact ⟨T,pos,conv,outer,inner⟩
theorem inner_price (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (z : origins D hb=∅) (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r) (loc : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U) :
    (253/10:ℝ)*(Root.cap:ℝ)^2<complement U:=by
  obtain ⟨T,pos,conv,_,_⟩:=original_areas C p z M A hn coarse cap U loc
  have low:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.lower_area D M A C.patch hb hn coarse cap T pos 0 (by simp [z])
  rw [conv] at low
  have target_eq : (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.target.get 0:ℝ)=253/10 := by
    change ((253/10 : ℚ):ℝ)=253/10
    norm_num
  rw [target_eq] at low
  have slack : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2*((253/10:ℝ)*(Root.cap:ℝ)^2)<253/10:=by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q,Root.cap]
  exact (mul_lt_mul_iff_of_pos_left (show 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2 by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q])).mp (slack.trans low)
theorem shell_price {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (low : (253/10:ℝ)*(Root.cap:ℝ)^2<complement U) :
    (253/10-10*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:ℝ))*(Root.cap:ℝ)^2<DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U):=by
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>seam_cap U t)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  have sq:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr cap 2) (show 0≤10*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top:ℝ) by norm_num [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.top])
  dsimp only [complement] at low;linarith only [h,low,sq]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (choose «prefix»)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm unitDisk_iff vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver Residual.Receiver00 Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B17Unit22.SwitchMatrix
open scoped Classical BigOperators Fin.NatCast
noncomputable section
abbrev Site:=Fin 27
abbrev Face:=Fin 27
abbrev Node:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.Node
abbrev Shell:=Central.Classification.SeventeenCentral.Annular.ShellSlot
variable {r : ℝ} {g : Shell → Nat}
abbrev Tag:=Site×Site×Site
def O (j : Slot) : Site:=Fin.castAdd 10 j
def S (j : Shell) : Site:=Fin.natAdd 17 j
def tip (t : Tag) (k : Fin 3) : Site:=![t.1,t.2.1,t.2.2] k
def label (j : Site) : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Site:=Fin.castAdd 2 j
def vertices (t : Tag) : Finset DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Site:={label t.1,label t.2.1,label t.2.2}
def visit (g : Shell→Nat) :=((List.finRange 10).flatMap (fun j=>
    ((List.range (g j)).map fun k=>let i:Slot:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.prefix g j.val+k;(O i,O (i+1),S j))++
      [(S (j+1),S j,O (basis g j))])).toArray
def rows (g : Shell→Nat) (j : Face) :=(visit g).getD j.val (0,0,0)
def named (g : Shell→Nat) :=(visit g).size=27 ∧ ∀ j : Face,vertices (rows g j)∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces g
instance (g : Shell→Nat):Decidable (named g):=by unfold named;infer_instance
def physical (j : Site) : Node:=⟨17+j.val,by omega⟩
def witness (j : Face) : Node:=⟨44+j.val,by omega⟩
def hand (j : Slot) : Node:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.oa j
def address (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) :=((directory.getD (i.val/24) 0) >>> (10*(i.val%24)))%1024
def coin (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (k : Fin 420) : Int:=
  let idx := address i - 1
  let step := weights.getD idx 0
  if k.val < 332 then
    ((credits.getD (idx * 332 + k.val) 0 * step : Nat) : Int)
  else
    signeds.getD (idx * 88 + (k.val - 332)) 0 * (step : Int)
theorem unsigned (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (k : Fin 420) (bound : k.val<332) : 0≤coin i k:=by simp only [coin,ite_eq_left bound];positivity
theorem index_bound : weights.size=762 ∧ ∀ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=3↔0<address i ∧ address i≤weights.size:=by native_decide

theorem tags (t : Tag) (j : Fin 3) : label (tip t j)∈vertices t:=by fin_cases j <;> simp [tip,vertices]
structure Placement (g : Shell→Nat) (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) where
  z : Node→Point
  hands : ∀ j,z (hand j)=U.points j.val
  sites : ∀ j,z (physical j)=U.sites (label j)
  auxiliary : z DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.aux=(0,0)
  face_rods : ∀ j k,sqDist (z (witness j)) (z (physical (tip (rows g j) k)))≤r^2
  equal_rods : ∀ j k,sqDist (z (witness j)) (z (physical (tip (rows g j) k)))=
    sqDist (z (witness j)) (z (physical (tip (rows g j) 0)))
  inside : ∀ j,sqNorm (z j)≤1
theorem place (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (ok : named g) : Nonempty (Placement g U):=by
  have used (j : Face):=U.witnesses _ (ok.2 j)
  choose w inside legs equal using used
  let z:=fun n : Node=>if a:n.val<17 then U.points n.val else if b:n.val<44 then U.sites (label ⟨n.val-17,by omega⟩)
        else if c:n.val<71 then w ⟨n.val-44,by omega⟩ else (0,0)
  have sites (j : Site) : z (physical j)=U.sites (label j):=by simp [z,physical,show ¬17+j.val<17 by omega,show 17+j.val<44 by omega]
  have centers (j : Face) : z (witness j)=w j:=by
    simp [z,witness,show ¬44+j.val<17 by omega,show ¬44+j.val<44 by omega,show 44+j.val<71 by omega]
  refine ⟨⟨z,fun j=>by simp [z,hand,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.oa,Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor,j.isLt],sites,by norm_num [z,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.aux],?_,?_,?_⟩⟩
  · intro j k;rw [centers,sites];simpa only [length_sq,sqNorm,vsub,sqDist] using pow_le_pow_left₀ (length_nonneg _) (legs j _ (tags _ k)) 2
  · intro j k;rw [centers,sites,sites];exact equal j _ (tags _ k) _ (tags _ 0)
  · intro i
    dsimp only [z]
    split
    next h=>exact (U.winding.unit_length ⟨i.val,h⟩).le
    next h=>
      split
      next h'=>exact (unitDisk_iff _).mp (U.centers_in_disk _)
      next h'=>
        split
        next h''=>exact (unitDisk_iff _).mp (inside _)
        next h''=>norm_num [sqNorm]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
structure SiteCosts (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) : Prop where
  balanced : ∀ j : Slot,sqDist (U.points j.val) (U.sites (Central.Classification.SeventeenCentral.Annular.o j))=sqDist (U.points j.val) (U.sites (Central.Classification.SeventeenCentral.Annular.o (j+1)))
  walls : ∀ j : Site,sqNorm (U.sites (label j))≤1-(10/49:ℝ)^2
  owner_radius : ∀ j : Slot,(1-(Root.cap:ℝ))^2≤sqNorm (U.sites (Central.Classification.SeventeenCentral.Annular.o j))
  shell_radius : ∀ t : Shell,(1-3*(Root.cap:ℝ))^2≤sqNorm (U.sites (Central.Classification.SeventeenCentral.Annular.sh t))
theorem site_costs (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r) (loc : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U) : SiteCosts U:=by
  let b:=backwards C.cumulative.flip p;let e:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d;let o:=rimOrder (indexAt C p)
  have L:CappedMinimum 29 n r e:=by
    cases eq : b with
    | false=>simpa [e,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers,eq] using M
    | true=>simpa [e,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers,eq] using DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum M
  obtain ⟨t,_,family,sites,hands⟩:=loc
  have owner (j : Slot) : indexAt C p (Central.Classification.SeventeenCentral.Annular.o j)=o j:=by congr 1;exact (by decide : ∀ j : Slot,Central.Classification.SeventeenCentral.Annular.o j=site j.val) j
  have zero (x : Point) : vsub x (0,0)=x := by simp [vsub]
  have low (j : Slot) : 1-r≤length (U.sites (Central.Classification.SeventeenCentral.Annular.o j)):=by
    have one:length (U.points j.val)=1:=by rw [length,U.winding.unit_length j,Real.sqrt_one]
    have tri:=length_vsub_triangle (U.points j.val) (U.sites (Central.Classification.SeventeenCentral.Annular.o j)) (0,0)
    rw [zero,zero,one] at tri
    linarith only [tri,U.tips j (Central.Classification.SeventeenCentral.Annular.o j) (Or.inl rfl)]
  refine ⟨?_,?_,?_,?_⟩
  · intro j;rw [hands,sites,sites,owner,owner];exact (family.closed_arcs.switch_incidence L.covering j).2.1
  · intro j;rw [sites];have h:=L.radial_wall (indexAt C p (label j));have w:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10/49) coarse 2;linarith only [h,w]
  · intro j;rw [←length_sq];exact pow_le_pow_left₀ (by norm_num [Root.cap]) (by linarith only [low j,cap]) 2
  · intro t;let j:=basis (width C.cumulative p) t
    have face:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.ss (width C.cumulative p) t∈DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces (width C.cumulative p):=Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
    have adj:=U.edges (Central.Classification.SeventeenCentral.Annular.o j) (Central.Classification.SeventeenCentral.Annular.sh t) (Or.inr ⟨_,face,by simp [j,basis,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.ss],by simp [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.ss]⟩)
    have tri:=length_vsub_triangle (U.sites (Central.Classification.SeventeenCentral.Annular.o j)) (U.sites (Central.Classification.SeventeenCentral.Annular.sh t)) (0,0)
    rw [zero,zero] at tri
    rw [←length_sq];apply pow_le_pow_left₀ (by norm_num [Root.cap]);linarith only [tri,adj,low j,cap]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows
