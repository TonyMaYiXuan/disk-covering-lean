module

public import DiskCovering.N29.Lower.B17.K10.SecondAtlasExit
public import DiskCovering.N29.Lower.B17.K10.Twin.AreaFrame
public import DiskCovering.N29.Lower.B17.K10.Single.Outer
meta import DiskCovering.N29.Lower.B17.K10.SecondAtlasExit
meta import DiskCovering.N29.Lower.B17.K10.Twin.AreaFrame
meta import DiskCovering.N29.Lower.B17.K10.Single.Outer

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Adjacent CompactGeometry Inner Pair RatioSector far outside shellR)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Basic (blend cross dot length length_nonneg length_sq sqNorm sqNorm_nonneg vsmul vsub)
open Geometry.Rod (orient)
open Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle B17Unit22.DeepCircle B17Unit22.SecondFrontier Geometry.Basic.OrthogonalPhase
open scoped BigOperators Classical Fin.NatCast

abbrev Node:=Fin 54
abbrev Face:=Fin 22
abbrev Core:=Fin 12
abbrev Slot10:=Fin 10
def shellNode (i : Slot10) : Node:=(10+i.val:Nat)
def coreNode (i : Core) : Node:=(10+i.val:Nat)
def ownerNode (i : Slot10) : Node:=(i.val:Nat)
def faceNode (i : Face) : Node:=(22+i.val:Nat)
def crossNode (i : Slot10) : Node:=(44+i.val:Nat)
def faceCore (f : Core) : Face:=Fin.castAdd 10 f
def faceSide (i : Slot10) : Face:=Fin.natAdd 12 i
def named (k : Cell) (f : Face) : Trio Node:=
  if f.val<12 then lift3 coreNode (corner k (f.val:Nat))
  else let j:Slot10:=(f.val-12:Nat);(shellNode (j+1),shellNode j,ownerNode j)
def nearLabel (swap : Bool) : Core:=if swap then 11 else 10
def farLabel (swap : Bool) : Core:=if swap then 10 else 11

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

def label (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (i : Node) : Fin n:=
  if i.val<10 then Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose (i.val:Nat) else sites C ((i.val-10:Nat):Core)
def originalFace (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (i : Face) := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.realizedFace C i
def deepSide (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (j : Slot10) (f : Core) : Prop:=
  (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1))∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.edges (corner C.key f) ∧
  (10∈verts (corner C.key f) ∨ 11∈verts (corner C.key f))

theorem node_index :
    (∀ j : Slot10,(ownerNode j).val<10 ∧ ((ownerNode j).val:Slot10)=j) ∧
    (∀ j : Core,10≤(coreNode j).val ∧ (coreNode j).val<22 ∧ (((coreNode j).val-10:Nat):Core)=j) ∧
    (∀ j : Face,22≤(faceNode j).val ∧ (faceNode j).val<44 ∧ (((faceNode j).val-22:Nat):Face)=j) ∧
    (∀ j : Slot10,44≤(crossNode j).val ∧ (((crossNode j).val-44:Nat):Slot10)=j) ∧
    (∀ f : Core,(faceCore f).val<12 ∧ ((faceCore f).val:Core)=f) ∧
    (∀ j : Slot10,¬(faceSide j).val<12 ∧ (((faceSide j).val-12:Nat):Slot10)=j) ∧
    ∀ k : Cell,∀ f : Face,∀ i∈verts (named k f),i.val<22:=by native_decide

theorem original_sites (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) :
    (∀ i : Slot10,label C (ownerNode i)=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose i) ∧
    ∀ f : Core,label C (coreNode f)=sites C f:=by
  exact ⟨fun j=>by rw [label,ite_eq_left (node_index.1 j).1,(node_index.1 j).2],
    fun j=>by rw [label,ite_eq_right (not_lt.mpr (node_index.2.1 j).1),(node_index.2.1 j).2.2]⟩

theorem face_at (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (f : Face) :
    (verts (named C.key f)).image (label C)=(originalFace C f).val:=by
  refine Fin.addCases (m:=12) (n:=10) (fun j=>?_) (fun j=>?_) f
  · simp [named,originalFace,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.realizedFace,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central,verts,lift3,(original_sites C).2]
  · have id (i : Slot10) : shellNode i=coreNode (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex i):=by rfl
    simp [named,originalFace,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.realizedFace,side,verts,id,(original_sites C).1,(original_sites C).2]

theorem global_scale (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) : (B17Unit22.DeepCircle.Q*r)^2≤1:=by
  have scaled : B17Unit22.DeepCircle.Q*r≤1:=(mul_le_mul_of_nonneg_left cap (by norm_num [B17Unit22.DeepCircle.Q])).trans (by norm_num [B17Unit22.DeepCircle.Q,Root.cap])
  simpa using (sq_le_sq₀ (mul_nonneg (by norm_num [B17Unit22.DeepCircle.Q]) M.covering.1) zero_le_one).mpr scaled

theorem transfer (b : Bool) (g : Fin n→Point) (t : Trio (Fin n)) :
    value (fun i=>reflected b (K11.Classification.SeventeenEleven.scaled g i)) t=directed b (value (DiskCovering.N29.Lower.Classification.OriginalArea.p g) t):=by
  have factor : (B18.Classification.Eighteen.Chord.q:ℝ)=(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) := by norm_num [B18.Classification.Eighteen.Chord.q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
  cases b <;> dsimp [directed,value,reflected,reflect,K11.Classification.SeventeenEleven.scaled,DiskCovering.N29.Lower.Classification.OriginalArea.p,orient,cross,vsub,vsmul] <;>
    rw [factor]; ring

/-- The raw slots 0--21 are actual supporters and sites, 22--43 are shared
Voronoi face witnesses, and 44--53 are crossings on the named shell edges. -/
structure Drawn (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) where
  swap : Bool
  direction : Bool
  T : DiskCovering.N29.Lower.Classification.Orientation D.labels
  positive : ∀ f,0<tripleArea d (T.val f)
  frame : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Frame D S
  V : Node→Point
  witnesses : ∀ f,V (faceNode f)=reflected direction (frame.center (originalFace C f))
  raw : ∀ i,i.val<22 → V i=reflected direction (rho d (label C i))
  near_far : Pair d D.labels.1 (sites C (nearLabel swap)) (sites C (farLabel swap))
  far_radius : length (scaled d (sites C (farLabel swap)))<(shellR:ℝ)
  leg : length (vsub (scaled d (sites C (nearLabel swap))) (scaled d (sites C (farLabel swap))))≤2
  compact : CompactGeometry D S (sites C (nearLabel swap)) (sites C (farLabel swap))
  sector : RatioSector D (sites C (nearLabel swap)) (sites C (farLabel swap))
  deep : S\shell S (positiveOwners d) D.labels.1={sites C (nearLabel swap),sites C (farLabel swap)}
  legs : ∀ f,∀ i∈verts (named C.key f),sqDist (V (faceNode f)) (V i)≤1 ∧
    ∀ j,j.val<22 → sqDist (V (faceNode f)) (V i)≤sqDist (V (faceNode f)) (V j)
  area : ∀ f,value V (named C.key f)=DiskCovering.N29.Lower.Classification.OriginalArea.area T d (originalFace C f).val
  crosses : ∀ j f,deepSide C j f →
    let z:=V (crossNode j)
    let a:=V (shellNode j)
    let h:=V (shellNode (j+1))
    let u:=V (faceNode (faceCore f))
    let v:=V (faceNode (faceSide j))
    length z=B17Unit22.SecondFrontier.boundary ∧ sqNorm z≤dot z v ∧ sqDist z a=sqDist z h ∧ sqDist z a≤1 ∧
    (∀ i,i.val<22 → sqDist z a≤sqDist z (V i)) ∧ ∃ t∈Set.Ioc (0:ℝ) 1,z=blend t v u

theorem direct (F:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Frame D S) (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) :
    ∀ (j:Slot10)(f:Core),shellPoint C j∈(coreFace C f).val → shellPoint C (j+1)∈(coreFace C f).val →
    (∃ x∈S\shell S (positiveOwners d) D.labels.1,x∈(coreFace C f).val) →
    cuts F (coreFace C f) (outsideFace C j) (shellPoint C j) (shellPoint C (j+1)):=by
  intro j f a b deep
  obtain ⟨x,h,hit⟩:=deep
  let o:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j
  have inRow : o∈(outsideFace C j).val := by simp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.verts,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.side,o]
  have owner : o∈positiveOwners d := by
    unfold o Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner
    rw [Zero.Classification.SeventeenTen.FanLength.ZeroSource.owner_at_pose]
    exact (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  apply crossing F _ _ (F.near_core _ x h hit) (F.near_owner _ o owner inRow).le
  intro i m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨a,by simp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.verts,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.side,shellPoint]⟩
  · obtain rfl:=List.mem_singleton.mp m
    exact ⟨b,by simp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.verts,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.side,shellPoint]⟩

theorem actual_with_frame (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (M : CappedMinimum 29 n r d)
    (A : Autonomous d m r D.labels S) (cap : r≤(Root.cap:ℝ)) (inner : Inner D S) (adj : Adjacent D S) :
    ∀ F : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Frame D S, ∃ W : Drawn C,W.frame=F:=by
  intro F
  have real:=direct F C
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  obtain ⟨b,sign⟩:=orient_all C A T
  obtain ⟨x,y,neq,deep,order,neighbor,far,compact,_,_,_,_,sector,_⟩:=adj
  have inside (j : Core) (h:10≤j.val) : sites C j∈S\shell S (positiveOwners d) D.labels.1:=(Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C inner j h).1
  have left:=inside 10 (by decide);have right:=inside 11 (by decide)
  rw [deep] at left right
  have inj:sites C 10≠sites C 11:=(sites C).injective.ne (by decide)
  have chosen : ∃ rev : Bool,sites C (nearLabel rev)=x ∧ sites C (farLabel rev)=y:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at left right
    rcases left with lx|ly <;> rcases right with rx|ry
    · exact (inj (lx.trans rx.symm)).elim
    · exact ⟨false,lx,ry⟩
    · exact ⟨true,rx,ly⟩
    · exact (inj (ly.trans ry.symm)).elim
  obtain ⟨rev,rx,ry⟩:=chosen
  have edge (j : Slot10) (f : Core) (hit : deepSide C j f) :
      cuts F (coreFace C f) (outsideFace C j) (shellPoint C j) (shellPoint C (j+1)):=by
    have ends {i k : Core} (mem : (i,k)∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.edges (corner C.key f)) : i∈verts (corner C.key f) ∧ k∈verts (corner C.key f):=by
      simp only [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.edges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at mem
      rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [verts]
    obtain ⟨i,k⟩:=ends hit.1
    apply real j f (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.central_label C f _ i) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.central_label C f _ k)
    rcases hit.2 with h|h
    · exact ⟨sites C 10,inside 10 (by decide),DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.central_label C f _ h⟩
    · exact ⟨sites C 11,inside 11 (by decide),DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.central_label C f _ h⟩
  classical
  let ix (j : Slot10) : Core:=if h:∃ f,deepSide C j f then h.choose else 0
  have only (j : Slot10) (f : Core) (h : deepSide C j f) : ix j=f:=by
    have ex : ∃ f,deepSide C j f:=⟨f,h⟩
    have unique : ∀(k:Cell)(j:Slot10)(u v:Core),(Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1))∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.edges (corner k u) →
        (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1))∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.edges (corner k v) → u=v:=by native_decide
    exact unique C.key j _ _ (by simpa only [ix,dite_eq_left ex] using ex.choose_spec.1) h.1
  let time (j : Slot10) : ℝ:=if h:deepSide C j (ix j) then (edge j _ h).choose else 0
  let z (j : Slot10):=blend (time j) (F.center (outsideFace C j)) (F.center (coreFace C (ix j)))
  let v (i : Node):=reflected b (if i.val<22 then rho d (label C i) else if i.val<44 then F.center (originalFace C ((i.val-22:Nat):Face)) else z ((i.val-44:Nat):Slot10))
  have site (i : Node) (hi:i.val<22) : v i=reflected b (rho d (label C i)):=by simp [v,hi]
  have wit (f:Face) : v (faceNode f)=reflected b (F.center (originalFace C f)):=by
    obtain ⟨lo,hi,ret⟩:=node_index.2.2.1 f;simp [v,not_lt.mpr lo,hi,ret]
  have crossAt (j:Slot10) : v (crossNode j)=reflected b (z j):=by
    obtain ⟨lo,ret⟩:=node_index.2.2.2.1 j
    simp [v,show ¬(crossNode j).val<22 by omega,not_lt.mpr lo,ret]
  have shell (j:Slot10) : v (shellNode j)=reflected b (rho d (shellPoint C j)):=by
    rw [show shellNode j=coreNode (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j) from rfl]
    rw [site _ (node_index.2.1 _).2.1,(original_sites C).2]
    rfl
  refine ⟨⟨rev,b,T,pos,F,v,wit,site,(by simpa only [rx,ry] using order),(by simpa only [rx,ry] using far),
    (by simpa only [rx,ry] using edge_legs D M.covering cap neighbor),(by simpa only [rx,ry] using compact),
    (by simpa only [rx,ry] using sector),(by simpa only [rx,ry] using deep),?_,?_,?_⟩,rfl⟩
  · intro f i mem
    have hit : label C i∈(originalFace C f).val:=face_at C f ▸ Finset.mem_image_of_mem _ mem
    obtain ⟨nearest,dist⟩:=F.nearest_paid (originalFace C f) _ hit
    rw [wit,site _ (node_index.2.2.2.2.2.2 C.key f _ mem),reflected_distance]
    exact ⟨dist.trans (global_scale M cap),fun j hj=>by rw [site _ hj,reflected_distance];exact nearest _⟩
  · intro f
    have scale_eq (i : Fin n) : rho d i = scaled d i := by
      have qeq : B17Unit22.DeepCircle.Q=(B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [B17Unit22.DeepCircle.Q,B18.Classification.Eighteen.Chord.q]
      simp only [rho,scaled,qeq]
    have cs (i:Core) : v (coreNode i)=reflected b (scaled d (sites C i)):=by rw [site _ (node_index.2.1 _).2.1,(original_sites C).2,scale_eq]
    have os (j:Slot10) : v (ownerNode j)=reflected b (scaled d (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j)):=by
      rw [site _ (lt_trans (node_index.1 j).1 (by decide)),(original_sites C).1,scale_eq]
    refine Fin.addCases (m:=12) (n:=10) (fun i=>?_) (fun j=>?_) f
    · have id:=node_index.2.2.2.2.1 i
      simpa [originalFace,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.realizedFace,named,faceCore,id,lift3,value,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central,cs] using (transfer b d (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.central C i)).trans (sign.core i)
    · have id:=node_index.2.2.2.2.2.1 j
      have sh (u:Slot10) : v (shellNode u)=reflected b (scaled d (sites C (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex u))):=cs (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex u)
      simpa [originalFace,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.realizedFace,named,faceSide,id,side,lift3,value,sh,os] using (transfer b d (side C j)).trans (sign.outside j)
  · intro j f live
    have id:=only j f live
    have ih : deepSide C j (ix j):=id.symm ▸ live
    have taken:= (edge j (ix j) ih).choose_spec
    have u : (edge j (ix j) ih).choose=time j:=by simp [time,ih]
    rw [u] at taken
    obtain ⟨tm,rad,sup,eq,paid⟩:=taken
    have cp : originalFace C (faceCore f)=coreFace C f:=by simp [originalFace,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.realizedFace,faceCore]
    have sp : originalFace C (faceSide j)=outsideFace C j:=by simp [originalFace,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.realizedFace,faceSide]
    change length (v _) = _ ∧ _;rw [crossAt,shell,shell,wit,wit,cp,sp]
    have dotR (a c : Point) : dot (reflected b a) (reflected b c)=dot a c:=by cases b <;> simp [reflected,reflect,dot]
    have normR (a : Point) : sqNorm (reflected b a)=sqNorm a:=by rw [←length_sq,reflected_length,length_sq]
    have blendR (a c : Point) (t:ℝ) : reflected b (blend t a c)=blend t (reflected b a) (reflected b c):=by cases b with
      | false => rfl
      | true =>
        ext <;> dsimp [reflected,reflect,blend]
        ring
    simp only [reflected_length,normR,dotR,reflected_distance]
    refine ⟨rad,sup,eq,(paid _ (by simp)).2.trans (global_scale M cap),?_,time j,tm,?_⟩
    · intro i hi;rw [site _ hi,reflected_distance];exact (paid _ (by simp)).1 _
    · simp [z,id,blendR]
theorem actual (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (M : CappedMinimum 29 n r d)
    (A : Autonomous d m r D.labels S) (cap : r≤(Root.cap:ℝ)) (inner : Inner D S) (adj : Adjacent D S) :
    Nonempty (Drawn C):=by
  obtain ⟨F⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.frame M cap adj
  obtain ⟨W,_⟩:=actual_with_frame C M A cap inner adj F
  exact ⟨W⟩

/-- The outward segment has just one intersection with the circle. -/
theorem same_crossing {u v : Point} {j t R : ℝ} (small : length u<R)
    (jp:0<j) (tp:0<t) (rj:length (blend j v u)=R) (rt:length (blend t v u)=R) : j=t:=by
  let a:=sqNorm (vsub v u)
  let b:=2*(dot u v-sqNorm u)
  have q (s:ℝ):length (blend s v u)^2=a*s^2+b*s+sqNorm u:=by
    rw [length_sq];dsimp [a,b,dot,vsub,sqNorm,blend];ring
  have atj:=q j;have att:=q t;rw [rj] at atj;rw [rt] at att
  have sr : sqNorm u<R^2:=by rw [←length_sq];exact (sq_lt_sq₀ (length_nonneg _) ((length_nonneg _).trans small.le)).mpr small
  have zero : (j-t)*(a*(j+t)+b)=0:=by nlinarith only [atj,att]
  rcases mul_eq_zero.mp zero with equal|sum
  · exact sub_eq_zero.mp equal
  · have non:0≤a:=sqNorm_nonneg _
    have js : j*(a*(j+t)+b)=0:=by rw [sum,mul_zero]
    nlinarith only [js,sr,atj,mul_nonneg (mul_nonneg non jp.le) tp.le]

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair
