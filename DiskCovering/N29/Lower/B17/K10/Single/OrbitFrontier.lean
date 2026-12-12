module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitPhysical
public import DiskCovering.N29.Lower.B17.K10.SecondAreaSign
meta import DiskCovering.N29.Lower.B17.K10.Single.OrbitPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Frontier
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (EarOffset word)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.Geometry.Basic (blend dot length length_sq sqNorm vadd vsmul vsub)
open DiskCovering.Geometry.Radial (length_vsmul_nonneg sqDist_vsmul)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondFrontier
open DiskCovering.Geometry.Basic.OrthogonalPhase DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical Fin.NatCast
noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {S : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover} {E : EarOffset (origins D hb) C.frame C.cumulative}
variable {p : Central.Classification.SeventeenCentral.Catalog.Pose}

def reciprocal (b : Bool) (z : Point) := reflected b (vsmul (1/B17Unit22.DeepCircle.Q) z)
theorem radial (b : Bool) (z : Point):length (reciprocal b z)=length z/B17Unit22.DeepCircle.Q:=by
  rw [reciprocal,reflected_length,length_vsmul_nonneg _ _ (by norm_num)];ring
theorem norm (b : Bool) (z : Point):sqNorm (reciprocal b z)=sqNorm z/B17Unit22.DeepCircle.Q^2:=by
  rw [←length_sq,radial,div_pow,length_sq]
theorem distance (b : Bool) (x y : Point):sqDist (reciprocal b x) (reciprocal b y)=sqDist x y/B17Unit22.DeepCircle.Q^2:=by
  rw [reciprocal,reciprocal,reflected_distance,sqDist_vsmul];ring
theorem gram (b : Bool) (x y : Point):dot (reciprocal b x) (reciprocal b y)=dot x y/B17Unit22.DeepCircle.Q^2:=by
  cases b <;> dsimp [reciprocal,reflected,reflect,vsmul,dot,B17Unit22.DeepCircle.Q] <;> ring
theorem linear (b : Bool) (t : ℝ) (x y : Point):reciprocal b (blend t x y)=blend t (reciprocal b x) (reciprocal b y):=by
  cases b <;> apply Prod.ext <;> dsimp [reciprocal,blend,vadd,reflected,reflect,vsmul,Prod.fst,Prod.snd] <;> ring
theorem source (b : Bool) (j : Fin n):reciprocal b (rho d j)=centers b d j:=by
  cases b <;> apply Prod.ext <;> dsimp [reciprocal,rho,centers,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.sites,reflected,reflect,vsmul,B17Unit22.DeepCircle.Q] <;> ring

def atlasIndex (c p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Fin 10) := recover c (act p j)
def networkIndex (c p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Fin 10) := recover p (act c j)
theorem stations : (∀ c p j,atlasIndex c p (networkIndex c p j)=j) ∧
    (∀ c p j,Central.Classification.SeventeenCentral.Catalog.permute p (Fin.castAdd 2 j)=Central.Classification.SeventeenCentral.Catalog.permute c (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (atlasIndex c p j))) :=
  by native_decide

def originalFace (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (E : EarOffset (origins D hb) C.frame C.cumulative)
    (p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Fin 39) := (Central.Classification.SeventeenCentral.SourceRods.row (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p) j).map (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.labels C E p)
/-- Each multi-owner face is identified by its owner edge, each one-owner face by
its shell edge, and each central face by the full central triple. -/
def signature (f : Finset (Fin 29)) :=
  let a:=f.filter (fun v=>v.val<17)
  if 2≤a.card then ((0:Nat),a) else if a.card=1 then (1,f.filter (fun v=>17≤v.val)) else (2,f)

def modelFace (k : Fin 471) (j : Fin 39) (a : Fin 10) (b : Fin 17) : Finset (Fin 29) :=
  let i:=j.val
  if i<17 then
    if i=0 then {Central.Classification.SeventeenCentral.SourceRods.site 0,Central.Classification.SeventeenCentral.SourceRods.site 1,Central.Classification.SeventeenCentral.SourceRods.site 2}
    else if i=1 then {Central.Classification.SeventeenCentral.SourceRods.shellAt a.val,Central.Classification.SeventeenCentral.SourceRods.site 0,Central.Classification.SeventeenCentral.SourceRods.site 2}
    else {Central.Classification.SeventeenCentral.SourceRods.site i,Central.Classification.SeventeenCentral.SourceRods.site ((i+1)%17),Central.Classification.SeventeenCentral.SourceRods.shellAt a.val}
  else if i<27 then
    {Central.Classification.SeventeenCentral.SourceRods.shellAt (i-17),Central.Classification.SeventeenCentral.SourceRods.shellAt (i-17+1),Central.Classification.SeventeenCentral.SourceRods.site b.val}
  else Central.Classification.SeventeenCentral.SourceRods.row ⟨k,true,0,#[]⟩ j

theorem identifiers :
    (∀ j : Fin 27,∀ a b,signature (modelFace 0 (Fin.castAdd 12 j) a b)=signature (modelFace 0 (Fin.castAdd 12 j) 0 0)) ∧
    (∀ k : Fin 471,Function.Injective (fun j=>signature (modelFace k j 0 0))) := by native_decide

theorem row_id (w : Central.Classification.SeventeenCentral.SourceRods.Word) (single : w.single=true) (j : Fin 39) :
    signature (Central.Classification.SeventeenCentral.SourceRods.row w j)=signature (modelFace w.shape j 0 0) := by
  by_cases pre:j.val<27
  · let id:Fin 27:=⟨j.val,pre⟩
    have same:Fin.castAdd 12 id=j:=Fin.ext rfl
    have shift (a:Fin 10) (b:Fin 17) : signature (modelFace w.shape j a b)=signature (modelFace w.shape j 0 0):=by
      have num:=identifiers.1 id a b;rw [same] at num
      simpa only [modelFace,ite_eq_left pre] using num
    by_cases first:j.val<17
    · let a : Fin 10:=if j.val=1 then w.ear else ((w.ear.val+(Central.Classification.SeventeenCentral.SourceRods.turnAt w j.val).getD 0):Nat)
      have «matches»:Central.Classification.SeventeenCentral.SourceRods.row w j=modelFace w.shape j a 0:=by
        by_cases z:j.val=0
        · simp [Central.Classification.SeventeenCentral.SourceRods.row,modelFace,z,single]
        by_cases o:j.val=1
        · simp [Central.Classification.SeventeenCentral.SourceRods.row,modelFace,o,single,a]
        · simp [Central.Classification.SeventeenCentral.SourceRods.row,modelFace,first,z,o,single,a,Central.Classification.SeventeenCentral.SourceRods.shellAt,Fin.val_add,Fin.val_natCast]
      rw [«matches»,shift]
    · let t:=(j.val-17+10-w.ear.val)%10
      let z:=Central.Classification.SeventeenCentral.SourceRods.read w ((t+1)%10)
      let b:Fin 17:=⟨(z%17).toNat,by have bound:=Int.emod_lt_of_pos z (by decide : (0:Int)<17);omega⟩
      have hit:Central.Classification.SeventeenCentral.SourceRods.row w j=modelFace w.shape j 0 b:=by
        simp [Central.Classification.SeventeenCentral.SourceRods.row,modelFace,first,pre,single,Central.Classification.SeventeenCentral.SourceRods.ownerAtCut,b,t,z]
      rw [hit,shift]
  · have first:¬j.val<17:=by omega
    simp [modelFace,Central.Classification.SeventeenCentral.SourceRods.row,pre,first]

theorem rows_injective (w : Central.Classification.SeventeenCentral.SourceRods.Word) (single : w.single=true) : Function.Injective (Central.Classification.SeventeenCentral.SourceRods.row w):=by
  intro i j equal
  apply identifiers.2 w.shape
  change signature (modelFace w.shape i 0 0)=signature (modelFace w.shape j 0 0)
  rw [←row_id w single i,←row_id w single j,equal]

structure Aligned (F : Frame D S) (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover)
    (E : EarOffset (origins D hb) C.frame C.cumulative) (p : Central.Classification.SeventeenCentral.Catalog.Pose) where
  H : PhysicalDiagram (centers (oriented C.cumulative p) d) (marks (oriented C.cumulative p) m) r
  layout : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout H (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p)
  drawn : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn layout
  labels_at : layout.label=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.labels C E p
  faces_at : ∀ j,originalFace C E p j∈D.labels.1
  centers_at : ∀ j : Fin 39,drawn.points (46+j.val)=reciprocal (oriented C.cumulative p) (F.center ⟨_,faces_at j⟩)

theorem original (C : Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (E : EarOffset (origins D hb) C.frame C.cumulative) (ok : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words) (p : Central.Classification.SeventeenCentral.Catalog.Pose)
    (agree : Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) (F : Frame D S) : Nonempty (Aligned F C E p) := by
  let b:=oriented C.cumulative p
  obtain ⟨H,faces,_,G,labels_at⟩:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.geometry C M cap E ok p agree
  have ori (j : Fin 39):originalFace C E p j∈D.labels.1:=by
    have hj:=G.faces j;rw [faces,labels_at] at hj;exact hj
  let fc:=fun j=>F.center ⟨_,ori j⟩
  let w:=fun j=>reciprocal b (fc j)
  have disk (j):sqNorm (w j)≤1:=by
    rw [show sqNorm (w j)=sqNorm (fc j)/B17Unit22.DeepCircle.Q^2 from norm b _]
    exact (div_le_one (by norm_num : (0:ℝ)<B17Unit22.DeepCircle.Q^2)).mpr (F.inside _)
  have legs (j : Fin 39) (v : Fin 29) (mem:v∈Central.Classification.SeventeenCentral.SourceRods.row (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p) j):
      length (vsub (w j) (centers b d (G.label v)))≤r:=by
    apply length_le_radius_of_sqDist_le M.covering.1
    rw [labels_at,←source b]
    have pay:=(F.nearest_paid ⟨_,ori j⟩ (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.labels C E p v) (Finset.mem_map_of_mem _ mem)).2
    change sqDist (reciprocal b (fc j)) (reciprocal b _)≤_
    rw [distance]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<B17Unit22.DeepCircle.Q^2)).mpr
    rw [mul_pow] at pay
    simpa only [mul_comm] using pay
  have minH : CappedMinimum 29 n r (centers b d):=by cases eq:b with
    | false=>exact M
    | true=>exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum M
  obtain ⟨P,rows⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.draw_using G minH w disk legs
  exact ⟨⟨H,G,P,labels_at,ori,rows⟩⟩

variable {F : Frame D S}
theorem all_faces (U : Aligned F C E p) (hn : n=29) :
    Finset.univ.image (originalFace C E p)=D.labels.1 := by
  have inject:Function.Injective (originalFace C E p):=
    (Finset.map_injective (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.labels C E p)).comp (rows_injective (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.sheetAt C E p) rfl)
  apply Finset.eq_of_subset_of_card_le
  · intro f mem;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp mem;exact U.faces_at j
  · have count:=D.incidences.face_count
    change D.labels.1.card+(positiveOwners d).card+2=2*n at count
    rw [Finset.card_image_of_injective _ inject,Finset.card_univ,Fintype.card_fin];omega

theorem witness (U : Aligned F C E p) (hn : n=29) (f : {v // v∈D.labels.1}) :
    ∃ j : Fin 39,originalFace C E p j=f.val ∧
        U.drawn.points (46+j.val)=reciprocal (oriented C.cumulative p) (F.center f) := by
  have mem : f.val ∈ Finset.univ.image (originalFace C E p) :=
    (congrArg (fun rows : Finset (Finset (Fin n)) => f.val∈rows) (all_faces U hn)).mpr f.property
  obtain ⟨j,_,same⟩:=Finset.mem_image.mp mem
  refine ⟨j,same,?_⟩
  rw [U.centers_at j,show (⟨originalFace C E p j,U.faces_at j⟩ : {v // v∈D.labels.1})=f from Subtype.ext same]

theorem endpoints (U : Aligned F C E p) (j : Fin 10) :
    U.drawn.points (34+j.val)=reciprocal (oriented C.cumulative p) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.circleSites C (atlasIndex C.pose p j)) := by
  let i:=Central.Classification.SeventeenCentral.Annular.sh j
  have nat : 17+i.val=34+j.val:=by dsimp [i,Central.Classification.SeventeenCentral.Annular.sh,Central.Classification.SeventeenCentral.Annular.inner];omega
  dsimp only [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.circleSites,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.scaledSite]
  rw [←nat,U.drawn.sites,U.labels_at,source]
  change centers _ d (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.labels C E p (Central.Classification.SeventeenCentral.Annular.inner (Fin.castAdd 2 j)))=centers _ d _
  rw [true_inner_label]
  change centers _ d (C.labels.core (Central.Classification.SeventeenCentral.Catalog.permute p (Fin.castAdd 2 j)))=
    centers _ d (C.labels.core (Central.Classification.SeventeenCentral.Catalog.permute C.pose _))
  rw [stations.2]

def point (W : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding F C) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (i : Fin W.row.walk.length) :=
  reciprocal (oriented C.cumulative p) (W.point i)
theorem cut (U : Aligned F C E p) (W : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding F C) (i : Fin W.row.walk.length):
    let e:=W.row.walk.get i
    let b:=oriented C.cumulative p
    let x:=point W p i
    let outer:=reciprocal b (F.center (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.realizedFace C e.outer))
    let inner:=reciprocal b (F.center (coreFace C e.inner))
    length x=B17Unit22.SecondFrontier.boundary/B17Unit22.DeepCircle.Q ∧ sqNorm x≤dot x outer ∧
     (∃ t∈Set.Ioc (0:ℝ) 1,x=blend t outer inner) ∧
     ∀ j∈[e.a,e.b],length (vsub x (U.drawn.points (34+(networkIndex C.pose p j).val)))≤r := by
  let e:=W.row.walk.get i;let b:=oriented C.cumulative p
  obtain ⟨t,tm,mix,tangent,_,near⟩:=W.cut i
  refine ⟨(radial b _).trans (by rw [W.onCircle]),?_,⟨t,tm,?_⟩,?_⟩
  · dsimp only [point];rw [norm,gram];exact div_le_div_of_nonneg_right tangent (sq_nonneg _)
  · dsimp only [point];rw [mix,linear]
  · intro j jm
    have neighbors : j=e.a ∨ j=e.b := by
      change j∈[e.a,e.b] at jm
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using jm
    have site : shellPoint C j∈[shellPoint C e.a,shellPoint C e.b]:=by
      rcases neighbors with eq|eq <;> simp [eq]
    have pay:=(near _ site).2
    apply length_le_radius_of_sqDist_le (show 0≤r from cover.1)
    rw [endpoints U,stations.1]
    change sqDist (reciprocal b _) (reciprocal b _)≤r^2
    rw [distance];apply (div_le_iff₀ (by norm_num : (0:ℝ)<B17Unit22.DeepCircle.Q^2)).mpr
    rw [mul_pow] at pay
    change sqDist (W.point i) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.circleSites C j)≤B17Unit22.DeepCircle.Q^2*r^2 at pay
    rwa [mul_comm]

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Frontier
