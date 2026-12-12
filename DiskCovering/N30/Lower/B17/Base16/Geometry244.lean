module

public import DiskCovering.N30.Lower.B16.K11.SectorData
meta import DiskCovering.N30.Lower.B16.K11.SectorData
public import DiskCovering.N30.Lower.B17.Base16.Geometry002
meta import DiskCovering.N30.Lower.B17.Base16.Geometry002
public import DiskCovering.N30.Lower.B17.Base16.Geometry215
meta import DiskCovering.N30.Lower.B17.Base16.Geometry215
public import DiskCovering.N30.Lower.B17.Base16.Geometry216
meta import DiskCovering.N30.Lower.B17.Base16.Geometry216
public import DiskCovering.N30.Lower.B17.Base16.Geometry221
meta import DiskCovering.N30.Lower.B17.Base16.Geometry221
public import DiskCovering.N30.Lower.B17.Base16.Geometry243
meta import DiskCovering.N30.Lower.B17.Base16.Geometry243
public import DiskCovering.N30.Lower.B17.Base16.LedgerFast
meta import DiskCovering.N30.Lower.B17.Base16.LedgerFast
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Rows
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Rows

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z shell deep decode)
open scoped BigOperators Fin.NatCast
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=11)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels (slot)

def shellMove (g:I) (b:Bool) (j:I) := g+(if b then -j else j)
def widthOf (quad : Bool) : I := if quad then 3 else 2

def shellArc (i : I) (quad : Bool) : List I :=
  (List.range ((widthOf quad).val+1)).map (fun j : ℕ=>i+(↑j:I))

def arcRoot (g : I) (b : Bool) (i : I) (quad : Bool) :=
  shellMove g b (if b then i+widthOf quad else i)

theorem moved_arc : ∀(g : I) (b : Bool) (i : I) (quad : Bool),
    let d:=arcRoot g b i quad
    let k:=widthOf quad
    let v:=shellMove g b
    (d=if b then v (i+k) else v i) ∧
    (d+k=if b then v i else v (i+k)) ∧
    (shellArc i quad).map v=(if b then (shellArc d quad).reverse else shellArc d quad) := by
  native_decide

def star (k:Fin 2297) (z:Z):=(decode k).filter (fun f=>z∈f)
def valence (k:Fin 2297) (w:I→ℕ) (z:Z) := (star k z).card+(if h:z.val<11 then w ⟨z.val,h⟩+2 else 0)
def word (s:I) (n:ℕ) (j:I):=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full ((slot s n j).cast hk.symm)

structure Admitted (k:Fin 2297) (w:I→ℕ) : Prop where
  total : (∑j:I,w j)=16
  ceiling : ∀j,w j≤3
  floor : ∀j:Z,4≤valence k w j
  separated : ∀f∈decode k,∀i j:Z,i≠j → i∈f → j∈f → valence k w i=4 → valence k w j≠4
  chord : ∀f∈decode k,∀(i:I)(quad:Bool),shell i∈f → shell (i+widthOf quad)∈f → ((shellArc i quad).map w).sum≤5
  starBudget : ∀A:Finset Z,
    (∀i∈A,∀j∈A,i≠j → ∀f∈decode k,i∈f → j∉f) →
    (∑i∈A,Individual.MinimumPlacement.siteCredit (valence k w i))≤4387
theorem shell_card (a : Fin P.size) :
    ((DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q).filter (fun f=>P.vertex a∈f)).card=
      (DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.physical M P T a).length-1 := by
  let F:=DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.physical M P T a
  let verts:=fun i:Fin (F.length-1)=>(F.face i).val
  have eq : Finset.univ.image verts=(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q).filter (fun f=>P.vertex a∈f) := by
    ext f
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(F.face i).property,F.face_allowed i⟩,
        by change P.vertex a∈(F.face i).val;rw [F.face_vertices];simp⟩
    · intro h
      obtain ⟨c,inc⟩:=Finset.mem_filter.mp h
      let g : M.diagram.Face:=⟨f,(Finset.mem_filter.mp c).1⟩
      obtain ⟨i,eq⟩:=F.face_complete g (Finset.mem_filter.mp c).2 inc
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val eq⟩
  have inj : Function.Injective verts:=Subtype.val_injective.comp F.face.injective
  rw [←eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

include T in
theorem paid (hm : M.diagram.m=30) (hb : M.diagram.B=16) {s i : I} {p : ℕ} (quad : Bool)
    (link : VoronoiAdjacent M.diagram.center (site M P hk (slot s p i)) (site M P hk (slot s p (i+widthOf quad)))) :
    ((shellArc i quad).map (word M P T hk s p)).sum≤5 := by
  let b:=decide ((p/6)%2=1)
  let g : I := s+⟨(p/12)%11,Nat.mod_lt _ (by decide)⟩
  let d:=arcRoot g b i quad
  let k:=widthOf quad
  let w:=fun j:I=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (j.cast hk.symm)
  obtain ⟨u,v,t⟩:=moved_arc g b i quad
  have same : shellMove g b=slot s p := by
    funext j
    by_cases h:(p/6)%2=1 <;> simp [shellMove,g,b,ElevenOriginalModels.slot,h]
  rw [same] at u v t
  change d=(if b then slot s p (i+k) else slot s p i) at u
  change d+k=(if b then slot s p i else slot s p (i+k)) at v
  have edge : VoronoiAdjacent M.diagram.center (site M P hk (d+0)) (site M P hk (d+k)) := by
    rw [add_zero,v,u]
    cases b
    · exact link
    · exact link.symm
  have width : k.val=2 ∨ k.val=3 := by cases quad <;> decide
  have cap:=DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.inclusive M P T hk hm hb d k width edge
  have eq : ((shellArc d quad).map w).sum=DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.chunk M P T hk d (k.val+1) := by
    let weight:=fun j:ℕ=>w (d+(↑j:I))
    have total (n:ℕ) : ((List.range n).map weight).sum=∑j∈Finset.range n,weight j := by
      induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]
    simpa only [shellArc,DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.chunk,List.map_map,Function.comp_def,weight,w,k] using total (k.val+1)
  have turn:=congrArg (fun l : List I=>(l.map w).sum) t
  simp only [List.map_map] at turn
  change (((shellArc i quad).map (word M P T hk s p)).sum)=_ at turn
  rw [turn]
  rw [←eq] at cap
  dsimp only [d] at cap
  by_cases hb : b=true
  · simp [hb,List.map_reverse] at cap ⊢; exact cap
  · simp [hb] at cap ⊢; exact cap

include T in
theorem physical_owners (hm:M.diagram.m=30) (hb:M.diagram.B=16) (k:Fin 2297) (S:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original k)) :
    Admitted k (word M P T hk S.start S.action) ∧
    DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.OwnerProfile M (decode k) (valence k (word M P T hk S.start S.action)) := by
  let s:=S.start
  let p:=S.action
  let ix:=fun j:I=>(slot s p j).cast hk.symm
  let v:=S.point
  have actual:(decode k).image (Finset.image v)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q:=S.originalFaces
  have vs (j:I) : v (shell j)=P.vertex (ix j):=S.rim_order j
  have inj:Function.Injective v:=S.point.injective
  have shinj : Function.Injective shell := fun i j h=>Fin.ext (by simpa only [shell,Fin.val_castAdd] using congrArg Fin.val h)
  have ixi : Function.Injective ix := by
    intro i j e
    exact shinj (inj ((vs i).trans ((congrArg P.vertex e).trans (vs j).symm)))
  have prior:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P T.full hb hm.le T.ears_le_one
  have shellDegree (j:I) : (star k (shell j)).card+word M P T hk s p j+2=
      (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center (P.vertex (ix j))).card := by
    have eq : (star k (shell j)).image (Finset.image v)=
        (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q).filter (fun f=>P.vertex (ix j)∈f) := by
      ext f
      constructor
      · intro hit
        obtain ⟨g,inG,rfl⟩:=Finset.mem_image.mp hit
        obtain ⟨valid,inc⟩:=Finset.mem_filter.mp inG
        exact Finset.mem_filter.mpr ⟨actual ▸ Finset.mem_image_of_mem _ valid,
          vs j ▸ Finset.mem_image_of_mem _ inc⟩
      · intro hit
        obtain ⟨real,inc⟩:=Finset.mem_filter.mp hit
        rw [←actual] at real
        obtain ⟨g,inG,rfl⟩:=Finset.mem_image.mp real
        rw [←vs j] at inc
        obtain ⟨u,gu,ue⟩:=Finset.mem_image.mp inc
        exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨inG,inj ue ▸ gu⟩,rfl⟩
    have c:=congrArg Finset.card eq
    rw [Finset.card_image_of_injective _ (Finset.image_injective inj),shell_card M P T] at c
    change (star k (shell j)).card+DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (ix j)+2=_
    rw [c]
    exact DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.measured_count M P T hm.le hb (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) (ix j)
  have split : ∀j:Z,(∃i:I,j=shell i) ∨ ∃d:Fin 3,j=deep d:=by decide
  have inside (j:Z) : v j∈Q := by
    rcases split j with ⟨i,rfl⟩|⟨d,rfl⟩
    · rw [vs];exact (Finset.mem_inter.mp (P.vertex_mem _)).1
    · rw [T.full];exact (Finset.mem_sdiff.mp (S.inside d)).1
  have exactDegree (j:Z) : valence k (word M P T hk s p) j=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v j) := by
    rcases split j with ⟨i,rfl⟩|⟨d,rfl⟩
    · change (star k (shell i)).card+(if h:i.val<11 then word M P T hk s p ⟨i.val,h⟩+2 else 0)=_
      rw [dite_eq_left i.isLt,vs,←add_assoc];exact shellDegree i
    · have h:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.star_degree M P T v inj (decode k) actual (deep d) (S.inside d)
      have no:¬(deep d).val<11:=by fin_cases d <;> decide
      simpa only [valence,star,dite_eq_right no,add_zero] using h
  refine ⟨?_,DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.owner_profile M hm hb v inj (decode k) actual T.full inside _ exactDegree⟩
  refine ⟨?_,fun j=>prior.cap (ix j),?_,?_,?_,?_⟩
  · let e:=Equiv.ofBijective ix ((Fintype.bijective_iff_injective_and_card _).mpr ⟨ixi,by simp [hk]⟩)
    exact (e.sum_comp (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full)).trans prior.word
  · intro j;rw [exactDegree]
    exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points _
      (mem_interiorSites.mp (originalBlock_subset M.root (inside j)))
  · intro f member i j ne fi fj d e
    have h:f.image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q:=actual ▸ Finset.mem_image_of_mem _ member
    let g:M.diagram.Face:=⟨f.image v,(Finset.mem_filter.mp h).1⟩
    have adjacent:=Classification.NineShellEars.face_adjacent D g (inj.ne ne) (Finset.mem_image_of_mem _ fi) (Finset.mem_image_of_mem _ fj)
    rw [exactDegree] at d e
    exact Classification.Quadrilateral.no_adjacent_four M (originalBlock_subset M.root (inside i)) (originalBlock_subset M.root (inside j)) d e adjacent
  · intro f member i quad fi fj
    let j:=i+widthOf quad
    have ne : i≠j := (show ∀ i:I,∀q:Bool,i≠i+widthOf q by decide) i quad
    have h : f.image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := actual ▸ Finset.mem_image_of_mem _ member
    let g : M.diagram.Face:=⟨f.image v,(Finset.mem_filter.mp h).1⟩
    have adjacent:=Classification.NineShellEars.face_adjacent D g (inj.ne (shinj.ne ne))
      (Finset.mem_image_of_mem _ fi) (Finset.mem_image_of_mem _ fj)
    rw [vs,vs] at adjacent
    exact paid M P T hk hm hb quad adjacent
  · intro A independent
    have separate (i:Z) (hi:i∈A) (j:Z) (hj:j∈A) (ne:i≠j) (f:Finset (Fin M.diagram.m))
        (hf:f∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q) (fi:v i∈f) (fj:v j∈f) : False := by
      rw [←actual] at hf
      obtain ⟨g,real,rfl⟩:=Finset.mem_image.mp hf
      obtain ⟨x,gx,ex⟩:=Finset.mem_image.mp fi
      obtain ⟨y,gy,ey⟩:=Finset.mem_image.mp fj
      exact independent i hi j hj ne g real (inj ex ▸ gx) (inj ey ▸ gy)
    have budget:=DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.budget M hm hb T.full A v inj (fun i _=>inside i) separate
    dsimp only [s,p] at exactDegree
    simpa only [exactDegree] using budget

include T in
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=16) (k:Fin 2297) (S:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original k)) :
    Admitted k (word M P T hk S.start S.action) :=
  (physical_owners M P T hk hm hb k S).1

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels (V R Edge edge embed core rim owner)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (deep shell)

open DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open scoped BigOperators Fin.NatCast

def ms:=DiskCovering.N30.Lower.B16.K11.ElevenSectorData.models.decode.getD #[]
abbrev C:=Fin ms.size
abbrev J:=Fin 3
abbrev Corner:=Fin 3
def idxData:=DiskCovering.N30.Lower.B16.K11.ElevenSectorData.index.decode.getD #[]
def degData:=DiskCovering.N30.Lower.B16.K11.ElevenSectorData.degrees.decode.getD #[]
def angData:=DiskCovering.N30.Lower.B16.K11.ElevenSectorData.angles.decode.getD #[]
def polyData:=DiskCovering.N30.Lower.B16.K11.ElevenSectorData.polygons.decode.getD #[]
def src (c:C) : Fin 2297:=⟨(ms[c.val]?.getD 0).toNat%2297,Nat.mod_lt _ (by decide)⟩
def loc (m:Fin 2297):=(idxData[m.val]?.getD 0).toNat
def entries:=DiskCovering.N30.Lower.B16.K11.ElevenSectorData.entries.decode.getD #[]
def raw (c:C) (i:R):=(entries[4*(26*c.val+i.val)]?.getD 0).toNat
def pt (c:C) (i:R) (t:Corner) : V:=⟨(raw c i/25^t.val)%25,Nat.mod_lt _ (by decide)⟩
def tri (c:C) (i:R):Finset V:={pt c i 0,pt c i 1,pt c i 2}
def dd (j:J):=embed (deep j)
def inc (c:C) (j:J):=Finset.univ.filter fun i:R=>dd j∈tri c i
def deg (c:C) (j:J):ElevenLow.ThreeStep.FullPolygon.Key:=
  ⟨((degData[3*c.val+j.val]?.getD 0).toNat-4)%10,Nat.mod_lt _ (by decide)⟩
def a (c:C) (j:J):ℚ:=(angData[3*c.val+j.val]?.getD 0:ℤ)
def p (c:C) (j:J):ℚ:=(polyData[3*c.val+j.val]?.getD 0:ℤ)
def coeff (c:C) (j:J):ℚ:=(ElevenLow.ThreeStep.FullPolygon.coefficient (deg c j):ℚ)/100000
def scale (c:C) (i:R):ℚ:=max 1 (100000-∑j:J,if dd j∈tri c i then p c j else 0)
def priceData:=DiskCovering.N30.Lower.B16.K11.ElevenSectorData.prices.decode.getD #[]
def price (n:ℕ):DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Row:=
  let v:=fun i:ℕ=>priceData[8*n+i]?.getD 0
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7⟩
def ref (c:C) (i:R):=raw c i/15625
def r (c:C) (i:R):=price (ref c i)

abbrev A:=R ⊕ ((R×V) ⊕ Edge)
abbrev Form:=A→ℚ
def basis (a:A):Form:=fun u=>if u=a then 1 else 0
def area (i:R):Form:=basis (.inl i)
def angle (i:R) (x:V):Form:=basis (.inr (.inl (i,x)))
def rod (x y:V):Form:=basis (.inr (.inr (edge x y)))
def side (c:C) (i:R) (v:V):Form:=
  let x:=pt c i 0;let y:=pt c i 1;let z:=pt c i 2
  if v=x then rod y z else if v=y then rod x z else rod x y

def quote (c:C) (i:R):Form:=
  let f:=r c i;let x:=pt c i 0;let y:=pt c i 1;let z:=pt c i 2
  area i+((f.wx:ℚ)/10000) • angle i x+((f.wy:ℚ)/10000) • angle i y+((f.wz:ℚ)/10000) • angle i z+
    ((f.kx:ℚ)/40000) • rod z y+((f.ky:ℚ)/40000) • rod x z+((f.kz:ℚ)/40000) • rod y x

def turn (c:C) (j:J):Form:=∑i∈inc c j,angle i (dd j)
def polygon (c:C) (j:J):Form:=(∑i∈inc c j,area i)-coeff c j • ∑i∈inc c j,side c i (dd j)
def target : Form:=(∑i:R,area i)-(0.6:ℚ) • ∑j:I,angle (rim j) (owner j)
def residue (c:C):Form:=(∑i:R,scale c i • quote c i)+(∑j:J,p c j • polygon c j)-
    (∑j:J,a c j • turn c j)-(100000:ℚ) • target
def fare (c:C):ℚ:=∑i:R,scale c i*((r c i).fare:ℚ)/1000000
def turns (c:C):ℚ:=∑j:J,a c j
def piFloor (t:ℚ):ℚ:=if 0≤t then 3.141592*t else 3.141593*t
def Match (c:C):Prop:=
  Finset.univ.image (fun i:Fin 15=>tri c (core i))=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode (src c)).image (Finset.image embed) ∧
  (∀j:I,tri c (rim j)={owner j,embed (shell j),embed (shell (j+1))}) ∧
  (∀j:J,0≤p c j ∧ (inc c j).card=ElevenLow.ThreeStep.FullPolygon.degree (deg c j)) ∧
  (∀i:R,ref c i<priceData.size/8) ∧
  (∀u:A,0≤residue c u) ∧ fare c-2*piFloor (turns c)<100000*24.827

instance (c:C):Decidable (Match c):=by unfold Match;infer_instance

def scaleInt (c:C) (i:R):ℤ:=max 1 (100000-∑j:J,if dd j∈tri c i then polyData[3*c.val+j.val]?.getD 0 else 0)

private theorem scaleInt_cast (c:C) (i:R) : (scaleInt c i:ℚ)=scale c i := by
  simp only [scaleInt,scale,p,Int.cast_max,Int.cast_one,Int.cast_sub,Int.cast_ofNat,Int.cast_sum]
  congr 2
  apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp

def quoteTerms (c:C) (i:R):List (A×ℤ):=
  let f:=r c i;let x:=pt c i 0;let y:=pt c i 1;let z:=pt c i 2
  let s:=scaleInt c i
  [(.inl i,200000*s),
   (.inr (.inl (i,x)),20*s*f.wx),
   (.inr (.inl (i,y)),20*s*f.wy),
   (.inr (.inl (i,z)),20*s*f.wz),
   (.inr (.inr (edge z y)),5*s*f.kx),
   (.inr (.inr (edge x z)),5*s*f.ky),
   (.inr (.inr (edge y x)),5*s*f.kz)]

def polyTurnTerms (c:C) (j:J):List (A×ℤ):=
  let pj:=polyData[3*c.val+j.val]?.getD 0
  let aj:=angData[3*c.val+j.val]?.getD 0
  let cj:ℤ:=(ElevenLow.ThreeStep.FullPolygon.coefficient (deg c j):ℤ)
  (List.finRange 26).flatMap fun i=>
    if dd j∈tri c i then
      let x:=pt c i 0;let y:=pt c i 1;let z:=pt c i 2
      let opp:=if dd j=x then edge y z else if dd j=y then edge x z else edge x y
      [(.inl i,200000*pj),(.inr (.inr opp),-(2*pj*cj)),(.inr (.inl (i,dd j)),-(200000*aj))]
    else []

def targetTerms : List (A×ℤ):=
  ((List.finRange 26).map fun i=>(.inl i,-20000000000))++
  ((List.finRange 11).map fun j=>(.inr (.inl (rim j,owner j)),12000000000))

def residueTerms (c:C):List (A×ℤ):=
  ((List.finRange 26).flatMap (quoteTerms c))++
  ((List.finRange 3).flatMap (polyTurnTerms c))++
  targetTerms

private theorem evalTerms_residue (c:C) (u:A) :
    LedgerFast.evalTerms (residueTerms c) u = 200000 * residue c u := by
  have hb (a:A) : basis a u = LedgerFast.ind u a := rfl
  have hq (i:R) : LedgerFast.evalTerms (quoteTerms c i) u = 200000 * (scale c i • quote c i) u := by
    simp only [quoteTerms,LedgerFast.evalTerms_cons_ind,LedgerFast.evalTerms_nil,
      quote,area,angle,rod,hb,Pi.smul_apply,Pi.add_apply,smul_eq_mul,←scaleInt_cast]
    push_cast; ring
  have hpt (j:J) : LedgerFast.evalTerms (polyTurnTerms c j) u =
      200000 * ((p c j • polygon c j) u - (a c j • turn c j) u) := by
    unfold polyTurnTerms
    rw [LedgerFast.evalTerms_finRange]
    have hstep (i:R) : LedgerFast.evalTerms
        (if dd j∈tri c i then
          let x:=pt c i 0;let y:=pt c i 1;let z:=pt c i 2
          let opp:=if dd j=x then edge y z else if dd j=y then edge x z else edge x y
          [(.inl i,200000*(polyData[3*c.val+j.val]?.getD 0)),
           (.inr (.inr opp),-(2*(polyData[3*c.val+j.val]?.getD 0)*(ElevenLow.ThreeStep.FullPolygon.coefficient (deg c j):ℤ))),
           (.inr (.inl (i,dd j)),-(200000*(angData[3*c.val+j.val]?.getD 0)))]
        else []) u =
        if dd j∈tri c i then
          200000 * (p c j * (area i u - coeff c j * side c i (dd j) u) - a c j * angle i (dd j) u)
        else 0 := by
      split_ifs with hmem
      · simp only [LedgerFast.evalTerms_cons_ind,LedgerFast.evalTerms_nil,
          area,angle,side,rod,hb,p,a,coeff]
        by_cases h1 : dd j = pt c i 0
        · simp only [ite_eq_left h1,hb]; push_cast; ring
        · by_cases h2 : dd j = pt c i 1
          · simp only [ite_eq_right h1,ite_eq_left h2,hb]; push_cast; ring
          · simp only [ite_eq_right h1,ite_eq_right h2,hb]; push_cast; ring
      · rfl
    simp_rw [hstep]
    rw [←Finset.sum_filter]
    simp only [polygon,turn,inc,Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,smul_eq_mul]
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.mul_sum]
  have ht : LedgerFast.evalTerms targetTerms u = -(200000 * ((100000:ℚ) • target) u) := by
    simp only [targetTerms,LedgerFast.evalTerms_append,LedgerFast.evalTerms_map_finRange_ind,
      target,area,angle,hb,Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,smul_eq_mul]
    rw [←Finset.mul_sum,←Finset.mul_sum]
    push_cast; ring
  simp only [residueTerms,LedgerFast.evalTerms_append,LedgerFast.evalTerms_finRange,hq,hpt,ht,
    residue,Pi.add_apply,Pi.sub_apply,Finset.sum_apply]
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib]
  ring

def MatchFast (c:C):Prop:=
  Finset.univ.image (fun i:Fin 15=>tri c (core i))=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode (src c)).image (Finset.image embed) ∧
  (∀j:I,tri c (rim j)={owner j,embed (shell j),embed (shell (j+1))}) ∧
  (∀j:J,0≤p c j ∧ (inc c j).card=ElevenLow.ThreeStep.FullPolygon.degree (deg c j)) ∧
  (∀i:R,ref c i<priceData.size/8) ∧
  LedgerFast.accumNonneg (LedgerFast.slotSize 26 25) LedgerFast.encA (residueTerms c)=true ∧
  fare c-2*piFloor (turns c)<100000*24.827

instance (c:C):Decidable (MatchFast c):=by unfold MatchFast;infer_instance

set_option maxRecDepth 100000 in
private theorem verifiedFast : ∀c:C,MatchFast c := by native_decide

theorem verified : ∀c:C,Match c := fun c => by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=verifiedFast c
  refine ⟨h1,h2,h3,h4,fun u=>?_,h6⟩
  have hge := LedgerFast.evalTerms_nonneg_of_accum (LedgerFast.slotSize 26 25) LedgerFast.encA LedgerFast.encA_injective (residueTerms c) h5 u
  rw [evalTerms_residue] at hge
  linarith

set_option maxRecDepth 100000 in
theorem scalar : ∀n:Fin (priceData.size/8),DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.check (price n.val)=true := by native_decide

theorem mounted : ∀m:Fin 2297,0<loc m → ∃c:C,src c=m := by native_decide

noncomputable section

def val (s:A→ℝ) (f:Form):ℝ:=∑u:A,(f u:ℝ)*s u

theorem plus (s:A→ℝ) (f g:Form):val s (f+g)=val s f+val s g:=by
  simp [val,add_mul,Finset.sum_add_distrib]

theorem minus (s:A→ℝ) (f g:Form):val s (f-g)=val s f-val s g:=by
  simp [val,sub_mul,Finset.sum_sub_distrib]

theorem times (s:A→ℝ) (q:ℚ) (f:Form):val s (q • f)=(q:ℝ)*val s f:=by
  simp [val,mul_add,Finset.mul_sum,mul_assoc]

theorem group {α:Type*} [DecidableEq α] (s:A→ℝ) (js:Finset α) (f:α→Form):
    val s (∑j∈js,f j)=∑j∈js,val s (f j):=by
  induction js using Finset.induction_on with
  | empty=>simp [val]
  | insert j js hj ih=>simp [hj,plus,ih]

theorem unit (s:A→ℝ) (u:A):val s (basis u)=s u:=by
  classical
  rcases u with r | rv | e <;> simp [val,basis,apply_ite (Rat.cast : ℚ → ℝ),ite_mul]

theorem pi_lower (t:ℚ) : (piFloor t:ℝ)≤Real.pi*(t:ℝ):=by
  by_cases h:0≤t
  · simp only [piFloor,ite_eq_left h];push_cast
    exact mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (by exact_mod_cast h)
  · simp only [piFloor,ite_eq_right h];push_cast
    exact mul_le_mul_of_nonpos_right Real.pi_lt_d6.le (by exact_mod_cast le_of_not_ge h)

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenQuadPlacement
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ThreeEdge Classification.ShortSeparator
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (I Z shell deep slot)
open DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels (V R embed core edge owner)
open Separator.SmallSide
open DiskCovering.N30.Lower.B17.Base16.B16.TenQuadModels
open scoped BigOperators Fin.NatCast
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)
variable {k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl} (S:DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk k)
variable (c:Case) (H:DiskCovering.N30.Lower.B17.Base16.B16.TenAnnulusFrame.Reading M P hk S (table c))

def back:=decide ((S.action)%2=1)
def tag (d:I) : I:=if back M P hk S then start c+3-d else start c+d
def origin:=slot S.start S.action (tag M P hk S c 0)

theorem shellName (d:I) :
    S.point (shell (tag M P hk S c d))=vertex M P hk (origin M P hk S c) d := by
  rw [S.rim_order]
  apply congrArg (site M P hk)
  by_cases rev:(S.action)%2=1 <;> simp [tag,origin,back,TenBinding.slot,rev] <;> abel

private theorem deep_or_shell (j:Z) : S.point j∈Q D := by
  have all : ∀u:Z,(∃a:I,u=shell a) ∨ ∃b:Fin 4,u=deep b:=by decide
  rcases all j with ⟨a,rfl⟩|⟨b,rfl⟩
  · classical
    rw [S.rim_order]
    exact (Finset.mem_filter.mp (site_mem M P hk _)).1
  · exact (Finset.mem_sdiff.mp (S.inside b)).1

theorem ends : (H.v (root c)≠H.v (last c)) ∧ VoronoiAdjacent M.diagram.center (H.v (root c)) (H.v (last c)) := by
  have sep : ∀a:I,shell a≠shell (a+3):=by decide
  have ne:H.v (root c)≠H.v (last c):=by
    change H.v (embed _)≠H.v (embed _)
    rw [H.coreNames,H.coreNames];exact S.point.injective.ne (sep _)
  obtain ⟨j,p,s⟩:=(valid c).2.2.2.2.2.1
  have inc {x:V} (mem:x∈table c (core j)) : H.v x∈(H.F (core j)).val:=
    (H.tags _).symm ▸ Finset.mem_image_of_mem _ mem
  exact ⟨ne,Classification.NineShellEars.face_adjacent D _ ne (inc p) (inc s)⟩

theorem names :
    (if back M P hk S then H.v (last c) else H.v (root c))=vertex M P hk (origin M P hk S c) 0 ∧
    (if back M P hk S then H.v (root c) else H.v (last c))=vertex M P hk (origin M P hk S c) 3 := by
  have a:=shellName M P hk S c 0
  have b:=shellName M P hk S c 3
  by_cases rev:(S.action)%2=1 <;> simp [back,tag,rev] at a b ⊢ <;>
    simpa only [root,last,H.coreNames] using And.intro a b

include H in
theorem chord : DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord M P hk (origin M P hk S c) := by
  have e:=(ends M P hk S c H).2
  have n:=names M P hk S c H
  dsimp only [DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord]
  rw [←n.1,←n.2]
  cases back M P hk S
  · simp only [Bool.false_eq_true,↓reduceIte]; exact e
  · simp only [↓reduceIte]; exact e.symm

variable (C:DiskCovering.N30.Lower.B17.Base16.B16.MaximalQuad.Cap M P T hk (origin M P hk S c))

private theorem ownerNames :
    (if back M P hk S then H.v (owner (start c+3)) else H.v (owner (start c-1)))=M.diagram.boundary.owner C.a ∧
    (if back M P hk S then H.v (owner (start c-1)) else H.v (owner (start c+3)))=M.diagram.boundary.owner (path D C.a C.k) := by
  rw [C.leftOwner,C.rightOwner]
  by_cases rev:(S.action)%2=1
  · simp only [back,decide_eq_true rev,↓reduceIte,ite_eq_left rev,H.outerNames,DiskCovering.N30.Lower.B17.Base16.B16.TenAnnulusFrame.ownerIndex,origin,tag,TenBinding.slot]
    constructor <;> apply congrArg (fun j:I=>P.support (j.cast hk.symm)) <;> abel
  · simp only [back,decide_eq_false rev,Bool.false_eq_true,↓reduceIte,ite_eq_right rev,H.outerNames,DiskCovering.N30.Lower.B17.Base16.B16.TenAnnulusFrame.ownerIndex,origin,tag,TenBinding.slot]
    constructor <;> apply congrArg (fun j:I=>P.support (j.cast hk.symm)) <;> abel

include T in
theorem faces (hm:M.diagram.m=30) (hb:M.diagram.B=16) : (paid c).image H.F=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.residual D C.C := by
  have sz:=(valid c).2.2.1
  have tally:=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourRetained.size M P T hk _ C hm hb
  apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_image_of_injective _ H.injective,sz];exact tally)
  intro f h
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
  obtain ⟨p,off,inc⟩:=(valid c).2.2.2.2.2.2.1 a ha
  obtain ⟨x,y,ne,ix,iy⟩:=(valid c).2.2.2.2.2.2.2.1 a ha
  have named {j:Z} (inside:embed j∈table c a) : S.point j∈(H.F a).val := by
    rw [H.tags,←H.coreNames];exact Finset.mem_image_of_mem _ inside
  have inQ:=deep_or_shell M P hk S p
  have inWin (d:I) (hd:d∈({0,1,2,3}:Finset I)) : shell (tag M P hk S c d)∈window c := by
    have test:∀(u:I)(b:Bool)(j:I),j∈({0,1,2,3}:Finset I) →
      shell (if b then u+3-j else u+j)∈({shell u,shell (u+1),shell (u+2),shell (u+3)}:Finset Z):=by decide
    exact test _ _ _ hd
  have far (d:I) (hd:d∈({0,1,2,3}:Finset I)) : S.point p≠vertex M P hk (origin M P hk S c) d := by
    rw [←shellName]
    intro eq
    apply off
    rw [S.point.injective eq]
    exact inWin d hd
  apply DiskCovering.N30.Lower.B17.Base16.B16.QuadFourRetained.retains M P T hk _ C hm hb
  · intro selected
    have l:S.point p≠C.C.p:=by rw [C.first];exact far 0 (by simp)
    have r:S.point p≠C.C.s:=by rw [C.last];exact far 3 (by simp)
    have interior:S.point p∈insideSites D C.C:=Finset.mem_filter.mpr ⟨inQ,l,r,H.F a,selected,named inc⟩
    rw [C.inside,Finset.mem_insert,Finset.mem_singleton] at interior
    exact interior.elim (far 1 (by simp)) (far 2 (by simp))
  · have sub:({S.point x,S.point y}:Finset _)⊆(H.F a).val∩Q D:=Finset.insert_subset_iff.mpr
      ⟨Finset.mem_inter.mpr ⟨named ix,deep_or_shell M P hk S x⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨named iy,deep_or_shell M P hk S y⟩)⟩
    simpa only [Finset.card_pair (S.point.injective.ne ne)] using Finset.card_le_card sub

theorem rods :
    DiskCovering.N30.Lower.B17.Base16.B16.TenQuadModels.dot (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TenQuadBill.dist M P hk S c H (DiskCovering.N30.Lower.B17.Base16.B16.TenQuadModels.cut c j))=
    DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod D (M.diagram.boundary.owner C.a) C.C.p+DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod D C.C.p C.C.s+
      DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod D C.C.s (M.diagram.boundary.owner (path D C.a C.k)) := by
  have rim:=names M P hk S c H
  have outer:=ownerNames M P T hk S c H C
  have swap (a b:Fin M.diagram.m) : DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod D a b=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod D b a := by
    unfold DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod;rw [sqDist_swap]
  simp only [DiskCovering.N30.Lower.B17.Base16.B16.TenQuadModels.dot,DiskCovering.N30.Lower.B17.Base16.B16.TenQuadModels.cut,base,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one,DiskCovering.N30.Lower.B17.Base16.B16.TenQuadBill.rodEq]
  rw [C.first,C.last,←rim.1,←rim.2,←outer.1,←outer.2]
  cases back M P hk S
  · simp only [Bool.false_eq_true,↓reduceIte]
  · simp only [↓reduceIte]
    rw [swap (H.v (owner (start c+3))) (H.v (last c)),swap (H.v (last c)) (H.v (root c)),swap (H.v (root c)) (H.v (owner (start c-1)))]
    ring

include T hk S H in
theorem impossible (hm:M.diagram.m=30) (hb:M.diagram.B=16) (matchRow:agrees k c) : False := by
  obtain ⟨C⟩:=DiskCovering.N30.Lower.B17.Base16.B16.MaximalQuad.physical M P T hk hm hb _ (chord M P hk S c H)
  have degree:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.star_degree M P T S.point S.point.injective (DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.faces k) S.originalFaces (deep (center c)) (S.inside _)
  have w:=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourExit.width M P T hk _ C hm hb (S.inside (center c)) (degree.symm.trans matchRow.2)
  let r:=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row 2
  have floor:=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.lower D (M.diagram.rho_lt.trans radius_lt_upperRadius) hb 2 C.C (w.trans rfl)
    (Classification.ThreeEdge.no_ears_injective D (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb))
  have ub : DiskCovering.N30.Lower.B17.Base16.B16.TenQuadBill.dist M P hk S c H (base c)≤4 := by
    rw [base,DiskCovering.N30.Lower.B17.Base16.B16.TenQuadBill.rodEq]
    have rad:=Classification.ShortCaps.rod D (ends M P hk S c H).2
    apply (div_le_iff₀ (show 0<upperRadius^2 by norm_num [upperRadius,upperRadiusQ])).mpr
    nlinarith only [rad,pow_le_pow_left₀ M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le 2]
  have cap:=DiskCovering.N30.Lower.B17.Base16.B16.TenQuadBill.ceiling M P T hk S c H matchRow ub
  rw [rods M P T hk S c H C,←Finset.sum_image (s:=paid c) (f:=fun f=>area f upperRadius) (fun _ _ _ _ e=>H.injective e),faces M P T hk S c H C hm hb] at cap
  let sum:=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod D (M.diagram.boundary.owner C.a) C.C.p+DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod D C.C.p C.C.s+
    DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod D C.C.s (M.diagram.boundary.owner (path D C.a C.k))
  have nn:0≤sum:=by unfold sum DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod sqDist;positivity
  have rate:1/(4*(r.t:ℝ))≤(q:ℝ):=by norm_num [r,DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row,q]
  have bound:=mul_le_mul_of_nonneg_right rate nn
  change (34.335:ℝ)≤(∑f∈DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.residual D C.C,area f upperRadius)+sum/(4*(r.t:ℝ)) at floor
  change (∑f∈DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.residual D C.C,area f upperRadius)+(q:ℝ)*sum<34.335 at cap
  rw [div_eq_mul_inv] at floor
  rw [one_div,mul_comm _ sum] at bound
  linarith only [bound,cap,floor]

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenQuadPlacement
end
