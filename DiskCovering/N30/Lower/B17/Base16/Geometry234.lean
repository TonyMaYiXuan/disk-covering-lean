module

public import DiskCovering.N30.Lower.B17.Base16.Geometry233
meta import DiskCovering.N30.Lower.B17.Base16.Geometry233
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathFrame
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z shell deep decode move)
open scoped BigOperators
noncomputable section

def central (s p q r:I) : Finset (Finset Z) :=
  {{shell s,deep 0,deep 1},{shell (s+p),deep 0,deep 1},{shell (s+q),deep 2,deep 1},{shell (s+q+r),deep 2,deep 1}}

def raw (A:Finset I) (s p q r:I) (b:Bool) :=
  (((bands A).biUnion (fun u=>ears u b)).image (Finset.image shell)∪
    (bands A).image (fun u=>({shell u.1,shell (u.1+u.2),deep (phase s p q r u.1)}:Finset Z)))∪central s p q r

def keys : Array Int:=DiskCovering.N30.Lower.B16.K11.ElevenModelData.pathKeys.decode.getD #[]
def codes : Array Int:=DiskCovering.N30.Lower.B16.K11.ElevenModelData.pathCodes.decode.getD #[]

def search (keys codes:Array Int) (key:ℕ) : ℕ→ℕ→ℕ→ℕ
  | 0,_,_ => 0
  | n+1,lo,hi =>
    if hi≤lo then 0 else
      let m:=(lo+hi)/2
      let v:=(keys[m]?.getD (-1)).toNat
      if key=v then (codes[m]?.getD 0).toNat else if key<v then search keys codes key n lo m else search keys codes key n (m+1) hi

def code (A:Finset I) (s p q r:I) (b:Bool) :=
  let mask:=∑i∈A,2^(i-s).val
  search keys codes (((((mask*11+p.val)*11+q.val)*11+r.val)*2)+if b then 1 else 0) 24 0 keys.size

def profile (A:Finset I) (s p q r:I) (b:Bool) : Prop :=
  let tally:=fun j:Fin 3=>((raw A s p q r b).filter (fun f=>deep j∈f)).card
  s∈A ∧ s+p∈A ∧ s+q∈A ∧ s+q+r∈A ∧ shapeOK p q r ∧
    (∀d:Fin 3,4≤tally d ∧ tally d≤9) ∧
    ((Finset.univ:Finset (Fin 3)).filter (fun j=>tally j=4)).card≤1 ∧
    (∀d:Fin 3,tally d=4 → ((bands A).filter (fun u=>u.2.val=3)).card=0)

instance (A:Finset I) (s p q r:I) (b:Bool) : Decidable (profile A s p q r b):=by unfold profile;infer_instance

def verifies (A:Finset I) (s p q r:I) (b:Bool) : Bool :=
  let n:=code A s p q r b
  let k:=(n-1)/132
  if h:k<2297 then decide (0<n ∧ (decode ⟨k,h⟩).image (Finset.image (move s (n-1)))=raw A s p q r b) else false

def checked (A:Finset I) : Bool :=
  if DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.baseOK A then A.checkAll (fun s=>(Finset.univ:Finset I).checkAll (fun p=>
    (Finset.univ:Finset I).checkAll (fun q=>(Finset.univ:Finset I).checkAll (fun r=>
      (if profile A s p q r false then verifies A s p q r false else true) &&
      (if profile A s p q r true then verifies A s p q r true else true)))))
  else true

set_option maxRecDepth 1000000 in
theorem complete : (Finset.univ:Finset I).powerset.checkAll checked=true := by native_decide

theorem «matches» (A:Finset I) (s p q r:I) (b:Bool) (base:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.baseOK A) (valid:profile A s p q r b) :
    ∃k:Fin 2297,(decode k).image (Finset.image (move s (code A s p q r b-1)))=raw A s p q r b := by
  have all:=(Finset.checkAll_eq_true _ _).mp complete A (Finset.mem_powerset.mpr (Finset.subset_univ _))
  rw [checked,ite_eq_left base] at all
  have row:=(Finset.checkAll_eq_true _ _).mp ((Finset.checkAll_eq_true _ _).mp ((Finset.checkAll_eq_true _ _).mp
    ((Finset.checkAll_eq_true _ _).mp all s valid.1) p (Finset.mem_univ _)) q (Finset.mem_univ _)) r (Finset.mem_univ _)
  have pass : verifies A s p q r b=true := by
    cases b
    · simpa only [ite_eq_left valid] using (Bool.and_eq_true_iff.mp row).1
    · simpa only [ite_eq_left valid] using (Bool.and_eq_true_iff.mp row).2
  dsimp only [verifies] at pass
  by_cases h : (code A s p q r b - 1) / 132 < 2297
  · rw [dite_eq_left h] at pass
    exact ⟨_,(of_decide_eq_true pass).2⟩
  · rw [dite_eq_right h] at pass
    contradiction

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenTrianglePlacement
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.Individual Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell DiskCovering.N30.Lower.B17.Base16.B16.ElevenColors
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z between central raw shell)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame (Frame)
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
local notation "deep" => deepSites M.diagram.center
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11) (C:Chart M P hk)
variable (hm:M.diagram.m=30) (hb:M.diagram.B=16) (F:Frame M P T hk C hm hb)
local notation "v" => DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.vertex M P T hk C hm hb F
local notation "w" => paint M P T hk C hm hb
local notation "rim" => site M P hk
local notation "A" => active M P hk

theorem injective : Function.Injective v :=
  DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.injective M P hk F.order (DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.deep_mem M P T hk C hm hb F)

variable {x y z:Fin M.diagram.m} (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z) (tri:edgeCount M.diagram x y z=3)

include H tri in
theorem adjacent {i j:Fin 3} (ne:i≠j) : VoronoiAdjacent M.diagram.center (F.order i) (F.order j) := by
  obtain ⟨f,eq⟩:=H.filled.mpr tri
  exact Classification.NineShellEars.face_adjacent D f (F.order.injective.ne ne)
    (eq.symm ▸ DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.deep_mem M P T hk C hm hb F i)
    (eq.symm ▸ DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.deep_mem M P T hk C hm hb F j)

include H tri in
theorem middle : (central F.start F.cut F.stop).image (Finset.image v)=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z).image Subtype.val := by
  let fam:=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z).image Subtype.val
  have insertFace {i j:Fin 3} (ne:i≠j) (a:Fin M.diagram.m) (f:M.diagram.Face)
      (eq:f.val={a,F.order i,F.order j}) : ({a,F.order i,F.order j}:Finset _)∈fam :=
    Finset.mem_image.mpr ⟨f,DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.inside M H (DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.deep_mem M P T hk C hm hb F i)
      (DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.deep_mem M P T hk C hm hb F j) (F.order.injective.ne ne) f
      (eq.symm ▸ by simp) (eq.symm ▸ by simp),eq⟩
  have core : ({F.order 0,F.order 1,F.order 2}:Finset _)∈fam := by
    obtain ⟨f,eq⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover M.diagram.prepared.private_points
      (adjacent M P T hk C hm hb F H tri (by decide : (0:Fin 3)≠1))
      (adjacent M P T hk C hm hb F H tri (by decide : (1:Fin 3)≠2))
      (adjacent M P T hk C hm hb F H tri (by decide : (2:Fin 3)≠0))
    exact insertFace (by decide : (1:Fin 3)≠2) _ f eq
  have corner (s:I) {j k:Fin 3} (ne:j≠k) (now:between F.start F.cut F.stop s=j)
      (old:between F.start F.cut F.stop (s-1)=k) : ({rim s,F.order j,F.order k}:Finset _)∈fam := by
    have xj: w s=F.order j:=(F.colors s).trans (congrArg (fun n=>F.order n) now)
    have xk: w (s-1)=F.order k:=(F.colors (s-1)).trans (congrArg (fun n=>F.order n) old)
    have diff : w s≠w (s-1):=by rw [xj,xk];exact F.order.injective.ne ne
    obtain ⟨_,j0,k0⟩:=transition M P T hk C hm hb s diff
    rw [xj] at j0
    rw [xk] at k0
    obtain ⟨f,eq⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover M.diagram.prepared.private_points
      j0.symm (adjacent M P T hk C hm hb F H tri ne) k0
    exact insertFace ne _ f eq
  obtain ⟨a,b,c,d,e,g⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.breaks F.start F.cut F.stop F.size.1 F.size.2
  have one:=corner _ (by decide : (0:Fin 3)≠2) a b
  have two:=corner _ (by decide : (1:Fin 3)≠0) c d
  have three:=corner _ (by decide : (2:Fin 3)≠1) e g
  have z0 : (11:Z)=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep 0:=rfl
  have z1 : (12:Z)=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep 1:=rfl
  have z2 : (13:Z)=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep 2:=rfl
  apply Finset.eq_of_subset_of_card_le
  · simp only [central,Finset.image_insert,Finset.image_singleton,z0,z1,z2,
      DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.shell_vertex,DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.deep_vertex]
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨core,one,by simpa only [Finset.pair_comm (F.order 1) (F.order 0)] using two,
      by simpa only [Finset.pair_comm (F.order 2) (F.order 1)] using three⟩
  · have size : ∀s p q:I,0<p.val → p.val<q.val → (central s p q).card=4:=by decide
    rw [Finset.card_image_of_injective _ Subtype.val_injective,DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.four M H,
      Finset.card_image_of_injective _ (Finset.image_injective (injective M P T hk C hm hb F)),
      size _ _ _ F.size.1 F.size.2]

include H tri in
theorem labels : ∃b:Bool,(raw A F.start F.cut F.stop b).image (Finset.image v)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q :=
  DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.assemble M P T hk C F.order H hm hb _ F.colors _ (middle M P T hk C hm hb F H tri)

def obstruction : Prop :=
  (∃z∈deep,DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z=4) ∧ ∃u∈bands A,u.2.val=3

def Mounted : Prop :=
  ∃(k:Fin 2297)(s:I)(n:ℕ)(F:Frame M P T hk C hm hb),
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode k).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.vertex M P T hk C hm hb F (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.move s n j)))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q

include H tri in
/-- All true triangular-deep cores are source-labelled unless there are
both a true four-valent deep and a two-face quadrilateral shell cap. -/
theorem physical : obstruction M P hk ∨ Mounted M P T hk C hm hb := by
  rcases Classical.em (obstruction M P hk) with bad | bad
  · exact Or.inl bad
  right
  obtain ⟨G⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.frame M P T hk C hm hb H tri
  obtain ⟨b,actual⟩:=labels M P T hk C hm hb G H tri
  let Y:=raw A G.start G.cut G.stop b
  let B:=bands A
  let V:=fun j:Fin 3=>(Y.filter (fun f=>DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep j∈f)).card
  have physicalDegree (j:Fin 3) : V j=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (G.order j):=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.tally M P T hk G.order (DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.deep_mem M P T hk C hm hb G) Y actual j
  have internal (j:Fin 3) : G.order j∈deep:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.deep_mem M P T hk C hm hb G j
  have edges (i j:Fin 3) (ne:i≠j) : VoronoiAdjacent M.diagram.center (G.order i) (G.order j):=
    adjacent M P T hk C hm hb G H tri ne
  have low : ((Finset.univ:Finset (Fin 3)).filter (fun j=>V j=4)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra ne
    exact Classification.Quadrilateral.no_adjacent_four M (Finset.mem_sdiff.mp (internal i)).1 (Finset.mem_sdiff.mp (internal j)).1
      ((physicalDegree i).symm.trans (Finset.mem_filter.mp hi).2)
      ((physicalDegree j).symm.trans (Finset.mem_filter.mp hj).2) (edges i j ne)
  have noQuad (j:Fin 3) (four:V j=4) : (B.filter (fun u=>u.2.val=3)).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u inp
    obtain ⟨hit,eq⟩:=Finset.mem_filter.mp inp
    exact bad ⟨⟨G.order j,internal j,(physicalDegree j).symm.trans four⟩,⟨u,hit,eq⟩⟩
  have hits : B.image Prod.fst=A := by
    change (bands A).image Prod.fst=_
    rw [←DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.all_bands M P hk C,Finset.image_image]
    exact C.starts
  obtain ⟨first,mid,last⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame.active_cuts M P T hk C hm hb G
  have degs : ∀j:Fin 3,4≤V j ∧ V j≤9 := fun j=>by rw [physicalDegree j];exact H.degrees _ (internal j)
  have profile : DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.profile A G.start G.cut G.stop b :=
    ⟨first,mid,last,G.size.1,G.size.2,degs,low,noQuad⟩
  obtain ⟨k,source⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.«matches» A G.start G.cut G.stop b
    ⟨hits,(DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.census M P T hk C hm hb).2.2.2⟩ profile
  refine ⟨k,G.start,DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.code A G.start G.cut G.stop b-1,G,?_⟩
  rw [← actual, ← source]
  ext f
  simp only [Finset.mem_image, Finset.image_image, Function.comp_def]

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenTrianglePlacement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.QuadFourExit
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ThreeEdge
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.Individual DiskCovering.N30.Lower.B16.TwoFiveStars DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget
open scoped BigOperators
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram

private theorem leg {a b:Fin M.diagram.m} (f:M.diagram.Face) (ab:a≠b) (fa:a∈f.val) (fb:b∈f.val)
    {t:ℚ} (pos:0<t) : area f upperRadius+rod D a b/(4*(t:ℝ))≤1/(t:ℝ)+1+(t:ℝ)/(4+2*t) := by
  have up:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have rp:=Classification.OwnerAreaBudget.positive_radius D
  have rat : (0:ℝ)<(t:ℝ):=Rat.cast_pos.mpr pos
  have p:=DiskCovering.N30.Lower.B17.Base16.B16.QuadArea.face_charge D f ab fa fb pos (by decide : (0:ℚ)<1)
  norm_num only [Rat.cast_one,one_mul,one_pow] at p
  have eq:M.diagram.rho^2*area f M.diagram.rho=upperRadius^2*area f upperRadius:=by
    unfold area;field_simp [rp.ne',up.ne']
  have fit:=pow_le_pow_left₀ M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le 2
  have coeff:0≤1/(t:ℝ)+1+(t:ℝ)/(4+2*t):=by positivity
  have bigger:=mul_le_mul_of_nonneg_left fit coeff
  rw [eq] at p
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos up)).mp
  have reorder:upperRadius^2*(area f upperRadius+rod D a b/(4*(t:ℝ)))=
      upperRadius^2*area f upperRadius+sqDist (M.diagram.center a) (M.diagram.center b)/(4*(t:ℝ)):=by
    unfold rod;field_simp [up.ne',rat.ne']
  rw [reorder]
  linarith only [p,bigger]

theorem middle {a b:Fin M.diagram.m} (ad:VoronoiAdjacent M.diagram.center a b) : rod D a b≤4 := by
  have up:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have fit:=pow_le_pow_left₀ M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le 2
  have z:=Classification.ShortCaps.rod D ad
  apply (div_le_iff₀ (sq_pos_of_pos up)).mpr
  linarith only [fit,z]

variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) {m:ℕ} [NeZero m] (hk:P.size=m) (i:Fin m)
variable (C:DiskCovering.N30.Lower.B17.Base16.B16.MaximalQuad.Cap M P T hk i)

include T in
/-- A maximal quadrilateral with a four-valent deep site must use precisely
four owner edges, for every physical mother with ten, eleven or twelve shell sites. -/
theorem width (hm:M.diagram.m=30) (hb:M.diagram.B=16) {z:Fin M.diagram.m} (deep:z∈deepSites M.diagram.center)
    (four:DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z=4) : C.k=4 := by
  obtain ⟨support,left,right,offL,offR⟩:=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourRetained.original M P T hk i C hm hb deep
  have size:=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourRetained.size M P T hk i C hm hb
  let A:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center z
  let F:=residual D C.C
  let H:=insert C.leftFlank (insert C.rightFlank A)
  have dis:C.leftFlank∉insert C.rightFlank A:=by simp [C.different,offL,A]
  have sub:H⊆F:=Finset.insert_subset_iff.mpr ⟨left,Finset.insert_subset_iff.mpr ⟨right,support⟩⟩
  have zint:=mem_interiorSites.mp (Finset.mem_sdiff.mp deep).1
  have ns:A.card=4:=(star_card M.diagram.normalizedCover zint).trans four
  have nh:H.card=6:=by rw [show H=insert _ _ from rfl,Finset.card_insert_of_notMem dis,Finset.card_insert_of_notMem offR,ns]
  have nr:(F\H).card≤15:=by have c:=Finset.card_sdiff_add_card_eq_card sub;change F.card≤21 at size;omega
  have hU:=M.diagram.rho_lt.trans radius_lt_upperRadius
  have fourPrice:(∑f∈A,area f upperRadius)≤4:=(Finset.sum_le_sum (fun f _=>DiskCovering.N30.Lower.B17.Base16.B16.FourNineRods.scaled D f hU)).trans (DiskCovering.N30.Lower.B16.Leaf.four_bound D zint four)
  have each (f:M.diagram.Face) : area f upperRadius≤(triangleCap:ℝ):=(DiskCovering.N30.Lower.B17.Base16.B16.FourNineRods.scaled D f hU).trans
    ((sub_nonneg.mp (tax_nonneg M.diagram.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f)).trans DiskCovering.N30.Lower.B16.Individual.StarPayments.triangle_upper)
  have residualPrice:=Finset.sum_le_sum (s:=F\H) (fun f _=>each f)
  rw [Finset.sum_const,nsmul_eq_mul] at residualPrice
  have realN:((F\H).card:ℝ)≤15:=by exact_mod_cast nr
  have upper: (∑f∈F\H,area f upperRadius)≤15*(triangleCap:ℝ):=residualPrice.trans
    (mul_le_mul_of_nonneg_right realN (Rat.cast_nonneg.mpr (by norm_num [triangleCap] : 0≤triangleCap)))
  have part:=Finset.sum_sdiff sub (f:=fun f=>area f upperRadius)
  change (∑f∈F\H,area f upperRadius)+(∑f∈H,area f upperRadius)=_ at part
  rw [show H=insert _ _ from rfl,Finset.sum_insert dis,Finset.sum_insert offR] at part
  have lo:=DiskCovering.N30.Lower.B17.Base16.B16.QuadTwoReceivers.two M P T hk i C hm hb
  have hi:=C.widths.2
  let j:Fin 4:=⟨C.k-2,by omega⟩
  let r:=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j
  have w:C.k=r.span:=by rw [show r.span=j.val+2 from (DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.params j).1];dsimp only [j];omega
  have floor:=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.lower D hU hb j C.C w (Classification.ThreeEdge.no_ears_injective D (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb))
  have tpos:= (DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.params j).2.1
  have L:=leg M C.leftFlank C.C.left.1 (C.leftNames.symm ▸ by simp) (C.leftNames.symm ▸ by simp) tpos
  have R:=leg M C.rightFlank C.C.right.1 (C.rightNames.symm ▸ by simp) (C.rightNames.symm ▸ by simp) tpos
  have root:=div_le_div_of_nonneg_right (middle M C.C.middle) (show 0≤4*((DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t:ℝ) by have p:=(Rat.cast_pos (K:=ℝ)).mpr tpos;positivity)
  have rt : (0:ℝ)<((DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t:ℝ):=Rat.cast_pos.mpr tpos
  have root':=root.trans_eq (show (4:ℝ)/(4*((DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t:ℝ))=1/((DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t:ℝ) by field_simp [rt.ne'])
  have h3 : (1:ℝ)/((DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t:ℝ)+1+((DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t:ℝ)/(4+2*((DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t:ℝ))+
      (1/((DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t:ℝ)+1+((DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t:ℝ)/(4+2*((DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t:ℝ)))+
      1/((DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t:ℝ)=3/((DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t:ℝ)+2+2*((DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t:ℝ)/(4+2*((DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t:ℝ)) := by ring
  change (r.floor:ℝ)≤(∑f∈F,area f upperRadius)+_ at floor
  have full : (r.floor:ℝ)≤4+15*(triangleCap:ℝ)+3/(r.t:ℝ)+2+2*(r.t:ℝ)/(4+2*r.t) := by
    simp only [add_div] at floor
    dsimp only [A,H,r] at upper fourPrice part floor ⊢
    linarith only [L,R,root',upper,part,floor,fourPrice,h3]
  by_contra other
  have j2:j≠2:=by intro e;rw [w,show r=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j from rfl,e] at other;exact other rfl
  have cutoff : ∀j:Fin 4,j≠2 →
      4+15*triangleCap+3/(DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t+2+2*(DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t/(4+2*(DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).t)<(DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row j).floor:=by
    intro k hk; fin_cases k <;> try contradiction
    all_goals norm_num [DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row, triangleCap]
  have hcut := (Rat.cast_lt (K:=ℝ)).mpr (cutoff j j2)
  push_cast at hcut
  exact (not_lt_of_ge full) hcut

end
end DiskCovering.N30.Lower.B17.Base16.B16.QuadFourExit
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenTape
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B15.PositiveCells.FourCensus (graphAt)
open scoped BigOperators
abbrev I := Fin 10
abbrev J := Fin 4
abbrev Tape := Fin 6→J

def model : DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind→List J
  | .diamond=>[0,1,2,3] | .paw=>[0,1,2,3,2] | .path=>[0,1,2,3,2,1] | .claw=>[0,1,0,2,0,3]
def edge (a b:J) := if a≤b then (a,b) else (b,a)
def atEdge (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (x:Tape) (j:ℕ) := edge (x ⟨j%6, Nat.mod_lt _ (by decide)⟩) (x ⟨((j+1)%DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t)%6, Nat.mod_lt _ (by decide)⟩)
def occurrences (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (x:Tape) (e:J×J) := (Finset.range (DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t)).filter (fun i=>atEdge t x i=e)
def atModel (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (b:Bool) (base j:ℕ) :=
  (model t).getD ((if b then base+DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t-j%DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t else base+j)%DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t) 0

private theorem sizes (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) : 4≤DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t ∧ DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t≤6 := by cases t <;> decide

set_option maxRecDepth 100000 in
theorem identify : ∀(t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind)(x:Tape),
    (∀e∈DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots t,2-(DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.shared t e.1 e.2).card≤(occurrences t x e).card) →
      ∃(base:Fin 6)(rev:Bool),base.val<DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t ∧
        ∀j:Fin 6,j.val<DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t → x j=atModel t rev base.val j.val := by native_decide

private theorem tick : ∀(t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind)(R:Finset J)(a b k:J)(p:J→J),
    DiskCovering.N30.Lower.B17.Base16.B16.TenLocal.Path t R a b k p → ∀ e∈DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots t,e.1∈R → e.2∈R →
      ∃ j:J,j<k ∧ edge (p j) (p (j+1))=e := by
  intro t R a b k p path e he ea eb
  obtain ⟨_,_,image,_,pairs,_⟩:=path
  obtain ⟨i,hi,pi⟩:=Finset.mem_image.mp (image.symm ▸ ea)
  obtain ⟨j,hj,pj⟩:=Finset.mem_image.mp (image.symm ▸ eb)
  obtain ⟨lt,g⟩:=(Finset.mem_filter.mp he).2
  have test:=pairs i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  rw [pi,pj,g] at test
  rcases of_decide_eq_true test.symm with s|s
  · have next:i+1=j := Fin.ext (by change (i.val+1)%4=j.val;have:=j.isLt;omega)
    exact ⟨i,by have:=(Finset.mem_filter.mp hj).2;change i.val<k.val;change j.val≤k.val at this;omega,
      by rw [next,pi,pj];simp only [edge,ite_eq_left lt.le,Prod.mk.eta]⟩
  · have next:j+1=i := Fin.ext (by change (j.val+1)%4=i.val;have:=i.isLt;omega)
    exact ⟨j,by have:=(Finset.mem_filter.mp hi).2;change j.val<k.val;change i.val≤k.val at this;omega,
      by rw [next,pi,pj];simp only [edge,ite_eq_right (not_le_of_gt lt),Prod.mk.eta]⟩

def «prefix» (h:I→J) : ℕ→ℕ
  | 0=>0 | n+1=>«prefix» h n+(h ⟨n%10, Nat.mod_lt _ (by decide)⟩).val

theorem prefix_mono (h:I→J) {a b:ℕ} (le:a≤b) : «prefix» h a≤«prefix» h b := by
  induction b with
  | zero =>
    have z:a=0:=by omega
    rw [z]
  | succ b ih =>
    by_cases same:a=b+1
    · rw [same]
    · exact (ih (by omega)).trans (by simp only [«prefix»];omega)

private theorem prefix_all (h:I→J) : «prefix» h 10=∑i:I,(h i).val := by
  rw [show «prefix» h 10=0+(h 0).val+(h 1).val+(h 2).val+(h 3).val+(h 4).val+(h 5).val+(h 6).val+(h 7).val+(h 8).val+(h 9).val from rfl]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.reduceSucc]
  ring

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)
variable {t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind} {v:J ↪ Fin M.diagram.m} {C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk} {flip:DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.BandAt 10→Bool}
variable (H:DiskCovering.N30.Lower.B17.Base16.B16.TenTable.Table M P hk t v C flip) (W:DiskCovering.N30.Lower.B17.Base16.B16.TenWalk.Reading M P hk t v)

private theorem concatenate (n:ℕ) (small:n≤10) : ∃ p:ℕ→J,
    p 0=W.color (0-1) ∧ p («prefix» W.hops n)=W.color (⟨n%10, Nat.mod_lt _ (by decide)⟩-1) ∧
    ∀(s:I),s.val<n → ∀(j:J),j≤W.hops s → p («prefix» W.hops s.val+j.val)=W.vertex s j := by
  induction n with
  | zero => exact ⟨fun _=>W.color (0-1),rfl,rfl,fun _ h=>(Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨p,initial,last,slice⟩:=ih (by omega)
    let s:I:=⟨n,by omega⟩
    let offset:=«prefix» W.hops n
    let q (x:ℕ) := if x≤offset then p x else W.vertex s ⟨(x-offset)%4, Nat.mod_lt _ (by decide)⟩
    have cast:(⟨n%10, Nat.mod_lt _ (by decide)⟩:I)=s:=Fin.ext (by change n%10=n;omega)
    have h1:(⟨(n+1)%10, Nat.mod_lt _ (by decide)⟩:I)=s+1:=Fin.ext rfl
    have after:(⟨(n+1)%10, Nat.mod_lt _ (by decide)⟩:I)-1=s:=by rw [h1,add_sub_cancel_right]
    have add (j:J) : q (offset+j.val)=W.vertex s j := by
      by_cases zero:j=0
      · subst j;simp only [Fin.val_zero,add_zero,q,ite_eq_left (le_refl _),offset,last,cast,W.first]
      · have positive:0<j.val:=by by_contra! bad;exact zero (Fin.ext (by omega))
        have no:¬offset+j.val≤offset:=by omega
        simp only [q,ite_eq_right no,Nat.add_sub_cancel_left,Nat.mod_eq_of_lt j.isLt,Fin.eta]
    refine ⟨q,by simp only [q,Nat.zero_le,ite_true,initial],?_,?_⟩
    · simpa only [«prefix»,cast,after,W.last] using add (W.hops s)
    · intro u hu j hj
      by_cases eq:u=s
      · subst u;exact add j
      · have prior:u.val<n:=by
          by_contra! later
          exact eq (Fin.ext (by change u.val=n;omega))
        have hmod : (⟨u.val%10, Nat.mod_lt _ (by decide)⟩:I)=u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
        have l:«prefix» W.hops (u.val+1)≤offset:=prefix_mono W.hops (by omega)
        simp only [«prefix»,hmod] at l
        have lim:«prefix» W.hops u.val+j.val≤offset:=(Nat.add_le_add_left hj _).trans l
        simpa only [q,ite_eq_left lim] using slice u prior j hj

include T H in
/-- The complete unrooted contour on the same four original deep sites is
the labelled diamond, paw, path or claw boundary. Every shell fan reads
a contiguous portion of this one contour. -/
theorem standard : ∃(base:Fin 6)(rev:Bool),base.val<DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t ∧
    ∀(s:I)(j:J),j≤W.hops s → W.vertex s j=atModel t rev base.val ((«prefix» W.hops s.val+j.val)%DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t) := by
  classical
  obtain ⟨p,zero,last,agrees⟩:=concatenate M P hk W 10 le_rfl
  have full:«prefix» W.hops 10=DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t:=(prefix_all _).trans W.total
  have periodic:p (DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t)=p 0 := by rw [←full,last,zero];rfl
  let x:Tape:=fun j=>p j.val
  have modulus (i:ℕ) (hi:i≤DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t) : x ⟨(i%DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t)%6, Nat.mod_lt _ (by decide)⟩=p i := by
    have l:=sizes t
    have pos:0<DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t:=by omega
    have small:i%DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t<6:=(Nat.mod_lt _ pos).trans_le l.2
    change p ((i%DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t)%6)=p i
    rw [Nat.mod_eq_of_lt small]
    rcases lt_or_eq_of_le hi with lt|rfl
    · rw [Nat.mod_eq_of_lt lt]
    · rw [Nat.mod_self,periodic]
  have sRange (s:I) : «prefix» W.hops s.val+(W.hops s).val≤DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t := by
    have bound:=prefix_mono W.hops (show s.val+1≤10 by have:=s.isLt;omega)
    rw [full] at bound
    simpa only [«prefix»,Nat.mod_eq_of_lt s.isLt,Fin.eta] using bound
  have forE (e:J×J) (he:e∈DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots t) : 2-(DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.shared t e.1 e.2).card≤(occurrences t x e).card := by
    let S:=DiskCovering.N30.Lower.B17.Base16.B16.TenContour.stations M P hk v e
    have crossing (s:↥S) : ∃j:J,j<W.hops s.val ∧ edge (W.vertex s.val j) (W.vertex s.val (j+1))=e := by
      have sp:=(Finset.mem_filter.mp s.prop).2
      have on:s.val∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk:=by
        have de:v e.1∈deepSites M.diagram.center:=H.geometry.labels ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,v e.1,de,(Finset.mem_filter.mp sp.1).2.symm⟩
      exact tick t _ _ _ _ _ (W.active _ on) e he sp.1 sp.2
    choose jump jumps using crossing
    let idx (s:↥S):=«prefix» W.hops s.val.val+(jump s).val
    have ordered (s u:↥S) (lt:s.val<u.val) : idx s< idx u := by
      have lim:=prefix_mono W.hops (show s.val.val+1≤u.val.val from lt)
      simp only [«prefix»,Nat.mod_eq_of_lt s.val.isLt,Fin.eta] at lim
      have high:=(jumps s).1
      change (jump s).val<(W.hops s.val).val at high
      dsimp only [idx];omega
    have inj:Function.Injective idx:=by
      intro s u eq
      by_contra ne
      rcases lt_or_gt_of_ne (fun e=>ne (Subtype.ext e)) with lt|gt
      · exact (ne_of_lt (ordered s u lt)) eq
      · exact (ne_of_lt (ordered u s gt)) eq.symm
    have valid (s:↥S) : idx s∈occurrences t x e := by
      have j:=(jumps s).1
      have high:=sRange s.val
      have room:(jump s).val+1≤(W.hops s.val).val:=j
      have n:idx s<DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t:=by dsimp only [idx];omega
      have next:(jump s+1).val=(jump s).val+1:=by change ((jump s).val+1)%4=_;have:=(W.hops s.val).isLt;omega
      have left:x ⟨(idx s)%6, Nat.mod_lt _ (by decide)⟩=p (idx s):=by simpa only [Nat.mod_eq_of_lt n] using modulus (idx s) n.le
      have pj:=agrees s.val s.val.isLt (jump s+1) (by change (jump s+1).val≤_;omega)
      rw [next,←Nat.add_assoc] at pj
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr n,?_⟩
      change edge (x ⟨(idx s)%6, _⟩) (x ⟨(((idx s)+1)%DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t)%6, _⟩)=e
      rw [left,modulus _ n]
      change edge (p («prefix» W.hops s.val.val+(jump s).val)) (p ((«prefix» W.hops s.val.val+(jump s).val)+1))=e
      rw [agrees s.val s.val.isLt (jump s) j.le,pj]
      exact (jumps s).2
    have le:=Finset.card_le_card (show Finset.univ.image idx⊆occurrences t x e by
      intro q h;obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp h;exact valid s)
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,DiskCovering.N30.Lower.B17.Base16.B16.TenContour.edge_count M P T hk H e he] at le
    exact le
  obtain ⟨base,rev,baseHi,tape⟩:=identify t x forE
  refine ⟨base,rev,baseHi,?_⟩
  intro s j hj
  let m:=«prefix» W.hops s.val+j.val
  have high:m≤DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t:=(Nat.add_le_add_left hj _).trans (sRange s)
  have small:m%DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t<DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t:=Nat.mod_lt _ (by have:=sizes t;omega)
  have cast:(⟨(m%DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t)%6, Nat.mod_lt _ (by decide)⟩:Fin 6).val=m%DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t:=Nat.mod_eq_of_lt (small.trans_le (sizes t).2)
  have row:=tape ⟨(m%DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t)%6, Nat.mod_lt _ (by decide)⟩ (cast.symm ▸ small)
  rw [cast,modulus m high] at row
  exact (agrees s s.isLt j hj).symm.trans row

include T H in
theorem physical : ∃(base:Fin 6)(rev:Bool)(rename:J→J),base.val<DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t ∧ Function.Bijective rename ∧
    (∀i j,graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) (rename i) (rename j)=graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask t) i j) ∧
    ∀(s:I)(j:J),j≤W.hops s → W.vertex s j=rename (atModel t rev base.val ((«prefix» W.hops s.val+j.val)%DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t)) := by
  obtain ⟨base,rev,lim,word⟩:=standard M P T hk H W
  exact ⟨base,rev,id,lim,Function.bijective_id,fun _ _=>rfl,word⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenTape
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g}
variable {F : LongCells.Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (hb : (((Classification.MinimumStress.original M).val).B)=16)

/-- Full ordered three-face fan. The distinctness of all four path vertices
and of all three original face identifiers is retained. -/
structure TripleFan (j : ℕ) where
  sites : Fin 4 ↪ Fin (((Classification.MinimumStress.original M).val).m)
  faces : Fin 3 ↪ (((Classification.MinimumStress.original M).val).Face)
  start : sites 0=LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j))
  stop : sites 3=LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle (LongCells.SixPlain.Strips.Eleven.Supplement.Short.after j))
  marks : ∀ i : Fin 3, Mark (Classification.MinimumStress.original M).val rev (faces i) (sites i.castSucc) (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle j)) (sites i.succ)
  inside : ∀ i : Fin 3, faces i∈LongCells.SixPlain.Strips.Eleven.innerStar R (LongCells.SixPlain.Strips.Whole.index R rev j)

theorem tripleFan {j : ℕ} (hk : R.K=11) (hj : j<11) (s : Fin R.K)
    (atS : LongCells.SixPlain.Strips.Whole.index R rev j=s) (t : Fan R s) (size : t.length=4) :
    Nonempty (TripleFan M R (rev:=rev) hb j) := by
  let sites : Fin 4 ↪ Fin (((Classification.MinimumStress.original M).val).m) := ⟨fun i=>readSite t rev (i.cast size.symm),
    (readSite_injective t rev).comp (finCongr size.symm).injective⟩
  have facesLen : 3=t.length-1 := by omega
  let faces : Fin 3 ↪ (((Classification.MinimumStress.original M).val).Face) := ⟨fun i=>readFace t rev (i.cast facesLen),
    (readFace_injective t rev).comp (finCongr facesLen).injective⟩
  obtain ⟨start,stop⟩ := read_endpoints t rev hj hk atS
  refine ⟨⟨sites,faces,?_,?_,?_,?_⟩⟩
  · rw [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name]
    exact start
  · rw [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name]
    change readSite t rev ⟨3,_⟩=_
    rw [show (⟨3,_⟩:Fin t.length)=⟨t.length-1,by omega⟩ from Fin.ext (by simp [size])]
    exact stop
  · intro i
    have m := read_marks M R s t rev (i.cast facesLen)
    rw [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name,atS]
    exact m
  · intro i
    rw [atS]
    exact readFace_inner t rev (i.cast facesLen)

theorem left_triple (G : TripleFan M R (rev:=rev) hb 3) (T : LongCells.SixPlain.Strips.Inside.Sides M R rev) :
    G.faces 2=T.left ∧ G.sites 2=T.y := by
  have m := LongCells.SixPlain.Strips.Windows.rotate_mark M (G.marks 2)
  change Mark (Classification.MinimumStress.original M).val rev _ (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 35) (G.sites 3) (G.sites 2) at m
  rw [G.stop] at m
  change Mark (Classification.MinimumStress.original M).val rev _ (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 35) (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 32) (G.sites 2) at m
  rw [show 35=LongCells.SixPlain.Strips.Whole.shellNode 3 from rfl,show 32=LongCells.SixPlain.Strips.Whole.shellNode 4 from rfl,LongCells.SixPlain.Strips.Whole.shell_name,LongCells.SixPlain.Strips.Whole.shell_name] at m
  exact mark_unique M m T.leftMark

theorem right_triple (G : TripleFan M R (rev:=rev) hb 5) (T : LongCells.SixPlain.Strips.Inside.Sides M R rev) :
    G.faces 0=T.right ∧ G.sites 1=T.z := by
  have m := G.marks 0
  change Mark (Classification.MinimumStress.original M).val rev _ (G.sites 0) (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 36) (G.sites 1) at m
  rw [G.start] at m
  change Mark (Classification.MinimumStress.original M).val rev _ (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 32) (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 36) (G.sites 1) at m
  rw [show 32=LongCells.SixPlain.Strips.Whole.shellNode 4 from rfl,show 36=LongCells.SixPlain.Strips.Whole.shellNode 5 from rfl,LongCells.SixPlain.Strips.Whole.shell_name,LongCells.SixPlain.Strips.Whole.shell_name] at m
  exact mark_unique M m T.rightMark

theorem euler_fans (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (H : FullReadings M C h) (hk : H.rim.K=11)
    (word : LongCells.SixPlain.Strips.Whole.digits H.rim rev∈LongCells.SixPlain.Strips.Inside.finalWords) (T : LongCells.SixPlain.Strips.Inside.Sides M H.rim rev) (ne : T.left≠T.right) :
    ∃ (L : TripleFan M H.rim (rev:=rev) (M.trace_initial.symm ▸ hb) 3)
      (U : TripleFan M H.rim (rev:=rev) (M.trace_initial.symm ▸ hb) 5) (mid : (((Classification.MinimumStress.original M).val).Face)),
      L.faces 2=T.left ∧ L.sites 2=T.y ∧ U.faces 0=T.right ∧ U.sites 1=T.z ∧
      Mark (Classification.MinimumStress.original M).val rev mid T.y (H.rim.shell H.rim.mark) T.z ∧
      LongCells.SixPlain.Strips.Eleven.innerStar H.rim H.rim.mark={T.left,mid,T.right} ∧ mid≠T.left ∧ mid≠T.right := by
  let R := H.rim
  have hRK : R.K = 11 := hk
  have b : (((Classification.MinimumStress.original M).val).B)=16 := M.trace_initial.symm ▸ hb
  have hm : (((Classification.MinimumStress.original M).val).m)=30 := M.trace_initial.symm ▸ hn
  obtain ⟨center,_,l,u,_⟩ := (adjacent_census M hn hb S A two H hk word T).2 ne
  have only := only_euler_word M hn hb S A two H hk word T ne
  have fan (j : ℕ) (slot : j=3 ∨ j=5) : Nonempty (TripleFan M R (rev:=rev) b j) := by
    let s := LongCells.SixPlain.Strips.Whole.index R rev j
    obtain ⟨t⟩ := original M hn hb _ _ R s
    have nj : j < R.K := by rcases slot with rfl | rfl <;> omega
    have deg : (neighbors (((Classification.MinimumStress.original M).val).center) (R.shell s)).card = 5 := by rcases slot with rfl | rfl <;> assumption
    have width : (LongCells.SixPlain.Strips.Whole.digits R rev)[j]! = 0 := by rw [only]; rcases slot with rfl | rfl <;> decide
    have digit := LongCells.SixPlain.Strips.Whole.slot_eq R rev nj
    have cnt := LongCells.SixPlain.Strips.Eleven.inner_count R b s
    rw [← face_count R s t] at cnt
    change (LongCells.SixPlain.Strips.Whole.digits R rev)[j]! = R.count s at digit
    exact tripleFan M R b hk (by omega) s rfl t (by omega)
  obtain ⟨L⟩ := fan 3 (Or.inl rfl)
  obtain ⟨U⟩ := fan 5 (Or.inr rfl)
  have yz := (LongCells.SixPlain.Strips.Eleven.Deep.original M hn hb S A two H word T).1
  have central := LongCells.SixPlain.Strips.Eleven.three_faces M R hm b T.leftMark T.rightMark T.left_inner T.right_inner ne yz
  rw [LongCells.SixPlain.Strips.Whole.mark_index] at central
  have cnt := LongCells.SixPlain.Strips.Eleven.inner_count R b R.mark
  rw [R.center] at cnt
  change (neighbors (((Classification.MinimumStress.original M).val).center) (R.shell R.mark)).card=8 at center
  obtain ⟨mid,m,exactSet,ml,mr⟩ := central.2 (by omega)
  have ls := left_triple M R b L T
  have us := right_triple M R b U T
  dsimp only at m
  rw [LongCells.SixPlain.Strips.Whole.mark_index] at m
  exact ⟨L,U,mid,ls.1,ls.2,us.1,us.2,m,exactSet,ml,mr⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourMount
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.TwoFanJunctions
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.B16.StarFaceGeometry
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder Separator.SmallSide
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=12) (S : Spine M.diagram (originalBlock M.root))

def points (d : I) (b : Bool) (j : V) : Fin M.diagram.m :=
  if h : j.val<12 then site M P hk (d+⟨j.val,h⟩) else if j=12 then (if b then S.y else S.x)
    else if j=13 then (if b then S.x else S.y)
    else P.support ((d+⟨(j.val-14)%12,Nat.mod_lt _ (by decide)⟩).cast hk.symm)

include T in
theorem frame (_hm : M.diagram.m=30) (_hb : M.diagram.B=16) (d : I) (b : Bool) (table : R→Finset V)
    (outerTags : ∀j:I,table (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim j)={DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim j,embed (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell j),embed (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (j+1))})
    (actual : (Finset.univ.image (fun j:Fin 14=>table (embed j))).image (Finset.image (points M P hk S d b))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)) : Nonempty (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourBill.Frame D table) := by
  let v:=points M P hk S d b
  let id:=fun j:I=>(d+j).cast hk.symm
  let O:=fun j:I=>P.outsideFace (id j)
  let sh:=fun j:I=>P.vertex (id j)
  let ow:=fun j:I=>P.support (id j)
  have id_on : Function.Surjective id := by
    intro j
    refine ⟨j.cast hk-d,?_⟩
    dsimp only [id]
    rw [show d+(j.cast hk-d)=j.cast hk by abel]; ext; rfl
  have step (j : I) : finRotate P.size (id j)=id (j+1) := by
    apply Fin.ext
    simp only [id,←add_assoc,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,Fin.val_add,Fin.val_one,hk]
  have extFaces (j : I) : (O j).val={ow j,sh j,sh (j+1)} := by
    rw [show (O j).val=_ from P.outside_vertices (id j),step]
    simp only [sh,ow];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  have shell (j : I) : v (embed (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell j))=sh j := by
    dsimp only [v,points];rw [dite_eq_left (show (embed (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell j)).val<12 from j.isLt)];rfl
  have owner (j : I) : v (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim j)=ow j := by
    have hlt : ¬(DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim j).val<12 := by change ¬(14+j.val<12);omega
    have ne12 : DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim j≠12 := by intro e;have k:=congrArg Fin.val e;change 14+j.val=12 at k;omega
    have ne13 : DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim j≠13 := by intro e;have k:=congrArg Fin.val e;change 14+j.val=13 at k;omega
    dsimp only [v,points]
    rw [dite_eq_right hlt,ite_eq_right ne12,ite_eq_right ne13]
    congr 1;ext;change (d.val+((14+j.val)-14)%12)%12=(d.val+j.val)%12
    simp [Nat.mod_eq_of_lt j.isLt]
  have h (j:Fin 14) : (table (embed j)).image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) := by
    rw [←actual]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let core:=fun j:Fin 14=>(⟨(table (embed j)).image v,(Finset.mem_filter.mp (h j)).1⟩:M.diagram.Face)
  let F:=fun i:R=>if h:i.val<14 then core ⟨i.val,h⟩ else O ⟨(i.val-14)%12,Nat.mod_lt _ (by decide)⟩
  have first (j:Fin 14) : F (embed j)=core j := dite_eq_left j.isLt
  have last (j:I) : F (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim j)=O j := by
    simp [F,DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim,Nat.mod_eq_of_lt j.isLt]
  have ids (i : R) : (F i).val=(table i).image v := by
    by_cases c : i.val<14
    · let j:Fin 14:=⟨i.val,c⟩
      have e : i=embed j:=Fin.ext rfl
      rw [e,first]
    · let j:I:=⟨i.val-14,by have := i.isLt;omega⟩
      have e : i=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim j:=Fin.ext (by change i.val=14+(i.val-14);omega)
      rw [e,last,extFaces,outerTags j]
      simp only [Finset.image_insert,Finset.image_singleton,owner,shell]
  have center : Finset.univ.image (fun j:Fin 14=>F (embed j))=layer D (Q D) 3 := by
    ext f
    rw [core_iff]
    have defn : f.val∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) ↔ f.val⊆Q D := by
      simp only [DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets,Finset.mem_filter,f.prop,true_and,T.full]
    rw [←defn,←actual,Finset.image_image]
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨j,e⟩=>⟨j,(ids _).symm.trans (congrArg Subtype.val e)⟩,
      fun ⟨j,e⟩=>⟨j,Subtype.ext ((ids _).trans e)⟩⟩
  have out_eq : Finset.univ.image (fun j:I=>F (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim j))=layer D (Q D) 2 := by
    ext f
    simp only [Finset.mem_image,Finset.mem_univ,true_and,layer,Finset.mem_filter]
    change (∃ a, F (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim a) = f) ↔ (f.val ∩ interiorSites M.diagram.center).card = 2
    rw [←T.full,two_iff_rim M P T.full f]
    exact ⟨fun ⟨j,e⟩=>⟨id j,(last j ▸ e).symm⟩,fun ⟨j,e⟩=>by obtain ⟨k,rfl⟩:=id_on j;exact ⟨k,(last k).trans e.symm⟩⟩
  have sz:=T.marked.shape.faces
  have census:=T.marked.shape.partition
  rw [←DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq D] at sz
  have dc : (deepSites M.diagram.center).card=2 := by rw [S.deep];exact Finset.card_pair S.xy
  have szC : (layer D (Q D) 3).card=14 := by
    rw [show layer D (Q D) 3=faces M.diagram.center (originalBlock M.root) by ext f;simp only [core_iff,faces,Finset.mem_filter,Finset.mem_univ,true_and,T.full]]
    omega
  have szR : (layer D (Q D) 2).card=12 := by
    change (Finset.univ.filter (fun f:M.diagram.Face=>(f.val∩interiorSites M.diagram.center).card=2)).card=12
    rw [←T.full,two_count M P T.full,hk]
  have all : Finset.univ.image F=layer D (Q D) 3∪layer D (Q D) 2 := by
    rw [←center,←out_eq,show (Finset.univ:Finset R)=Finset.univ.image embed∪Finset.univ.image DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim by decide,
      Finset.image_union,Finset.image_image,Finset.image_image]
    rfl
  have count : (Finset.univ.image F).card=(Finset.univ:Finset R).card := by
    rw [all,Finset.card_union_of_disjoint (by
      apply Finset.disjoint_left.mpr;intro f hi ho
      have c:=(Finset.mem_filter.mp hi).2;have r:=(Finset.mem_filter.mp ho).2;omega),szC,szR]
    decide
  have inj : Function.Injective F := fun i j e=>Finset.card_image_iff.mp count (Finset.mem_univ i) (Finset.mem_univ j) e
  have deep : v 12∈deepSites M.diagram.center := by cases e:b <;> simp [v,points,S.deep,e]
  have vOther : v 13≠v 12 := by cases e:b <;> simp [v,points,e,S.xy,S.xy.symm]
  have deepOther : v 13∈deepSites M.diagram.center := by cases e:b <;> simp [v,points,S.deep,e]
  have names (k : V) (small : k=12 ∨ k=13) (isDeep : v k∈deepSites M.diagram.center) (j : V) : v j=v k ↔ j=k := by
    by_cases c : j.val<12
    · have e : v j=sh ⟨j.val,c⟩:=dite_eq_left c
      have no : v j≠v k:= fun h=>(Finset.mem_sdiff.mp isDeep).2 (h ▸ (e.symm ▸ (Finset.mem_inter.mp (P.vertex_mem (id ⟨j.val,c⟩))).2))
      have ne : j≠k:=by rintro rfl;rcases small with rfl|rfl <;> norm_num at c
      simp [no,ne]
    · by_cases xl : j=12
      · rcases small with rfl|rfl <;> simp [xl,vOther.symm]
      · by_cases yl : j=13
        · rcases small with rfl|rfl <;> simp [yl,vOther]
        · have out : v j∈unitBoundaryCells M.diagram.center := by
            dsimp only [v,points];rw [dite_eq_right c,ite_eq_right xl,ite_eq_right yl];exact P.support_outer _
          have no : v j≠v k:=fun e=>mem_interiorSites.mp (Finset.mem_sdiff.mp isDeep).1 (e ▸ out)
          rcases small with rfl|rfl <;> simp [no,xl,yl]
  have own (j:I) : sector D (Finset.univ\Q D) (F (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim j))=angleAt (v (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim j)) (F (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.rim j)) := by
    rw [last,owner,sector_on,extFaces]
    have si (k:I) : sh k∈Q D:=show sh k∈interiorSites M.diagram.center from T.full ▸ (Finset.mem_inter.mp (P.vertex_mem (id k))).1
    have oo : ow j∉Q D:=fun h=>mem_interiorSites.mp h (P.support_outer _)
    have only : ({ow j,sh j,sh (j+1)}:Finset _)∩(Finset.univ\Q D)={ow j} := by
      ext u
      simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨e|e|e,k⟩
        · exact e
        · exact (k (e.symm ▸ si j)).elim
        · exact (k (e.symm ▸ si (j+1))).elim
      · rintro rfl;exact ⟨Or.inl rfl,oo⟩
    rw [only,Finset.sum_singleton]
  exact ⟨⟨v,F,ids,inj,deep,names 12 (Or.inl rfl) deep,deepOther,names 13 (Or.inr rfl) deepOther,center,out_eq,own⟩⟩

include T in
theorem excludes (hm : M.diagram.m=30) (hb : M.diagram.B=16) (d : I) (b : Bool) (m : Mdl)
    (actual : (orig m).image (Finset.image (points M P hk S d b))=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)) : False := by
  obtain ⟨F⟩:=frame M P T hk S hm hb d b (fset m) (fun j=>((verified m).2.2.2.1 j).2) actual
  exact lt_asymm (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourBill.ceiling D m F (M.diagram.rho_lt.trans radius_lt_upperRadius))
    (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAnnulus.four_floor M P T hm hb)

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourMount
end
