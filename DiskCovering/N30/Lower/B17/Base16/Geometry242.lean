module

public import DiskCovering.N30.Lower.B16.K10.QuadData
meta import DiskCovering.N30.Lower.B16.K10.QuadData
public import DiskCovering.N30.Lower.B16.K12.AreaPriceFast
meta import DiskCovering.N30.Lower.B16.K12.AreaPriceFast
public import DiskCovering.N30.Lower.B17.Base16.Geometry241
meta import DiskCovering.N30.Lower.B17.Base16.Geometry241
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadPlacement
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ThreeEdge Classification.ShortSeparator
open DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z shell deep)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels (V R embed core edge owner)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels (slot)
open Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadModels
open scoped BigOperators
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11)
variable {k:DiskCovering.N30.Lower.B17.Base16.B16.ElevenResidual.Model} (S:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk k)
variable (c:Case) (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenAnnulusFrame.Reading M P hk S (table c))

def back:=decide ((S.action/6)%2=1)
def tag (d:I) : I:=if back M P hk S then start c+3-d else start c+d
def origin:=slot S.start S.action (tag M P hk S c 0)

theorem shellName (d:I) :
    S.point (shell (tag M P hk S c d))=vertex M P hk (origin M P hk S c) d := by
  rw [S.rim_order]
  apply congrArg (site M P hk)
  by_cases rev:(S.action/6)%2=1 <;> simp [tag,origin,back,ElevenOriginalModels.slot,rev] <;> abel

private theorem deep_or_shell (j:Z) : S.point j∈Q D := by
  have all : ∀u:Z,(∃a:I,u=shell a) ∨ ∃b:Fin 3,u=deep b:=by decide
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
  by_cases rev:(S.action/6)%2=1 <;> simp [back,tag,rev] at a b ⊢ <;>
    simpa only [root,last,H.coreNames] using And.intro a b

include H in
theorem chord : DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord M P hk (origin M P hk S c) := by
  have e:=(ends M P hk S c H).2
  have n:=names M P hk S c H
  dsimp only [DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.Chord]
  rw [←n.1,←n.2]
  cases back M P hk S
  · simp only [Bool.false_eq_true,↓reduceIte];exact e
  · simp only [↓reduceIte];exact e.symm

variable (C:DiskCovering.N30.Lower.B17.Base16.B16.MaximalQuad.Cap M P T hk (origin M P hk S c))

private theorem ownerNames :
    (if back M P hk S then H.v (owner (start c+3)) else H.v (owner (start c-1)))=M.diagram.boundary.owner C.a ∧
    (if back M P hk S then H.v (owner (start c-1)) else H.v (owner (start c+3)))=M.diagram.boundary.owner (path D C.a C.k) := by
  rw [C.leftOwner,C.rightOwner]
  by_cases rev:(S.action/6)%2=1
  · simp only [back,decide_eq_true rev,↓reduceIte,ite_eq_left rev,H.outerNames,DiskCovering.N30.Lower.B17.Base16.B16.ElevenAnnulusFrame.ownerIndex,origin,tag,ElevenOriginalModels.slot]
    constructor <;> apply congrArg (fun j:I=>P.support (j.cast hk.symm)) <;> abel
  · simp only [back,decide_eq_false rev,Bool.false_eq_true,↓reduceIte,ite_eq_right rev,H.outerNames,DiskCovering.N30.Lower.B17.Base16.B16.ElevenAnnulusFrame.ownerIndex,origin,tag,ElevenOriginalModels.slot]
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
    DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadModels.dot (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadBill.dist M P hk S c H (DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadModels.cut c j))=
    DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod D (M.diagram.boundary.owner C.a) C.C.p+DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod D C.C.p C.C.s+
      DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod D C.C.s (M.diagram.boundary.owner (path D C.a C.k)) := by
  have rim:=names M P hk S c H
  have outer:=ownerNames M P T hk S c H C
  have swap (a b:Fin M.diagram.m) : DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod D a b=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod D b a := by
    unfold DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.rod;rw [sqDist_swap]
  simp only [DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadModels.dot,DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadModels.cut,base,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one,DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadBill.rodEq]
  rw [C.first,C.last,←rim.1,←rim.2,←outer.1,←outer.2]
  cases back M P hk S
  · simp only [Bool.false_eq_true,↓reduceIte]
  · simp only [↓reduceIte]
    rw [swap (H.v (owner (start c+3))) (H.v (last c)),swap (H.v (last c)) (H.v (root c)),swap (H.v (root c)) (H.v (owner (start c-1)))]
    ring

include T hk S H in
theorem impossible (hm:M.diagram.m=30) (hb:M.diagram.B=16) (matchRow:agrees k c) : False := by
  obtain ⟨C⟩:=DiskCovering.N30.Lower.B17.Base16.B16.MaximalQuad.physical M P T hk hm hb _ (chord M P hk S c H)
  have degree:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.star_degree M P T S.point S.point.injective k.faces S.originalFaces (deep (center c)) (S.inside _)
  have w:=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourExit.width M P T hk _ C hm hb (S.inside (center c)) (degree.symm.trans matchRow.2)
  let r:=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourTariff.row 2
  have floor:=DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget.lower D (M.diagram.rho_lt.trans radius_lt_upperRadius) hb 2 C.C (w.trans rfl)
    (Classification.ThreeEdge.no_ears_injective D (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb))
  have ub : DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadBill.dist M P hk S c H (base c)≤4 := by
    rw [base,DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadBill.rodEq]
    have rad:=Classification.ShortCaps.rod D (ends M P hk S c H).2
    apply (div_le_iff₀ (show 0<upperRadius^2 by norm_num [upperRadius,upperRadiusQ])).mpr
    nlinarith only [rad,pow_le_pow_left₀ M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le 2]
  have cap:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadBill.ceiling M P T hk S c H matchRow ub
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
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadPlacement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenFourExit
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (Placement)
noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)

include T in
/-- Every one of the 3,889 sixteen-face tables with two deep four-stars
is impossible on the original annulus. All twenty-six faces and all
shared length transfers occur in the same physical placement. -/
theorem at_most_one {k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl} (S:Placement M P hk k) (hm:M.diagram.m=30) (hb:M.diagram.B=16) :
    (DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.few k).card≤1 := by
  by_contra! two
  obtain ⟨m,eq⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.«matches» two
  obtain ⟨R⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenAnnulusFrame.physical M P T hk S (DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.fset m) eq
    (fun j=>((DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.verified m).2.2.1 j).2)
  choose leaf center using DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.centered m
  have deep (b:Bool) : R.v (DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.center m b)∈deepSites M.diagram.center:=by rw [center b,R.coreNames];exact S.inside _
  have unique (b:Bool) (j:DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.V) : R.v j=R.v (DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.center m b) ↔ j=DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.center m b:=by
    rw [center b];exact R.coreUnique _ _
  let frame:DiskCovering.N30.Lower.B17.Base16.B16.TenFourBill.Frame D m (DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.fset m):=⟨R.v,R.F,R.tags,R.injective,deep,unique,R.central,R.collar,R.owner⟩
  exact (not_lt_of_gt (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAnnulus.four_nine_floor M P T hm hb))
    (DiskCovering.N30.Lower.B17.Base16.B16.TenFourBill.ceiling D m frame (M.diagram.rho_lt.trans radius_lt_upperRadius))

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenFourExit
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenQuadModels
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (I Z shell deep)
open DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels (V R Edge edge core rim embed owner)
open scoped BigOperators
noncomputable section

abbrev Case:=Fin 2432
def data:=DiskCovering.N30.Lower.B16.K10.TenQuadData.rows.decode.getD #[]
def hs:=DiskCovering.N30.Lower.B16.K10.TenQuadData.headers.decode.getD #[]
def slots:=DiskCovering.N30.Lower.B16.K10.TenQuadData.selected.decode.getD #[]
def lookup:=DiskCovering.N30.Lower.B16.K10.TenQuadData.index.decode.getD #[]
def code (c:Case) (i:R):=(data[26*c.val+i.val]?.getD 0).toNat
def header (c:Case):=(hs[c.val]?.getD 0).toNat
def start (c:Case) : I:=⟨header c%10, Nat.mod_lt _ (by decide)⟩
def center (c:Case) : Fin 4:=⟨(header c/10)%4, Nat.mod_lt _ (by decide)⟩
def missing (c:Case) : ℚ:=((header c/40:ℕ):ℚ)/10000
def q:ℚ:=7655/10000
def triple (c:Case) (i:R) : V×V×V:=let n:=code c i;(⟨(n%25)%24, Nat.mod_lt _ (by decide)⟩,⟨((n/25)%25)%24, Nat.mod_lt _ (by decide)⟩,⟨((n/625)%25)%24, Nat.mod_lt _ (by decide)⟩)
def table (c:Case) (i:R):=let t:=triple c i;({t.1,t.2.1,t.2.2}:Finset V)
def root (c:Case) : V:=embed (shell (start c))
def last (c:Case) : V:=embed (shell (start c+3))
def base (c:Case) : Edge:=edge (root c) (last c)
def cut (c:Case) : Fin 3→Edge := ![edge (owner (start c-1)) (root c),base c,edge (last c) (owner (start c+3))]
def starRow (j:Fin 4) : R:=Fin.castAdd 22 j
def payRow (c:Case) (j:Fin 17) : R:=⟨(slots[17*c.val+j.val]?.getD 0).toNat%26, Nat.mod_lt _ (by decide)⟩
def paid (c:Case) := Finset.univ.image starRow ∪ Finset.univ.image (payRow c)
def fee (c:Case) (j:Fin 17) := DiskCovering.N30.Lower.B16.K10.TenQuadData.charges[(code c (payRow c j)/15625)-1]?.getD ⟨0,0,0,0,0,0⟩
def side (c:Case) (j:Fin 4):=let t:=triple c (starRow j);edge t.2.1 t.2.2
def corners (c:Case) (j:Fin 17) : Fin 3→Edge:=
  let t:=triple c (payRow c j);![edge t.2.2 t.2.1,edge t.1 t.2.2,edge t.2.1 t.1]
def weights (c:Case) (j:Fin 17) : Fin 3→ℚ:=let w:=fee c j; ![w.x,w.y,w.z]
def dot {α:Type*} [AddCommMonoid α] (x:Fin 3→α) := x 0+x 1+x 2
def window (c:Case):Finset Z := {shell (start c),shell (start c+1),shell (start c+2),shell (start c+3)}

def report (c:Case) : Prop :=
  (∀j:I,table c (rim j)={owner j,embed (shell j),embed (shell (j+1))}) ∧
  (∀j:Fin 4,(triple c (starRow j)).1=embed (deep (center c))) ∧
  (paid c).card=21 ∧ (∀i j:Fin 17,payRow c i=payRow c j → i=j) ∧
  Disjoint (Finset.univ.image starRow) (Finset.univ.image (payRow c)) ∧
  (∃j:Fin 16,root c∈table c (core j) ∧ last c∈table c (core j)) ∧
  (∀i∈paid c,∃j:Z,j∉window c ∧ embed j∈table c i) ∧
  (∀i∈paid c,∃x y:Z,x≠y ∧ embed x∈table c i ∧ embed y∈table c i) ∧
  (∀j:Fin 17,(fee c j).a=0 ∧ (fee c j).b=0 ∧ 0≤(fee c j).cap ∧
    (code c (payRow c j)/15625)-1<DiskCovering.N30.Lower.B16.K10.TenQuadData.charges.size) ∧
  0≤missing c ∧ (∑j:Fin 17,(fee c j).cap)+4*missing c<34.335

instance (c:Case) : Decidable (report c):=by unfold report;infer_instance

set_option maxRecDepth 100000 in
theorem valid : ∀c:Case,report c := by native_decide

theorem pay_inj (c:Case) : Function.Injective (payRow c):=fun i j e=>(valid c).2.2.2.1 i j e

def coeff (c:Case) (j:Fin 17) (e:Edge):=dot (fun i=>if e=corners c j i then weights c j i else 0)

set_option maxRecDepth 100000 in
theorem balance : ∀c:Case,∀e:Edge,
    (∑j:Fin 17,coeff c j e)+(if e=base c then missing c else 0)=
      (∑j:Fin 4,if e=side c j then (1/4:ℚ) else 0)+dot (fun j=>if e=cut c j then q else 0) := by native_decide

set_option maxRecDepth 100000 in
theorem checks : DiskCovering.N30.Lower.B16.K10.TenQuadData.charges.all DiskCovering.N30.Lower.B16.K12.TwelveAreaPriceFast.checkFast=true := by native_decide

theorem scalar (c:Case) (j:Fin 17) : DiskCovering.N30.Lower.B16.K12.TwelveAreaPriceFast.checkFast (fee c j)=true := by
  have h:=((valid c).2.2.2.2.2.2.2.2.1 j).2.2.2
  simpa [fee,h] using Array.all_eq_true.mp checks _ h

def agrees (k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl) (c:Case) :=
  ((Finset.univ:Finset (Fin 16)).image (fun j=>table c (core j))=(DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.faces k).image (Finset.image embed)) ∧
    ((DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.faces k).filter (fun f=>deep (center c)∈f)).card=4

instance (k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl) (c:Case) : Decidable (agrees k c):=by unfold agrees;infer_instance

set_option maxRecDepth 100000 in
private theorem all : ∀k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl,3205≤k.val → (DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.few k).card≤1 →
    let n:=(lookup[k.val]?.getD 0).toNat
    if h:n-1<2432 then 0<n ∧ agrees k ⟨n-1,h⟩ else False := by native_decide

theorem «matches» (k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl) (supp:3205≤k.val) (one:(DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.few k).card≤1) : ∃c:Case,agrees k c := by
  have h:=all k supp one
  dsimp only at h
  by_cases hc : (lookup[k.val]?.getD 0).toNat-1<2432
  · rw [dite_eq_left hc] at h
    exact ⟨_,h.2⟩
  · rw [dite_eq_right hc] at h
    exact h.elim

def payment (c:Case) (j:Fin 17) (d:Edge→ℝ):=dot (fun i=>(weights c j i:ℝ)*d (corners c j i))

theorem charge_sum (c:Case) (d:Edge→ℝ) :
    (∑j:Fin 17,payment c j d)+(missing c:ℝ)*d (base c)=
      (1/4:ℝ)*(∑j:Fin 4,d (side c j))+(q:ℝ)*dot (fun j=>d (cut c j)) := by
  have term (u:Edge) (w:ℚ) : (∑e:Edge,((if e=u then w else 0:ℚ):ℝ)*d e)=(w:ℝ)*d u := by
    calc (∑e:Edge,((if e=u then w else 0:ℚ):ℝ)*d e)
        = ∑e:Edge,if e=u then (w:ℝ)*d e else 0 := Finset.sum_congr rfl fun e _=>by by_cases h : e=u <;> simp [h]
      _ = (w:ℝ)*d u := by rw [Finset.sum_ite_eq'];simp
  have one (j:Fin 17) : (∑e:Edge,(coeff c j e:ℝ)*d e)=payment c j d := by
    simp only [coeff,payment,dot,Rat.cast_add,add_mul,Finset.sum_add_distrib,term]
  have r (e:Edge) : (∑j:Fin 17,(coeff c j e:ℝ))+(if e=base c then (missing c:ℝ) else 0)=
      (∑j:Fin 4,if e=side c j then (1/4:ℝ) else 0)+dot (fun j=>if e=cut c j then (q:ℝ) else 0) := by
    have h:=congrArg (Rat.cast (K:=ℝ)) (balance c e)
    simp only [dot,Rat.cast_add,Rat.cast_sum] at h ⊢
    have h1 : ((if e=base c then missing c else 0:ℚ):ℝ)=if e=base c then (missing c:ℝ) else 0 := by
      by_cases hb : e=base c <;> simp [hb]
    have h2 : (∑j:Fin 4,((if e=side c j then (1/4:ℚ) else 0:ℚ):ℝ))=∑j:Fin 4,if e=side c j then (1/4:ℝ) else 0 :=
      Finset.sum_congr rfl fun j _=>by by_cases hs : e=side c j <;> simp [hs]
    have h3 (j:Fin 3) : ((if e=cut c j then q else 0:ℚ):ℝ)=if e=cut c j then (q:ℝ) else 0 := by
      by_cases hc : e=cut c j <;> simp [hc]
    rw [h1,h2,h3 0,h3 1,h3 2] at h
    exact h
  have s:=Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun e _=>congrArg (fun z:ℝ=>z*d e) (r e))
  simp only [dot,add_mul,Finset.sum_add_distrib,Finset.sum_mul,ite_mul,zero_mul] at s
  rw [Finset.sum_comm (f:=fun e j=>(coeff c j e:ℝ)*d e)] at s
  simp_rw [one] at s
  rw [Finset.sum_comm (f:=fun e j=>if e=side c j then (1/4:ℝ)*d e else 0)] at s
  simpa [dot,Finset.mul_sum,mul_add] using s

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenQuadModels
end
