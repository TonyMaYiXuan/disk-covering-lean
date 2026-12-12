module

public import DiskCovering.N30.Lower.B17.Base16.Geometry023
meta import DiskCovering.N30.Lower.B17.Base16.Geometry023
meta import DiskCovering.N30.Lower.B17.Base16.Geometry188
public import DiskCovering.N30.Lower.B17.Base16.Geometry216
meta import DiskCovering.N30.Lower.B17.Base16.Geometry216
public import DiskCovering.N30.Lower.B17.Base16.Geometry220
meta import DiskCovering.N30.Lower.B17.Base16.Geometry220
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.OwnerAreaBudget
meta import DiskCovering.N30.Lower.Classification.OwnerAreaBudget
public import DiskCovering.N30.Lower.Classification.ThreeEdge.Sixteen
meta import DiskCovering.N30.Lower.Classification.ThreeEdge.Sixteen

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchLink
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.TwoFiveStars Classification.OwnerAreaBudget
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root

/-- All edges between original block sites occur on a central triangle.
This includes shell edges also incident to exterior faces. -/
theorem common {x y : Fin M.diagram.m} (full : Q=interiorSites M.diagram.center)
    (hx : x∈Q) (hy : y∈Q) (adjacent : VoronoiAdjacent M.diagram.center x y) :
    ∃f∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q,x∈f ∧ y∈f := by
  let a : Neighbor M.diagram.center Q x:=⟨y,adjacent,hy⟩
  have deep : deepSites M.diagram.center⊆Q:=by rw [full];exact Finset.sdiff_subset
  have pos:=original_restricted_degree_pos M.diagram.normalizedCover M.root M.deep deep
    (show 3≤((originalBlock M.root).card) by have h:=M.block_size;omega) hx a
  rw [restricted_degree_pairFaces M.diagram.normalizedCover] at pos
  obtain ⟨f,hf⟩:=Finset.card_pos.mp pos
  obtain ⟨inside,first,last⟩:=DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.mem_pairFaces.mp hf
  exact ⟨f.val,Finset.mem_filter.mpr ⟨f.property,inside⟩,first,last⟩

/-- A family of independent labelled interior sites charges disjoint true face
stars. The full 42-face area bound pays at most 4387 thousandths. -/
theorem budget {α : Type*} [DecidableEq α] (hm : M.diagram.m=30) (hb : M.diagram.B=16)
    (full : Q=interiorSites M.diagram.center) (A : Finset α) (v : α→Fin M.diagram.m)
    (injective : Function.Injective v) (inside : ∀i∈A,v i∈Q)
    (independent : ∀i∈A,∀j∈A,i≠j → ∀f∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q,v i∈f → v j∉f) :
    (∑i∈A,siteCredit (DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v i)))≤4387 := by
  let H:=fun i=>DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (v i)
  have dis (i:α) (hi:i∈A) (j:α) (hj:j∈A) (ne:i≠j) : Disjoint (H i) (H j) := by
    apply Finset.disjoint_left.mpr
    intro f fi fj
    have adjacent:=Classification.NineShellEars.face_adjacent D f (injective.ne ne) ((mem_star f _).mp fi) ((mem_star f _).mp fj)
    obtain ⟨g,hg,gi,gj⟩:=common M full (inside i hi) (inside j hj) adjacent
    exact independent i hi j hj ne g hg gi gj
  have paid:=Finset.sum_le_sum (s:=A) (fun i hi=>site_credit D (mem_interiorSites.mp (full ▸ inside i hi)))
  rw [←Finset.sum_biUnion dis,←Finset.sum_div,←Nat.cast_sum] at paid
  have total:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (A.biUnion H))
    (fun f _ _=>tax_nonneg M.diagram.normalizedCover (positive_radius D) f)
  have cap:=deficit_budget D hb (by decide) (by decide) (M.diagram.rho_lt.trans radius_lt_upperRadius)
  rw [hm] at cap
  have real : (↑(∑i∈A,siteCredit (DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v i))):ℝ)<4388 := by
    have bound : (deficitCap 30 16:ℝ)<4388/1000:=by norm_num [deficitCap,Classification.OwnerAreaBudget.support]
    linarith only [paid,total,cap,bound]
  have small : (∑i∈A,siteCredit (DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v i)))<4388:=by exact_mod_cast real
  omega

def OwnerProfile {α:Type*} [DecidableEq α] (fs:Finset (Finset α)) (degree:α→ℕ):Prop:=
  ∀A:Finset α,(∀i∈A,∀j∈A,i≠j → ∀f∈fs,i∈f → j∉f) →
    (∑i∈A,siteCredit (degree i))≤4387 ∧ OwnerDebit M (∑i∈A,siteCredit (degree i))

theorem owner_credit {α:Type*} [DecidableEq α] (A:Finset α) (v:α→Fin M.diagram.m) (inj:Function.Injective v)
    (full:Q=interiorSites M.diagram.center) (inside:∀i∈A,v i∈Q)
    (no:∀i∈A,∀j∈A,i≠j → ∀f∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q,v i∈f → v j∉f):
    OwnerDebit M (∑i∈A,siteCredit (DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v i))) := by
  let degree:=fun i=>DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v i)
  let E:=fun G:RadialStrictVoronoiCover M.count radius=>∃u:α→Fin G.m,
    (∀i∈A,u i∉unitBoundaryCells G.center) ∧ (∀i∈A,DiskCovering.N30.Lower.B16.Individual.StarPayments.degree G (u i)=degree i) ∧
    ∀i∈A,∀j∈A,i≠j → Disjoint (DiskCovering.N30.Lower.B16.StarFaceGeometry.star G.center (u i)) (DiskCovering.N30.Lower.B16.StarFaceGeometry.star G.center (u j))
  have now:E D:=by
    refine ⟨v,fun i hi=>mem_interiorSites.mp (full ▸ inside i hi),fun _ _=>rfl,?_⟩
    intro i hi j hj diff
    apply Finset.disjoint_left.mpr
    intro f fi fj
    have adj:=Classification.NineShellEars.face_adjacent D f (inj.ne diff) ((mem_star f _).mp fi) ((mem_star f _).mp fj)
    obtain ⟨g,member,one,two⟩:=common M full (inside i hi) (inside j hj) adj
    exact no i hi j hj diff g member one two
  have initial:E (original M).val:=M.trace_initial.symm ▸ now
  obtain ⟨u,interior,same,disjoint⟩:=initial
  let G:=(original M).val
  let r:=optimalRadius M.count
  let parts:=fun i=>DiskCovering.N30.Lower.B16.StarFaceGeometry.star G.center (u i)
  let cost:=fun f:G.Face=>(triangleCap:ℝ)*r^2-B15.PositiveCells.OriginalRows.originalArea M f
  change r^2*((↑(∑i∈A,siteCredit (degree i)):ℝ)/1000)≤∑f:G.Face,cost f
  calc
    _ = ∑i∈A,r^2*(siteCredit (degree i):ℝ)/1000 := by
      rw [Nat.cast_sum,←Finset.sum_div,←Finset.mul_sum];ring
    _ ≤ ∑i∈A,∑f∈parts i,cost f := Finset.sum_le_sum (fun i hi=>by
      rw [←same i hi];exact star_bill M _ (interior i hi))
    _ = ∑f∈A.biUnion parts,cost f := (Finset.sum_biUnion disjoint).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun f _ _=>
      sub_nonneg.mpr (B15.PositiveCells.OriginalRows.face_upper_precise M f))

theorem owner_profile {α:Type*} [DecidableEq α] (hm:M.diagram.m=30) (hb:M.diagram.B=16)
    (v:α→Fin M.diagram.m) (inj:Function.Injective v) (fs:Finset (Finset α))
    (actual:fs.image (Finset.image v)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q)
    (full:Q=interiorSites M.diagram.center) (inside:∀i,v i∈Q) (degree:α→ℕ)
    (same:∀i,degree i=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v i)):OwnerProfile M fs degree:=by
  intro A independent
  have no (i:α) (hi:i∈A) (j:α) (hj:j∈A) (ne:i≠j) (f:Finset (Fin M.diagram.m))
      (hf:f∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q) (fi:v i∈f) (fj:v j∈f):False:=by
    rw [←actual] at hf
    obtain ⟨g,member,rfl⟩:=Finset.mem_image.mp hf
    obtain ⟨x,gx,ex⟩:=Finset.mem_image.mp fi
    obtain ⟨y,gy,ey⟩:=Finset.mem_image.mp fj
    exact independent i hi j hj ne g member (inj ex ▸ gx) (inj ey ▸ gy)
  simp only [same]
  exact ⟨budget M hm hb full A v inj (fun i _=>inside i) no, owner_credit M A v inj full (fun i _=>inside i) no⟩

variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)

include T in
/-- The three central area budgets retain the angle prices of every true SSO.
The inequality applies to any selected family of real central faces. -/
theorem central_budget (hm : M.diagram.m=30) (hb : M.diagram.B=16) (F : Finset M.diagram.Face) {a : ℕ}
    (inside : F⊆Classification.B17Profile.SeventeenProfile.layer D (interiorSites M.diagram.center) 3)
    (paid : (a:ℝ)/1000≤∑f∈F,tax M.diagram.rho f) : a+594*P.size<9270 := by
  let U:=Classification.B17Profile.SeventeenProfile.layer D (interiorSites M.diagram.center) 3∪
    Classification.B17Profile.SeventeenProfile.layer D (interiorSites M.diagram.center) 2
  have hU:=M.diagram.rho_lt.trans radius_lt_upperRadius
  have debit:=Finset.sum_le_sum (s:=F) (fun f hf=>show tax M.diagram.rho f≤DiskCovering.N30.Lower.B17.Base16.B16.FourNineRods.debit D f from by
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.FourNineRods.debit,DiskCovering.N30.Lower.B17.Base16.B16.FourNineRods.base,DiskCovering.N30.Lower.B17.Base16.B16.FourNineRods.bill,ite_eq_left (inside hf)]
    unfold tax
    linarith only [DiskCovering.N30.Lower.B17.Base16.B16.FourNineRods.scaled D f hU,maximum_upper])
  have all:=Finset.sum_le_sum_of_subset_of_nonneg (show F⊆U from inside.trans Finset.subset_union_left)
    (fun f mem _=>DiskCovering.N30.Lower.B17.Base16.B16.FourNineRods.nonneg D hU mem)
  have bound:=DiskCovering.N30.Lower.B17.Base16.B16.FourNineLedger.total_area M P T hm hb
  have real : (a:ℝ)+594*(P.size:ℝ)<9270:=by linarith only [paid,debit,all,bound]
  exact_mod_cast real

include T in
/-- Three four-valent deep sites cannot occur in any of the three tight mothers. -/
theorem deep_fours (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    ((deepSites M.diagram.center).filter (fun z=>DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z=4)).card≤2 := by
  let A:=(deepSites M.diagram.center).filter (fun z=>DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z=4)
  let H:=fun i=>DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center i
  have dis (i:Fin M.diagram.m) (hi:i∈A) (j:Fin M.diagram.m) (hj:j∈A) (ne:i≠j) : Disjoint (H i) (H j) := by
    obtain ⟨di,vi⟩:=Finset.mem_filter.mp hi
    obtain ⟨dj,vj⟩:=Finset.mem_filter.mp hj
    apply Finset.disjoint_left.mpr
    intro f fi fj
    exact Classification.Quadrilateral.no_adjacent_four M (Finset.mem_sdiff.mp di).1 (Finset.mem_sdiff.mp dj).1 vi vj
      (Classification.NineShellEars.face_adjacent D f ne ((mem_star f _).mp fi) ((mem_star f _).mp fj))
  have each (i:Fin M.diagram.m) (hi:i∈A) : (1196:ℝ)/1000≤∑f∈H i,tax M.diagram.rho f := by
    obtain ⟨deep,degree⟩:=Finset.mem_filter.mp hi
    have h:=site_credit D (mem_interiorSites.mp (Finset.mem_sdiff.mp deep).1)
    rw [degree] at h
    exact h
  have total:=Finset.sum_le_sum (s:=A) each
  rw [Finset.sum_const,nsmul_eq_mul,←Finset.sum_biUnion dis] at total
  have paid : (↑(A.card*1196):ℝ)/1000≤∑f∈A.biUnion H,tax M.diagram.rho f := by push_cast;linarith only [total]
  have bound:=central_budget M P T hm hb (A.biUnion H) (fun f hf=>by
    obtain ⟨i,hi,hf⟩:=Finset.mem_biUnion.mp hf
    exact Classification.B17Profile.SeventeenProfile.at_deep D (Finset.mem_filter.mp hi).1 ((mem_star f i).mp hf)) paid
  change A.card≤2
  have lo:=T.sizes.1
  omega

end
end DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Ear
open DiskCovering.N30.Lower.B16.LongCells (kind)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Short

def count (k : Fin 3) := if k=0 then 2 else 3
def slot (k : Fin 3) := if k=2 then 5 else 3
def base (k : Fin 3) := if k=0 then 70 else 71

def tri (k : Fin 3) (i : Fin (count k)) : Tri :=
  match k.val,i.val with
  | 0,0 => (42,35,36) | 0,_ => (36,35,32)
  | 1,0 => (42,35,70) | 1,1 => (70,35,36) | 1,_ => (36,35,32)
  | _,0 => (32,36,35) | _,1 => (35,36,70) | _,_ => (70,36,46)

def fan (k : Fin 3) := List.ofFn (tri k)
def rods (w : List ℕ) (k : Fin 3) := [rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other w false) 16 35 33,rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other w true) 19 36 34] ++
  (((List.finRange (count k)).flatMap (fun i => (corners (tri k i)).map (edgeRod (base k+i.val)))) ++
    [rootRod 36 32 35 33,rootRod 35 32 36 34])

def Checked (c : Chart) (k : Fin 3) : Prop :=
  c.extraRods=rods c.word k ∧ c.faceBills=
    [⟨true,fan k,((15-count k:ℕ):ℚ)*triCap⟩,⟨false,outerFaces c.word (slot k) ++ fan k,starRate 5⟩] ∧
  DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.isPatch c.word (outerFaces c.word (slot k))=true ∧ (outerFaces c.word (slot k)).length+count k=5 ∧
  DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual c.word false=true ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual c.word true=true
instance (c : Chart) (k : Fin 3) : Decidable (Checked c k) := by unfold Checked; infer_instance

set_option maxRecDepth 100000 in
private theorem checked : (List.finRange 125).all (fun i => (List.finRange 3).all (fun k => let c:=chartAt i.val
  decide ((c.kind=.adjacentEar ∧ c.slot=slot k ∧ c.word[c.slot]!+2+count k=5) → Checked c k)))=true := by native_decide

theorem read (i : Fin 125) (k : Fin 3) (mode : (chartAt i.val).kind=.adjacentEar)
    (pos : (chartAt i.val).slot=slot k) (size : (chartAt i.val).word[(chartAt i.val).slot]!+2+count k=5) :
    Checked (chartAt i.val) k := of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp checked i (List.mem_finRange i)) k (List.mem_finRange k)) ⟨mode,pos,size⟩

private theorem distinct : (List.finRange 3).all (fun k => decide ((fan k).Nodup))=true := by native_decide
theorem injective (k : Fin 3) : Function.Injective (tri k) := List.nodup_ofFn.mp
  (of_decide_eq_true (List.all_eq_true.mp distinct k (List.mem_finRange k)))

def vertexOK (k : Fin 3) (v : ℕ) := decide (v=70 ∧ k≠0) ||
  (decide (v<70) && DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.memberSite 11 v)

private theorem vertices : (List.finRange 3).all (fun k => (List.finRange (count k)).all (fun i =>
    (corners (tri k i)).all (vertexOK k)))=true := by native_decide

theorem corner {k : Fin 3} (i : Fin (count k)) (v : ℕ) (seen : v∈corners (tri k i)) : vertexOK k v=true :=
  List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp vertices k (List.mem_finRange k)) i
    (List.mem_finRange i)) v seen

private theorem slots : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords.all (fun w => ([3,5]:List ℕ).all (fun j =>
  (List.finRange 3).any (fun k => decide (slot k=j ∧ w[j]!+2+count k=5) &&
    (List.finRange 125).any (fun i => decide (Matches (chartAt i.val) w j 5 .adjacentEar)))))=true := by native_decide

theorem lookup {w : List ℕ} (word : w∈DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords) {j : ℕ} (which : j=3 ∨ j=5) :
    ∃ k : Fin 3, slot k=j ∧ w[j]!+2+count k=5 ∧ ∃ i : Fin 125, Matches (chartAt i.val) w j 5 .adjacentEar := by
  obtain ⟨k,_,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp slots w word) j
    (by rcases which with rfl | rfl <;> decide))
  obtain ⟨size,found⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨equal,width⟩ := of_decide_eq_true size
  obtain ⟨i,_,row⟩ := List.any_eq_true.mp found
  exact ⟨k,equal,width,i,of_decide_eq_true row⟩

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Ear
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Equality
open DiskCovering.N30.Lower.B16.LongCells (kind)
open DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Short

def leftTip (plus touch : Bool) := if plus && touch then 71 else 74
def rightTip (plus touch : Bool) := if touch then (if plus then 74 else 70) else 75

def tri (plus touch : Bool) (i : Fin 7) : Tri := match i.val with
  | 0 => (35,32,70)
  | 1 => (32,36,71)
  | 2 => (42,35,leftTip plus touch)
  | 3 => (leftTip plus touch,35,70)
  | 4 => (71,36,rightTip plus touch)
  | 5 => (rightTip plus touch,36,46)
  | _ => (70,32,71)

def witnessNode (touch : Bool) (i : Fin 7) :=
  if i.val<2 then 72+i.val else (if touch then 73 else 74)+i.val

def full : List (Fin 7) := [0,1,2,3,4,5,6]
def dropped (plus touch : Bool) : List (Fin 7) :=
  if plus then (if touch then [0,5] else [0,2,3,5]) else (if touch then [1,2] else [1,2,4,5])
def cutRate (touch : Bool) : ℚ := (if touch then 13 else 11)*triCap-27/100

def rods (w : List ℕ) (plus touch : Bool) :=
  DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Separate.coreRods false ++ ([rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other w false) 16 35 33,rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other w true) 19 36 34] ++
  (([2,3,4,5,6]:List (Fin 7)).flatMap (fun i => (corners (tri plus touch i)).map (edgeRod (witnessNode touch i)))))

def Checked (c : Chart) (p t : Bool) : Prop :=
  c.extraRods=rods c.word p t ∧ c.faceBills=
    [⟨true,full.map (tri p t),8*triCap⟩,⟨true,(dropped p t).map (tri p t),cutRate t⟩] ∧
  DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual c.word false=true ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual c.word true=true

instance (c : Chart) (p t : Bool) : Decidable (Checked c p t) := by unfold Checked; infer_instance

set_option maxRecDepth 100000 in
private theorem bank : (List.finRange 125).all (fun i => [false,true].all (fun p => [false,true].all (fun t =>
  decide ((chartAt i.val).kind = eulerKind p t → Checked (chartAt i.val) p t))))=true := by native_decide

theorem read (i : Fin 125) (p t : Bool) (mode : (chartAt i.val).kind=eulerKind p t) : Checked (chartAt i.val) p t :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp bank i (List.mem_finRange i)) p
    (by cases p <;> decide)) t (by cases t <;> decide)) mode

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Equality
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.LeftPair
open DiskCovering.N30.Lower.B16.LongCells (kind)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Short

def other : Tri := (32,36,73)
def added (w : List ℕ) := [rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other w false) 16 35 33,rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other w true) 19 36 34] ++
  ((corners (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Four.firstFace 3)).map (edgeRod 71) ++ ((corners (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Four.lastFace 3)).map (edgeRod 72) ++
    ((corners other).map (edgeRod 74) ++ [rootRod 70 32 35 33,rootRod 73 32 36 34])))

def Checked (c : Chart) : Prop :=
  c.extraRods=added c.word ∧ c.faceBills=
    [⟨true,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Four.innerFaces 3 ++ [other],12*triCap⟩,
     ⟨false,outerFaces c.word 3 ++ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Four.innerFaces 3,starRate 5⟩] ∧
  DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.isPatch c.word (outerFaces c.word 3)=true ∧ (outerFaces c.word 3).length=3 ∧
  DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual c.word false=true ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual c.word true=true

instance (c : Chart) : Decidable (Checked c) := by unfold Checked; infer_instance

set_option maxRecDepth 100000 in
private theorem bank : (List.finRange 125).all (fun i => let c := chartAt i.val
    decide ((c.kind=.adjacentNonEar ∧ c.slot=3 ∧ c.word[3]! = 1) → Checked c))=true := by native_decide

theorem read (i : Fin 125) (k : (chartAt i.val).kind=.adjacentNonEar) (slot : (chartAt i.val).slot=3)
    (width : (chartAt i.val).word[3]! = 1) : Checked (chartAt i.val) :=
  of_decide_eq_true (List.all_eq_true.mp bank i (List.mem_finRange i)) ⟨k,slot,width⟩

private theorem one : (List.finRange 125).any (fun i => decide
    (Matches (chartAt i.val) DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Separate.exceptional₁ 3 5 .adjacentNonEar))=true := by native_decide

theorem exceptional_one : ∃ i : Fin 125, Matches (chartAt i.val) DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Separate.exceptional₁ 3 5 .adjacentNonEar := by
  obtain ⟨i,_,yes⟩ := List.any_eq_true.mp one
  exact ⟨i,of_decide_eq_true yes⟩

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.LeftPair
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg ((Classification.MinimumStress.original M).val) → ℝ}
variable {C : MinimumCell M w} {h : C.band = .six} {P f g}
variable {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B) = 16)
local notation "V" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb
local notation "W" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev
local notation "Z" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M R K hb

/-- Pay a whole original shell star together with the exact complement of
its inner faces, when every displayed vertex has a rim label. -/
theorem rim_paid (hn : (((Classification.MinimumStress.original M).val).m) = 30) (hk : R.K = 11) (z : Site → Point)
    (collar : ∀ u : Site, u.val < 70 → z u = Z u) {j d : ℕ} (ts : List Tri) (e : (((Classification.MinimumStress.original M).val).Face))
    (hs : ∀ t ∈ ts, Short.middle j ∈ corners t)
    (known : ∀ t ∈ ts, ∀ v ∈ corners t, DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.memberSite R.K v = true)
    (present : ∀ t ∈ ts, ∃ f : (((Classification.MinimumStress.original M).val).Face), f ∉ collarSet R ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.Signed M R (rev:=rev) hb t f)
    (patch : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.isPatch W (Short.outerFaces W j) = true)
    (count : (Short.outerFaces W j ++ ts).length = d)
    (distinct : ((Short.outerFaces W j ++ ts).map DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.labelsOf).Nodup)
    (degree : (neighbors (((Classification.MinimumStress.original M).val).center) (R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j))).card = d) (small : d=4 ∨ d=5) :
    Fits z (optimalRadius M.count) (FaceBill.charge ⟨true,ts,((15-ts.length : ℕ) : ℚ)*triCap⟩) ∧
    Fits z (optimalRadius M.count) (FaceBill.charge ⟨false,Short.outerFaces W j ++ ts,Short.starRate d⟩) := by
  have pure (t : Tri) (ht : t ∈ ts) := present t ht
  have innerDistinct : (ts.map DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.labelsOf).Nodup := by
    rw [List.map_append] at distinct
    exact (List.nodup_append.mp distinct).2.1
  obtain ⟨inner,innerNames⟩ := Short.record_faces M R K hb hk z collar ts e known
    (by intro t ht; obtain ⟨f,_,m⟩ := pure t ht; exact ⟨f,m⟩) innerDistinct
  have only : inner.selected ⊆ Finset.univ \ collarSet R := by
    intro f hf
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    obtain ⟨f,inside,mark⟩ := pure t ht
    have p := inner.marks t ht
    rw [innerNames] at p
    have eq : inner.face t = f := by apply Subtype.ext; rw [mark_names p,mark_names mark]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,eq.symm ▸ inside⟩
  have chosen : inner.selected.card = ts.length := by
    rw [RealFaces.selected,List.toFinset_card_of_nodup inner.distinct,List.length_map]
  constructor
  · apply complement_paid M R K hb inner hk hn collar only
    let E := Finset.univ \ collarSet R
    have total := (diagram_faces (Classification.MinimumStress.original M).val).2
    have all : Fintype.card (((Classification.MinimumStress.original M).val).Face) = 42 := by
      have eq : Fintype.card (((Classification.MinimumStress.original M).val).Face) = (((Classification.MinimumStress.original M).val).faces.card) := Fintype.card_coe _
      omega
    have card : (E \ inner.selected).card = 15-ts.length := by
      dsimp only [E]
      rw [Finset.card_sdiff_of_subset only,Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ,all,collar_size R hb,hk,chosen]
    have bound := region_cap M (E \ inner.selected)
    rw [card] at bound
    simpa only [Rat.cast_mul,Rat.cast_natCast] using bound
  · let full := Short.outerFaces W j ++ ts
    obtain ⟨_,valid⟩ := Bool.and_eq_true_iff.mp patch
    have onBand (t : Tri) (ht : t ∈ Short.outerFaces W j) :=
      Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid t ht)
    obtain ⟨L,names⟩ := Short.record_faces M R K hb hk z collar full e (by
      intro t ht v hv
      rcases List.mem_append.mp ht with band | inFace
      · simpa only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits,List.length_ofFn] using List.all_eq_true.mp (onBand t band).2 v hv
      · exact known t inFace v hv) (by
      intro t ht
      rcases List.mem_append.mp ht with band | inFace
      · exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.signed_face M R K hb (of_decide_eq_true (onBand t band).1)
      · obtain ⟨f,_,m⟩ := pure t inFace
        exact ⟨f,m⟩) distinct
    let u := R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j)
    have tag : V (Short.middle j) = u := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shell_name M R hb j
    have sub : L.selected ⊆ DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) u := by
      intro f mem
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      have occurs : Short.middle j ∈ corners t := by
        rcases List.mem_append.mp ht with band | inFace
        · exact of_decide_eq_true (List.mem_filter.mp band).2
        · exact hs t inFace
      have m := L.marks t ht
      rw [names] at m
      apply (mem_star _ _).mpr
      rw [mark_names m,← tag]
      simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at occurs
      rcases occurs with eq | eq | eq <;> rw [eq] <;> simp
    have lc : L.selected.card = d := by
      rw [RealFaces.selected,List.toFinset_card_of_nodup L.distinct,List.length_map]
      exact count
    have hi := R.interior (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j)
    have starSize := (star_card (((Classification.MinimumStress.original M).val).normalizedCover) (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hi)).trans degree
    exact L.star_paid u hi (Finset.eq_of_subset_of_card_le sub (by rw [starSize,lc])) degree small

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Short
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg ((Classification.MinimumStress.original M).val) → ℝ}
variable {C : MinimumCell M w} {h : C.band = .six} {P f g}
variable {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B) = 16)
local notation "V" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb
local notation "W" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev
local notation "Z" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M R K hb

theorem old_rod (z : Site → Point) (collar : ∀ u : Site, u.val < 70 → z u = Z u)
    (b : Bool) (actual : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual W b = true) : Fits z (optimalRadius M.count) (chargeRod ((rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other W b)
      (if b then 19 else 16) (if b then 36 else 35) (if b then 34 else 33)).map
        (fun t => (node t.1,t.2)))) := by
  obtain ⟨p,found⟩ := Bool.and_eq_true_iff.mp actual
  obtain ⟨lt,role⟩ := Bool.and_eq_true_iff.mp p
  rw [show ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev).length) = R.K from List.length_ofFn] at role
  have bounded := of_decide_eq_true lt
  have id := collar (node (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other W b)) (by
    change DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other W b % 96 < 70
    rw [Nat.mod_eq_of_lt (by omega)]
    exact bounded)
  have real := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.real_mirror M R K hb z (fun u hu => collar u (by omega)) b
    (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other W b) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other W b) (id.trans (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.source_site M R K hb role).2) found
  have same : valuation z (formRod ((rootRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other W b)
      (if b then 19 else 16) (if b then 36 else 35) (if b then 34 else 33)).map
      (fun t => (node t.1,t.2)))) = valuation z (formRod (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.mirror b (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.other W b))) := by
    cases b <;> simp only [rootRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.mirror,formRod,incidence_value,List.map_cons,List.map_nil,
      Bool.false_eq_true,ite_false,ite_true] <;> simp [DiskCovering.N30.Lower.B16.Individual.Hermitian.Incidence.cost,linear] <;> ring
  simp only [Fits, chargeRod, DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, Rat.cast_one, zero_add]
  rw [same]
  linarith only [real]

theorem rods_paid (hk : R.K = 11) {j : ℕ} (hj : j < 11) (z : Site → Point)
    (collar : ∀ u : Site, u.val < 70 → z u = Z u) (e : (((Classification.MinimumStress.original M).val).Face))
    (m : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.Signed M R (rev:=rev) hb (earFace j) e) (tip : z (node 70) = witness M rev e)
    (actual : ∀ b, DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Deep.actual W b = true) :
    ∀ r ∈ rawRods W j, Fits z (optimalRadius M.count) (chargeRod (r.map (fun t => (node t.1,t.2)))) := by
  have shell (a : ℕ) (ha : a < 11) : z (node (middle a)) = placed M rev (V (middle a)) := by
    have bound : middle a < 70 := by dsimp [middle,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shellNode]; split_ifs <;> omega
    rw [collar _ (by change middle a % 96 < 70; rw [Nat.mod_eq_of_lt (by omega)]; exact bound),
      middle,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shell_name,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shells M R K hb a (by omega)]
  have pre : before j < 11 := Nat.mod_lt _ (by decide)
  have post : after j < 11 := Nat.mod_lt _ (by decide)
  have left := shell (before j) pre
  have mid := shell j hj
  have right := shell (after j) post
  have cap := cap_bill M m left mid right tip
  intro r mem
  rcases List.mem_append.mp mem with roots | rest
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at roots
    rcases roots with rfl | rfl
    · exact old_rod M R K hb z collar false (actual false)
    · exact old_rod M R K hb z collar true (actual true)
  rcases List.mem_append.mp rest with edges | side
  · obtain ⟨v,hit,rfl⟩ := List.mem_map.mp edges
    simp only [Fits, chargeRod, DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero, Rat.cast_one, zero_add]
    change valuation z (formRod (leg (node 70) (node v))) ≤ 8*((optimalRadius M.count)^2*1)
    rw [distance]
    have hrod := cap.rods v hit
    push_cast at hrod ⊢
    linarith only [hrod]
  by_cases near : j = 3
  · subst j
    rw [ite_eq_left (rfl : (3:ℕ)=3),List.mem_singleton] at side
    subst r
    obtain ⟨center,extra,_⟩ := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.names_at_roots M R K hb
    have back := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.rotate_mark M m
    change Mark (Classification.MinimumStress.original M).val rev e (V 35) (V 32) (V 42) at back
    rw [extra,center] at back
    have point32 : z (node 32) = placed M rev (sixSite (Classification.MinimumStress.original M).val P rev 4) := right.trans (congrArg (placed M rev) center)
    have point35 : z (node 35) = placed M rev K.left.extra := mid.trans (congrArg (placed M rev) extra)
    have paid : OriginalRod M z rev (rootRod 42 32 35 33) :=
      .opposite 42 32 35 33 K.left (mark_directions M K.left.mark).1 back left point32 point35
        ((collar _ (by decide)).trans rfl)
    exact paid.paid
  · rw [ite_eq_right near] at side
    exact (List.not_mem_nil side).elim

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Short
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_sq sqNorm vsub)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ThreeEdge Classification.ThreeEdge.Price
open Classification.ShortSeparator
open Classification.ShortCaps (RodPrice)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.TwoFiveStars
open scoped BigOperators
noncomputable section

def scale : ℚ := 2*upperRadiusQ^2
def slope : ℚ := 13913/1000
def ordinaryOffset : ℚ := -(2325/1000)
structure Row where
  span : ℕ
  t : ℚ
  offset : ℚ

def row : Fin 6→Row :=
  ![⟨1,577/1000,-7230/1000⟩,⟨2,577/1000,-10465/1000⟩,
    ⟨3,491067817003/10^12,-14675/1000⟩,⟨4,316105419630/10^12,-18776/1000⟩,
    ⟨5,173254949326/10^12,-21880/1000⟩,⟨6,146/1000,-22640/1000⟩]

def Row.coeff (r : Row) := (1-3*r.t^2)/(4*r.t*(3-r.t^2))
def Row.rod (r : Row) : RodPrice := ⟨r.span,0,0⟩

def leaf (r : Row) (l u : ℚ) : Bool :=
  let c := r.rod.cosUpper l
  let b := Classification.AngleSupport.lowerRoot c 21 0 c
  let z := 2*b*sine l
  decide (c^2<1-upperRadiusQ^2 ∨ (0≤b ∧ b≤c ∧ 2*c*b<b^2+1-upperRadiusQ^2 ∧
    scale*(slope*u+r.offset+3/r.t-3/10)≤2*b^2*sine l*cosine u + 2*r.coeff*z^2))

def check (r : Row) : ℕ→ℚ→ℚ→Bool
  | 0,l,u => leaf r l u
  | n+1,l,u => leaf r l u || (check r n l ((l+u)/2) && check r n ((l+u)/2) u)

private theorem all_checked (i : Fin 6) : check (row i) 14 0 2=true := by revert i; native_decide

private theorem ordinary_checked : Classification.AngleSupport.check (scale*slope) (-scale*ordinaryOffset) 14 0 (1/2)=true := by
  native_decide

theorem params (i : Fin 6) : (row i).span=i.val+1 ∧ 0<(row i).t ∧ (row i).t≤7/12 ∧ 0≤(row i).coeff := by
  fin_cases i <;> norm_num [row, Row.coeff]

private theorem scale_pos : 0<scale := by norm_num [scale, upperRadiusQ]

private theorem leaf_sound (r : Row) {d x K C : ℝ} (G : Geometry r.rod d x K C) (good : 0≤r.coeff)
    {l u : ℚ} (l0 : 0≤l) (hi : u≤2) (dl : (l:ℝ)≤d) (du : d≤(u:ℝ)) (ok : leaf r l u=true) :
    (scale:ℝ)*((slope:ℝ)*d+(r.offset:ℝ)+3/(r.t:ℝ)-3/10)≤C+2*(r.coeff:ℝ)*x^2 := by
  let c:=r.rod.cosUpper l
  let b:=Classification.AngleSupport.lowerRoot c 21 0 c
  let z:=2*b*sine l
  have rr:=lower_radius r.rod G.nonneg l0 dl (du.trans (Rat.cast_le.mpr hi)) G.foot
  have choice : c^2<1-upperRadiusQ^2 ∨ (0≤b ∧ b≤c ∧ 2*c*b<b^2+1-upperRadiusQ^2 ∧
      scale*(slope*u+r.offset+3/r.t-3/10)≤2*b^2*sine l*cosine u+2*r.coeff*z^2) := of_decide_eq_true ok
  obtain ⟨b0,bc,st,floor⟩ := choice.resolve_left rr.1
  have bh:=rr.2 bc st
  have bn : (0:ℝ)≤(b:ℝ) := Rat.cast_nonneg.mpr b0
  have sn : 0≤(sine l:ℝ) := Rat.cast_nonneg.mpr (le_max_left _ _)
  have cn : 0≤(cosine u:ℝ) := Rat.cast_nonneg.mpr (le_max_left _ _)
  obtain ⟨hs,hc⟩ := half_angles l0 hi dl du
  have product := mul_le_mul (mul_le_mul (pow_le_pow_left₀ bn bh 2) hs sn (sq_nonneg G.h))
    hc cn (mul_nonneg (sq_nonneg G.h) (sn.trans hs))
  have chord : (z:ℝ)≤x := by
    dsimp [z];push_cast
    linarith only [G.chord,mul_le_mul bh hs sn G.nonneg]
  have zp : 0≤(z:ℝ) := Rat.cast_nonneg.mpr (by dsimp [z]; exact mul_nonneg (by positivity) (le_max_left _ _))
  have tax:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zp chord 2) (Rat.cast_nonneg.mpr good)
  have paid : (scale:ℝ)*((slope:ℝ)*(u:ℝ)+(r.offset:ℝ)+3/(r.t:ℝ)-3/10)≤
      2*(b:ℝ)^2*(sine l:ℝ)*(cosine u:ℝ)+2*(r.coeff:ℝ)*(z:ℝ)^2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr floor; push_cast at h; exact h
  have posSlope : 0≤(scale:ℝ)*(slope:ℝ) := by exact_mod_cast (show 0≤scale*slope by norm_num [scale, slope, upperRadiusQ])
  linarith only [paid,product,tax,G.cross_eq,mul_le_mul_of_nonneg_left du posSlope]

private theorem interval (r : Row) {d x K C : ℝ} (G : Geometry r.rod d x K C) (good : 0≤r.coeff)
    (n : ℕ) {l u : ℚ} (l0 : 0≤l) (hi : u≤2) (dl : (l:ℝ)≤d) (du : d≤(u:ℝ)) (ok : check r n l u=true) :
    (scale:ℝ)*((slope:ℝ)*d+(r.offset:ℝ)+3/(r.t:ℝ)-3/10)≤C+2*(r.coeff:ℝ)*x^2 := by
  induction n generalizing l u with
  | zero => exact leaf_sound r G good l0 hi dl du ok
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp ok with hit|split
    · exact leaf_sound r G good l0 hi dl du hit
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp split
    have lu := Rat.cast_le.mp (dl.trans du)
    by_cases h : d≤(((l+u)/2:ℚ):ℝ)
    · exact ih l0 (by linarith) dl h left
    · exact ih (by linarith) hi (le_of_not_ge h) du right

theorem ordinary {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius) (i : Fin D.B) :
    let a:=D.center (D.boundary.owner i)
    let b:=D.center (D.boundary.owner (D.boundary.next i))
    (scale:ℝ)*((slope:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value a b+(ordinaryOffset:ℝ))≤cross a b := by
  obtain ⟨hg,hh,h₁,hgeo,hcross⟩ := switch_angle_budget D hU i
  have h:=(Classification.AngleSupport.affine_support ordinary_checked (by norm_num [scale, slope, upperRadiusQ])
    (by norm_num [scale, ordinaryOffset, upperRadiusQ]) hg hh h₁ hgeo).trans_eq
    (congrArg (fun x : ℝ=>x+((-scale*ordinaryOffset:ℚ):ℝ)) hcross.symm)
  dsimp only
  push_cast at h
  linarith only [h]

/-- The actual cap energy and the two incident face taxes simultaneously satisfy
the endpoint support, at each span from one to six and throughout its angle domain. -/
theorem physical {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius)
    (j : Fin 6) {i : Fin D.B} (P : Chain D i (path D i (row j).span))
    (root leg : D.Face) (pr : P.p∈root.val) (sr : P.s∈root.val)
    (flank : (D.boundary.owner i∈leg.val ∧ P.p∈leg.val) ∨
      (P.s∈leg.val ∧ D.boundary.owner (path D i (row j).span)∈leg.val)) :
    let a:=D.center (D.boundary.owner i)
    let b:=D.center (D.boundary.owner (path D i (row j).span))
    let z:=cutArea a (D.center P.p) (D.center P.s) b
    (scale:ℝ)*((slope:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value a b+((row j).offset:ℝ))≤
      cross a b+2*z+2*D.rho^2*(tax D.rho root+tax D.rho leg/2) := by
  let r:=row j
  let a:=D.center (D.boundary.owner i)
  let b:=D.center (D.boundary.owner (path D i r.span))
  let d:=DiskCovering.Geometry.Basic.SignedAngle.value a b
  let K:=cutArea a (D.center P.p) (D.center P.s) b
  have prm:=params j
  have range : 1≤r.span ∧ r.span≤9 := by dsimp only [r];rw [prm.1];omega
  have geom : Geometry r.rod d (length (vsub b a)) K (cross a b) :=
    physical_price D P hU range _ rfl
  have nonneg:= (footprint D P hU range).1
  have upper:=endpoint_angle D P hU
  have limit:=interval r geom prm.2.2.2 14 (by norm_num) (by norm_num) (by rw [Rat.cast_zero]; exact nonneg)
    (by change d≤(2:ℝ); exact (abs_lt.mp upper).2.le) (all_checked j)
  have cost := DiskCovering.N30.Lower.B17.Base16.B16.QuadArea.paid_chain D P root leg pr sr flank prm.2.1 prm.2.2.1
  have coeff : (r.coeff:ℝ)=DiskCovering.N30.Lower.B17.Base16.B16.QuadArea.chordPrice (r.t:ℝ) := by dsimp [Row.coeff,DiskCovering.N30.Lower.B17.Base16.B16.QuadArea.chordPrice];push_cast; rfl
  have chord : (length (vsub b a))^2=sqDist a b := by rw [length_sq];dsimp [sqNorm,sqDist,vsub];ring
  rw [coeff,chord] at limit
  have fit : D.rho^2≤upperRadius^2 := pow_le_pow_left₀ D.radius_nonneg hU.le 2
  have rate : 0≤3/(r.t:ℝ)-3/10 := by
    have tpos : (0:ℝ) < (r.t:ℝ) := Rat.cast_pos.mpr prm.2.1
    have tmax : (r.t:ℝ)≤7/12 := by have h := (Rat.cast_le (K := ℝ)).mpr prm.2.2.1; push_cast at h; exact h
    exact sub_nonneg.mpr ((le_div_iff₀ tpos).mpr (by linarith only [tmax]))
  have ss : (scale:ℝ)=2*upperRadius^2 := by dsimp [scale,upperRadius];push_cast; rfl
  change |K|-D.rho^2*(tax D.rho root+tax D.rho leg/2)≤
    (3/(r.t:ℝ)-3/10)*D.rho^2-DiskCovering.N30.Lower.B17.Base16.B16.QuadArea.chordPrice r.t*sqDist a b at cost
  change (scale:ℝ)*((slope:ℝ)*d+(r.offset:ℝ))≤cross a b+2*K+2*D.rho^2*(tax D.rho root+tax D.rho leg/2)
  rw [ss] at limit ⊢
  have hfit := mul_le_mul_of_nonneg_left fit rate
  ring_nf at limit cost hfit ⊢
  linarith only [limit,cost,neg_le_abs K,hfit]

/-- The common slope closes all 36 pairs of certified spans. -/
theorem pair_gap (i j : Fin 6) :
    ((32-(row i).span-(row j).span:ℕ):ℝ)*(DiskCovering.N30.Lower.B16.Individual.triangleCap:ℝ)+8/100 <
      (slope:ℝ)*(2*Real.pi)+((16-(row i).span-(row j).span:ℕ):ℝ)*(ordinaryOffset:ℝ)+
        ((row i).offset:ℝ)+((row j).offset:ℝ) := by
  have table : ∀ a b : Fin 6,
      ((32-(row a).span-(row b).span:ℕ):ℚ)*DiskCovering.N30.Lower.B16.Individual.triangleCap+8/100 <
        slope*(2*3.141592)+((16-(row a).span-(row b).span:ℕ):ℚ)*ordinaryOffset+(row a).offset+(row b).offset := by
    decide +kernel
  have low : ((32-(row i).span-(row j).span:ℕ):ℝ)*(DiskCovering.N30.Lower.B16.Individual.triangleCap:ℝ)+8/100 <
      (slope:ℝ)*(2*3.141592)+((16-(row i).span-(row j).span:ℕ):ℝ)*(ordinaryOffset:ℝ)+
        ((row i).offset:ℝ)+((row j).offset:ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (table i j)
    push_cast at h
    exact h
  have hp := mul_le_mul_of_nonneg_left (show 2*(3.141592:ℝ)≤2*Real.pi by linarith only [Real.pi_gt_d6])
    (Rat.cast_nonneg.mpr (show 0≤slope by norm_num [slope]))
  linarith only [low,hp]

end
end DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports
end
