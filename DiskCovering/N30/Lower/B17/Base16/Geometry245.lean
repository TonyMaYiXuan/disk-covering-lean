module

public import DiskCovering.N30.Lower.B16.K11.BareData
meta import DiskCovering.N30.Lower.B16.K11.BareData
public import DiskCovering.N30.Lower.B17.Base16.Geometry000
meta import DiskCovering.N30.Lower.B17.Base16.Geometry000
public import DiskCovering.N30.Lower.B17.Base16.Geometry216
meta import DiskCovering.N30.Lower.B17.Base16.Geometry216
public import DiskCovering.N30.Lower.B17.Base16.Geometry241
meta import DiskCovering.N30.Lower.B17.Base16.Geometry241
public import DiskCovering.N30.Lower.B17.Base16.Geometry242
meta import DiskCovering.N30.Lower.B17.Base16.Geometry242
public import DiskCovering.N30.Lower.B17.Base16.Geometry244
meta import DiskCovering.N30.Lower.B17.Base16.Geometry244
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareLedger
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z deep)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels (core embed)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger (J Form area angle rod)
open ElevenLow.ThreeStep DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open scoped BigOperators

abbrev K:=Fin 2297
abbrev Face:=Fin 15
def data:=DiskCovering.N30.Lower.B16.K11.ElevenBareData.entries.decode.getD #[]
def degData:=DiskCovering.N30.Lower.B16.K11.ElevenBareData.degrees.decode.getD #[]
def angData:=DiskCovering.N30.Lower.B16.K11.ElevenBareData.angles.decode.getD #[]
def polyData:=DiskCovering.N30.Lower.B16.K11.ElevenBareData.polygons.decode.getD #[]
def debitData:=DiskCovering.N30.Lower.B16.K11.ElevenBareData.debits.decode.getD #[]
def raw (k:K) (i:Face):=(data[15*k.val+i.val]?.getD 0).toNat
def pt (k:K) (i:Face) (j:Fin 3):Z:=⟨(raw k i/14^j.val)%14,Nat.mod_lt _ (by decide)⟩
def tri (k:K) (i:Face):Finset Z:={pt k i 0,pt k i 1,pt k i 2}
def inc (k:K) (j:J):=Finset.univ.filter fun i:Face=>deep j∈tri k i
def deg (k:K) (j:J):ElevenLow.ThreeStep.FullPolygon.Key:=⟨((degData[3*k.val+j.val]?.getD 0).toNat-4)%10,Nat.mod_lt _ (by decide)⟩
def a (k:K) (j:J):ℚ:=(angData[3*k.val+j.val]?.getD 0:ℤ)
def p (k:K) (j:J):ℚ:=(polyData[3*k.val+j.val]?.getD 0:ℤ)
def coeff (k:K) (j:J):ℚ:=(ElevenLow.ThreeStep.FullPolygon.coefficient (deg k j):ℚ)/100000
def scale (k:K) (i:Face):ℚ:=max 1 (100000-∑j:J,if deep j∈tri k i then p k j else 0)
def priceData:=DiskCovering.N30.Lower.B16.K11.ElevenBareData.prices.decode.getD #[]
def price (n:ℕ):DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Row:=
  let v:=fun i:ℕ=>priceData[8*n+i]?.getD 0
  ⟨v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7⟩
def ref (k:K) (i:Face):=raw k i/2744
def r (k:K) (i:Face):=price (ref k i)
def debit (k:K):=(debitData[k.val]?.getD 0).toNat

def opposite (k:K) (i:Face) (v:Z):Form:=
  let x:=pt k i 0;let y:=pt k i 1;let z:=pt k i 2
  if v=x then rod (embed y) (embed z) else if v=y then rod (embed x) (embed z) else rod (embed x) (embed y)

def quote (k:K) (i:Face):Form:=
  let f:=r k i;let x:=embed (pt k i 0);let y:=embed (pt k i 1);let z:=embed (pt k i 2)
  area (core i)+((f.wx:ℚ)/10000) • angle (core i) x+((f.wy:ℚ)/10000) • angle (core i) y+
    ((f.wz:ℚ)/10000) • angle (core i) z+((f.kx:ℚ)/40000) • rod z y+
    ((f.ky:ℚ)/40000) • rod x z+((f.kz:ℚ)/40000) • rod y x

def turn (k:K) (j:J):Form:=∑i∈inc k j,angle (core i) (embed (deep j))
def polygon (k:K) (j:J):Form:=(∑i∈inc k j,area (core i))-coeff k j • ∑i∈inc k j,opposite k i (deep j)
def target : Form:=∑i:Face,area (core i)
def residue (k:K):Form:=(∑i:Face,scale k i • quote k i)+(∑j:J,p k j • polygon k j)-
    (∑j:J,a k j • turn k j)-(100000:ℚ) • target
def fare (k:K):ℚ:=∑i:Face,scale k i*((r k i).fare:ℚ)/1000000
def turns (k:K):ℚ:=∑j:J,a k j
def Report (k:K):Prop:=
  Finset.univ.image (tri k)=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode k ∧
  (∀j:J,0≤p k j ∧ (inc k j).card=ElevenLow.ThreeStep.FullPolygon.degree (deg k j)) ∧
  (∀i:Face,ref k i<priceData.size/8) ∧
  (∀u:DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.A,0≤residue k u) ∧
  fare k-2*DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.piFloor (turns k)≤100000*(15*DiskCovering.N30.Lower.B16.Individual.triangleCap-(debit k:ℚ)/1000)
instance (k:K):Decidable (Report k):=by unfold Report;infer_instance

def scaleInt (k:K) (i:Face):ℤ:=max 1 (100000-∑j:J,if deep j∈tri k i then polyData[3*k.val+j.val]?.getD 0 else 0)

private theorem scaleInt_cast (k:K) (i:Face) : (scaleInt k i:ℚ)=scale k i := by
  simp only [scaleInt,scale,p,Int.cast_max,Int.cast_one,Int.cast_sub,Int.cast_ofNat,Int.cast_sum]
  congr 2
  apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp

def quoteTerms (k:K) (i:Face):List (DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.A×ℤ):=
  let f:=r k i;let x:=embed (pt k i 0);let y:=embed (pt k i 1);let z:=embed (pt k i 2)
  let s:=scaleInt k i
  [(.inl (core i),200000*s),
   (.inr (.inl (core i,x)),20*s*f.wx),
   (.inr (.inl (core i,y)),20*s*f.wy),
   (.inr (.inl (core i,z)),20*s*f.wz),
   (.inr (.inr (DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.edge z y)),5*s*f.kx),
   (.inr (.inr (DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.edge x z)),5*s*f.ky),
   (.inr (.inr (DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.edge y x)),5*s*f.kz)]

def polyTurnTerms (k:K) (j:J):List (DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.A×ℤ):=
  let pj:=polyData[3*k.val+j.val]?.getD 0
  let aj:=angData[3*k.val+j.val]?.getD 0
  let cj:ℤ:=(ElevenLow.ThreeStep.FullPolygon.coefficient (deg k j):ℤ)
  (List.finRange 15).flatMap fun i=>
    if deep j∈tri k i then
      let x:=pt k i 0;let y:=pt k i 1;let z:=pt k i 2
      let opp:=if deep j=x then DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.edge (embed y) (embed z)
        else if deep j=y then DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.edge (embed x) (embed z)
        else DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.edge (embed x) (embed y)
      [(.inl (core i),200000*pj),(.inr (.inr opp),-(2*pj*cj)),(.inr (.inl (core i,embed (deep j))),-(200000*aj))]
    else []

def targetTerms : List (DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.A×ℤ):=
  (List.finRange 15).map fun i=>(.inl (core i),-20000000000)

def residueTerms (k:K):List (DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.A×ℤ):=
  ((List.finRange 15).flatMap (quoteTerms k))++
  ((List.finRange 3).flatMap (polyTurnTerms k))++
  targetTerms

private theorem evalTerms_residue (k:K) (u:DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.A) :
    LedgerFast.evalTerms (residueTerms k) u = 200000 * residue k u := by
  have hb (a:DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.A) :
      DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.basis a u = LedgerFast.ind u a := rfl
  have hq (i:Face) : LedgerFast.evalTerms (quoteTerms k i) u = 200000 * (scale k i • quote k i) u := by
    simp only [quoteTerms,LedgerFast.evalTerms_cons_ind,LedgerFast.evalTerms_nil,
      quote,area,angle,rod,hb,Pi.smul_apply,Pi.add_apply,smul_eq_mul,←scaleInt_cast]
    push_cast; ring
  have hpt (j:J) : LedgerFast.evalTerms (polyTurnTerms k j) u =
      200000 * ((p k j • polygon k j) u - (a k j • turn k j) u) := by
    unfold polyTurnTerms
    rw [LedgerFast.evalTerms_finRange]
    have hstep (i:Face) : LedgerFast.evalTerms
        (if deep j∈tri k i then
          let x:=pt k i 0;let y:=pt k i 1;let z:=pt k i 2
          let opp:=if deep j=x then DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.edge (embed y) (embed z)
            else if deep j=y then DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.edge (embed x) (embed z)
            else DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.edge (embed x) (embed y)
          [(.inl (core i),200000*(polyData[3*k.val+j.val]?.getD 0)),
           (.inr (.inr opp),-(2*(polyData[3*k.val+j.val]?.getD 0)*(ElevenLow.ThreeStep.FullPolygon.coefficient (deg k j):ℤ))),
           (.inr (.inl (core i,embed (deep j))),-(200000*(angData[3*k.val+j.val]?.getD 0)))]
        else []) u =
        if deep j∈tri k i then
          200000 * (p k j * (area (core i) u - coeff k j * opposite k i (deep j) u) - a k j * angle (core i) (embed (deep j)) u)
        else 0 := by
      split_ifs with hmem
      · simp only [LedgerFast.evalTerms_cons_ind,LedgerFast.evalTerms_nil,
          area,angle,opposite,rod,hb,p,a,coeff]
        by_cases h1 : deep j = pt k i 0
        · simp only [ite_eq_left h1,hb]; push_cast; ring
        · by_cases h2 : deep j = pt k i 1
          · simp only [ite_eq_right h1,ite_eq_left h2,hb]; push_cast; ring
          · simp only [ite_eq_right h1,ite_eq_right h2,hb]; push_cast; ring
      · rfl
    simp_rw [hstep]
    rw [←Finset.sum_filter]
    simp only [polygon,turn,inc,Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,smul_eq_mul]
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.mul_sum]
  have ht : LedgerFast.evalTerms targetTerms u = -(200000 * ((100000:ℚ) • target) u) := by
    simp only [targetTerms,LedgerFast.evalTerms_map_finRange_ind,
      target,area,hb,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    rw [←Finset.mul_sum]
    push_cast; ring
  simp only [residueTerms,LedgerFast.evalTerms_append,LedgerFast.evalTerms_finRange,hq,hpt,ht,
    residue,Pi.add_apply,Pi.sub_apply,Finset.sum_apply]
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib]
  ring

def ReportFast (k:K):Prop:=
  Finset.univ.image (tri k)=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode k ∧
  (∀j:J,0≤p k j ∧ (inc k j).card=ElevenLow.ThreeStep.FullPolygon.degree (deg k j)) ∧
  (∀i:Face,ref k i<priceData.size/8) ∧
  LedgerFast.accumNonneg (LedgerFast.slotSize 26 25) LedgerFast.encA (residueTerms k)=true ∧
  fare k-2*DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.piFloor (turns k)≤100000*(15*DiskCovering.N30.Lower.B16.Individual.triangleCap-(debit k:ℚ)/1000)
instance (k:K):Decidable (ReportFast k):=by unfold ReportFast;infer_instance

set_option maxRecDepth 100000 in
private theorem verifiedFast : ∀k:K,0<debit k → ReportFast k := by native_decide

theorem verified : ∀k:K,0<debit k → Report k := fun k hk => by
  obtain ⟨h1,h2,h3,h4,h5⟩:=verifiedFast k hk
  refine ⟨h1,h2,h3,fun u=>?_,h5⟩
  have hge := LedgerFast.evalTerms_nonneg_of_accum (LedgerFast.slotSize 26 25) LedgerFast.encA LedgerFast.encA_injective (residueTerms k) h4 u
  rw [evalTerms_residue] at hge
  linarith

set_option maxRecDepth 100000 in
theorem scalar : ∀n:Fin (priceData.size/8),DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.check (price n.val)=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.ElevenBareLedger
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry
open DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z shell deep decode)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels (slot)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers (shellMove)
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles B15.PositiveCells.ShellFan
open scoped BigOperators
noncomputable section

def ordered (w : I→ℕ) (g : I) (b : Bool) := List.ofFn (fun j:I=>w (shellMove g b j))
def reflection (b:Bool) (i:I) := if b then i.rev else i
theorem align : ∀ (g₀ g:I) (b₀ b:Bool),∃ (a : I) (back : Bool),∀ j:I,
    shellMove g₀ b₀ (shellMove g b j)=a+reflection back j := by native_decide

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=11)

theorem original_digits :
    DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full=
      List.ofFn (fun j:I=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (j.cast hk.symm)) := by
  apply List.ext_getElem (by simp [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord,hk])
  intro j left _
  have small : j<11:=by simpa [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord,hk] using left
  simp only [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord,List.getElem_map,List.getElem_range,List.getElem_ofFn]
  apply congrArg (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full)
  exact Fin.ext (Nat.mod_eq_of_lt (hk.symm ▸ small))

theorem read (hm : M.diagram.m=30) (hb : M.diagram.B=16) (s g a : I) (n : ℕ) (b back : Bool)
    (sync : ∀j:I,slot s n (shellMove g b j)=a+reflection back j) :
    ordered (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk s n) g b=
      (let xs:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full
       if back then xs.reverse else xs) := by
  let f:=fun j:I=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (j.cast hk.symm)
  have rotated : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full=
      List.ofFn (fun j:I=>f (a+j)) := by
    rw [Individual.CyclicPlacement.source_rotates M P T.full hm.le hb (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb),original_digits M P T hk]
    apply List.ext_getElem (by simp)
    intro j hj _
    rw [List.getElem_rotate]
    simp only [List.getElem_ofFn,List.length_ofFn,Fin.val_cast]
    apply congrArg (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full)
    apply Fin.ext
    simp [Fin.val_add,Nat.add_comm]
  change _=(if back then (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full).reverse else
    DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full)
  rw [rotated]
  have eq : ordered (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk s n) g b=List.ofFn (fun j:I=>f (a+reflection back j)) := by
    unfold ordered DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word
    apply congrArg List.ofFn
    exact funext (fun j=>congrArg f (sync j))
  rw [eq]
  cases back
  · rfl
  · apply List.ext_getElem (by simp)
    intro j left _
    simp only [↓reduceIte,List.getElem_reverse,List.length_ofFn,List.getElem_ofFn]
    apply congrArg (fun i:I=>f (a+i))
    apply Fin.ext
    simp only [reflection,↓reduceIte,Fin.val_rev]
    omega

def degree (k:Fin 2297) (i:Fin 3):=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.star k (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep i)).card

def permitted (k:Fin 2297) (d:ℕ) : Prop :=
  (∃i:Fin 3,d≤siteCredit (degree k i)) ∨
  ∃i j:Fin 3,i≠j ∧
    ((degree k i=5 ∧ degree k j=5 ∧ d≤540) ∨
      ((∀f∈decode k,DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep i∈f → DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep j∉f) ∧ d≤siteCredit (degree k i)+siteCredit (degree k j)))

def Clear (k:Fin 2297) (w:I→ℕ) : Prop :=
  ∀(s:I)(b:Bool)(d:ℕ),permitted k d → (11,Nat.ofDigits 4 (ordered w s b).reverse,d)∉originalHeaders

variable (k:Fin 2297) (S:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original k))

include T S in
theorem deep_credit (d:ℕ) (enough:permitted k d) : DeepCredit M d := by
  let v:=fun j=>S.point (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep j)
  have deg (i:Fin 3) : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v i)=degree k i:=
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.star_degree M P T S.point S.point.injective (decode k) S.originalFaces (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep i) (S.inside i)).symm
  rcases enough with ⟨i,hi⟩|⟨i,j,ne,e⟩
  · let E:=fun G:RadialStrictVoronoiCover M.count radius=>
      ∃z∈deepSites G.center,DiskCovering.N30.Lower.B16.Individual.StarPayments.degree G z=degree k i
    have h:E D:=⟨v i,S.inside i,deg i⟩
    have o:E (original M).val:=M.trace_initial.symm ▸ h
    obtain ⟨z,inside,eq⟩:=o
    exact ⟨_,_,Payment.one z inside,eq.symm ▸ hi,fun f hf=>⟨z,inside,(mem_star f z).mp hf⟩⟩
  · have di:Function.Injective DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep:=by decide
    have distinct:v i≠v j:=S.point.injective.ne (di.ne ne)
    let E:=fun G:RadialStrictVoronoiCover M.count radius=>
      ∃x∈deepSites G.center,∃y∈deepSites G.center,x≠y ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree G x=degree k i ∧
        DiskCovering.N30.Lower.B16.Individual.StarPayments.degree G y=degree k j ∧
        ((∀f∈decode k,DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep i∈f → DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep j∉f) → Disjoint (DiskCovering.N30.Lower.B16.StarFaceGeometry.star G.center x) (DiskCovering.N30.Lower.B16.StarFaceGeometry.star G.center y))
    have h:E D:=by
      refine ⟨v i,S.inside i,v j,S.inside j,distinct,deg i,deg j,?_⟩
      intro separate
      apply Finset.disjoint_left.mpr
      intro f a b
      have x:=(mem_star f _).mp a
      have y:=(mem_star f _).mp b
      have internal:=T.full.symm ▸ (core_iff D f).mp (at_deep D (S.inside i) x)
      have canon:f.val∈(decode k).image (Finset.image S.point):=S.originalFaces.symm ▸ Finset.mem_filter.mpr ⟨f.property,internal⟩
      obtain ⟨g,ig,eq⟩:=Finset.mem_image.mp canon
      rw [←eq] at x y
      obtain ⟨u,gu,ux⟩:=Finset.mem_image.mp x
      obtain ⟨t,gt,ty⟩:=Finset.mem_image.mp y
      exact separate g ig (S.point.injective ux ▸ gu) (S.point.injective ty ▸ gt)
    have o:E (original M).val:=M.trace_initial.symm ▸ h
    obtain ⟨x,ix,y,iy,xy,hx,hy,dis⟩:=o
    have marks : ∀f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star (original M).val.center x∪DiskCovering.N30.Lower.B16.StarFaceGeometry.star (original M).val.center y,
        ∃z∈deepSites (original M).val.center,z∈f.val := by
      intro f hf
      rcases Finset.mem_union.mp hf with a|b
      · exact ⟨x,ix,(mem_star f x).mp a⟩
      · exact ⟨y,iy,(mem_star f y).mp b⟩
    rcases e with ⟨x5,y5,rate⟩|⟨apart,rate⟩
    · exact ⟨_,_,Payment.pair x y ix iy xy (hx.trans x5) (hy.trans y5),rate,marks⟩
    · exact ⟨_,_,Payment.add (Payment.one x ix) (Payment.one y iy) (dis apart),(by rw [hx,hy];exact rate),marks⟩

include T S in
theorem credit (d:ℕ) (enough:permitted k d) : PhysicalCredit M d := by
  obtain ⟨F,r,paid,le,_⟩:=deep_credit M P T hk k S d enough
  exact ⟨F,r,paid,le⟩

theorem clear (hm:M.diagram.m=30) (hb:M.diagram.B=16)
    (physical:∀(a:Fin P.size)(b:Bool)(d:ℕ),PhysicalCredit M d →
      let w:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full).rotate a.val
      (P.size,Nat.ofDigits 4 (if b then w else w.reverse),d)∉originalHeaders) :
    Clear k (DiskCovering.N30.Lower.B17.Base16.B16.ElevenReceivers.word M P T hk S.start S.action) := by
  intro g b d input
  let n:=S.action
  let s:=S.start
  obtain ⟨a,back,h⟩:=align (s+⟨(n/12)%11,Nat.mod_lt _ (by decide)⟩) g (decide ((n/6)%2=1)) b
  have sync (j:I) : slot s n (shellMove g b j)=a+reflection back j := by
    have value:=h j
    by_cases rev:(n/6)%2=1
    · simpa only [ElevenOriginalModels.slot,shellMove,ite_eq_left rev,decide_eq_true rev,↓reduceIte] using value
    · simpa only [ElevenOriginalModels.slot,shellMove,ite_eq_right rev,decide_eq_false rev,Bool.false_eq_true,↓reduceIte] using value
  have talk:=read M P T hk hm hb s g a n b back sync
  rw [Individual.CyclicPlacement.source_rotates M P T.full hm.le hb (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb)] at talk
  have clear:=physical (a.cast hk.symm) back d (credit M P T hk k S d input)
  rw [talk]
  cases back <;> simpa [hk] using clear

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenRingCredit
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorMount
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open ElevenLow.ThreeStep DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels (V R Edge edge core rim embed owner)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (deep)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger
open scoped BigOperators
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (hk:P.size=11) (c:C)
variable (S:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original (src c)))
variable (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenAnnulusFrame.Reading M P hk S (tri c))

def meter : A→ℝ:=Sum.elim (fun i=>DiskCovering.N30.Lower.B16.StarFaceGeometry.area (H.F i) upperRadius)
  (Sum.elim (fun e:R×V=>DiskCovering.N30.Lower.B16.StarFaceGeometry.angleAt (H.v e.2) (H.F e.1)) (fun e:Edge=>DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (H.v e.1) (H.v e.2)))
local notation "s" => meter M P hk c S H
local notation "Ev" => val s

theorem nonneg (k:A):0≤s k:=by
  rcases k with i|(⟨i,q⟩|⟨u,v⟩)
  · exact div_nonneg (abs_nonneg _) (by positivity)
  · change 0≤DiskCovering.N30.Lower.B16.StarFaceGeometry.angleAt _ _
    by_cases h:H.v q∈(H.F i).val
    · exact (DiskCovering.N30.Lower.B16.StarFaceGeometry.angle_domain h).1
    · simp [DiskCovering.N30.Lower.B16.StarFaceGeometry.angleAt,h]
  · exact sq_nonneg _

theorem measuredRod (x y:V) : Ev (rod x y)=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (H.v x) (H.v y) := by
  rw [rod,unit]
  by_cases l:x≤y
  · simp [meter,edge,min_eq_left l,max_eq_right l]
  · have l':y≤x:=le_of_not_ge l
    simp [meter,edge,min_eq_right l',max_eq_left l',DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.comm D (H.v y) (H.v x)]

theorem names (i:R) : (H.F i).val={H.v (pt c i 0),H.v (pt c i 1),H.v (pt c i 2)}:=by
  simp only [H.tags,tri,Finset.image_insert,Finset.image_singleton]

theorem scalar (i:R) : Ev (quote c i)≤((r c i).fare:ℝ)/1000000 := by
  have eq:=names M P hk c S H i
  obtain ⟨xy,xz,yz⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourBill.neq (eq ▸ (H.F i).card)
  have chk:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorLedger.scalar ⟨ref c i,(verified c).2.2.2.1 i⟩
  let f:=r c i
  have price:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) f chk (H.F i)
    (x:=H.v (pt c i 0)) (y:=H.v (pt c i 1)) (z:=H.v (pt c i 2))
    (by rw [eq];simp) (by rw [eq];simp) (by rw [eq];simp) xy xz yz
  simp only [quote,plus,times,area,angle,unit,measuredRod]
  change _≤(f.fare:ℝ)/1000000
  dsimp only [meter,Sum.elim_inl,Sum.elim_inr,rate] at price ⊢
  push_cast
  linarith only [price]

theorem star_image (j:J) : (inc c j).image H.F=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (H.v (dd j)) := by
  have here (i:R) : H.v (dd j)∈(H.F i).val ↔ dd j∈tri c i:=by
    rw [H.tags,Finset.mem_image,dd]
    exact ⟨fun ⟨v,mem,e⟩=>(H.coreUnique (deep j) v).mp e ▸ mem,fun h=>⟨_,h,rfl⟩⟩
  ext f
  rw [DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star]
  constructor
  · rintro h
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
    exact (here i).mpr (Finset.mem_filter.mp hi).2
  · intro hit
    have deepmem:H.v (dd j)∈DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center:=by rw [dd,H.coreNames];exact S.inside j
    have inside:=at_deep D deepmem hit
    rw [←H.central] at inside
    obtain ⟨i,_,e⟩:=Finset.mem_image.mp inside
    subst f
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(here _).mp hit⟩,rfl⟩

theorem along (j:J) (g:M.diagram.Face→ℝ) : (∑i∈inc c j,g (H.F i))=∑f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (H.v (dd j)),g f := by
  rw [←star_image M P hk c S H j,Finset.sum_image (fun _ _ _ _ e=>H.injective e)]

theorem interior (j:J) : H.v (dd j)∉unitBoundaryCells M.diagram.center:=by
  rw [dd,H.coreNames]
  exact mem_interiorSites.mp (Finset.mem_sdiff.mp (S.inside j)).1

theorem turnPaid (j:J) : Ev (turn c j)=2*Real.pi := by
  simp only [turn,group,angle,unit]
  change (∑i∈inc c j,DiskCovering.N30.Lower.B16.StarFaceGeometry.angleAt (H.v (dd j)) (H.F i))=_
  rw [along]
  exact DiskCovering.N30.Lower.B16.StarFaceGeometry.all_angles M.diagram.normalizedCover (interior M P hk c S H j) (Finset.Subset.refl _)

theorem opposite (j:J) (i:R) (inside:i∈inc c j) :
    Ev (side c i (dd j))=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.rod D (H.v (dd j)) (H.F i) := by
  let x:=pt c i 0;let y:=pt c i 1;let z:=pt c i 2
  have tag:(H.F i).val={H.v x,H.v y,H.v z}:=names M P hk c S H i
  obtain ⟨xy,xz,yz⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourBill.neq (tag ▸ (H.F i).card)
  have h : dd j=x ∨ dd j=y ∨ dd j=z:=by
    simpa only [tri,Finset.mem_insert,Finset.mem_singleton,x,y,z] using (Finset.mem_filter.mp inside).2
  by_cases X:dd j=x
  · rw [side,ite_eq_left X,measuredRod,X];exact (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.named D tag xy xz yz).symm
  by_cases Y:dd j=y
  · rw [side,ite_eq_right X,ite_eq_left Y,measuredRod,Y]
    have et:(H.F i).val={H.v y,H.v x,H.v z}:=by rw [tag,Finset.insert_comm]
    exact (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.named D et xy.symm yz xz).symm
  · have Z:=((h.resolve_left X).resolve_left Y)
    rw [side,ite_eq_right X,ite_eq_right Y,measuredRod,Z]
    have et:(H.F i).val={H.v z,H.v x,H.v y}:=by rw [tag];ext q;simp [or_comm,or_assoc]
    exact (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.named D et xz.symm yz.symm xy).symm

theorem polyPaid (j:J) : Ev (polygon c j)≤0 := by
  let z:=H.v (dd j)
  have deepmem:=interior M P hk c S H j
  have count : (neighbors M.diagram.center z).card=ElevenLow.ThreeStep.FullPolygon.degree (deg c j):=by
    rw [←DiskCovering.N30.Lower.B16.StarFaceGeometry.star_card M.diagram.normalizedCover deepmem,←star_image M P hk c S H j,
      Finset.card_image_of_injective _ H.injective]
    exact ((verified c).2.2.1 j).2
  have geom:=ElevenLow.ThreeStep.FullPolygon.physical M.diagram.normalizedCover deepmem (deg c j) count upperRadius (by norm_num [upperRadius,upperRadiusQ])
  have labelled (f:IncidentFace M.diagram.center z) : DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.rod D z f.val=oppositeLength f^2/upperRadius^2:=by
    rw [DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.named D (face_eq f) (other_ne f 0).symm (other_ne f 1).symm (other_distinct f)]
    rw [DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq,div_pow];rfl
  have central : (∑i∈inc c j,Ev (area i))=∑f:IncidentFace M.diagram.center z,DiskCovering.N30.Lower.B16.StarFaceGeometry.area f.val upperRadius := by
    simp only [area,unit]
    change (∑i∈inc c j,DiskCovering.N30.Lower.B16.StarFaceGeometry.area (H.F i) upperRadius)=_
    rw [along M P hk c S H j (fun f=>DiskCovering.N30.Lower.B16.StarFaceGeometry.area f upperRadius)]
    exact Finset.sum_subtype _ (fun f=>DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star f z) _
  have across : (∑i∈inc c j,Ev (side c i (dd j)))=(∑f:IncidentFace M.diagram.center z,oppositeLength f^2)/upperRadius^2 := by
    rw [Finset.sum_congr rfl (fun i hi=>opposite M P hk c S H j i hi),along,
      Finset.sum_subtype _ (fun f=>DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star f z) (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.rod D z),Finset.sum_div]
    exact Finset.sum_congr rfl (fun f _=>labelled f)
  simp only [polygon,minus,times,group,central,across,coeff,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
  rw [mul_div_assoc']
  linarith only [geom]

theorem targetPaid (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hm:M.diagram.m=30) (hb:M.diagram.B=16):24.827<Ev target:=by
  let one:=fun f:M.diagram.Face=>DiskCovering.N30.Lower.B16.StarFaceGeometry.area f upperRadius
  let ow:=fun f:M.diagram.Face=>sector D (Finset.univ\Q D) f
  have full:Finset.univ.image H.F=layer D (Q D) 3∪layer D (Q D) 2:=by
    rw [←H.central,←H.collar,show (Finset.univ:Finset R)=Finset.univ.image core∪Finset.univ.image rim by decide,
      Finset.image_union,Finset.image_image,Finset.image_image];rfl
  have dis:Disjoint (layer D (Q D) 3) (layer D (Q D) 2):=by
    apply Finset.disjoint_left.mpr
    intro f x y
    have u:=(Finset.mem_filter.mp x).2;have v:=(Finset.mem_filter.mp y).2;omega
  have total : (∑i:R,one (H.F i))=(∑f∈layer D (Q D) 3,one f)+∑f∈layer D (Q D) 2,one f:=by
    rw [←Finset.sum_image H.injective.injOn,full,Finset.sum_union dis]
  have ri:Function.Injective (fun j:I=>H.F (rim j)):=H.injective.comp (by decide : Function.Injective DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.rim)
  have own:(∑j:I,DiskCovering.N30.Lower.B16.StarFaceGeometry.angleAt (H.v (owner j)) (H.F (rim j)))=∑f∈layer D (Q D) 2,ow f:=by
    simp_rw [←H.owner];rw [←H.collar,Finset.sum_image ri.injOn]
  have paid:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveAnnulus.sector_floor M P T hm hb
  simp only [target,minus,times,group,area,angle,unit]
  change 24.827<(∑i:R,one (H.F i))-(0.6:ℚ)*∑j:I,DiskCovering.N30.Lower.B16.StarFaceGeometry.angleAt (H.v (owner j)) (H.F (rim j))
  rw [total,own]
  dsimp only [one,ow]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at paid
  norm_num at paid ⊢
  linarith only [paid]

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenSectorMount
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenReduced
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)

include T in
/-- Any physically mounted sixteen-face model has original catalogue
index below 3205. Every supplemental disk is excluded on its own original
star and cap positions by the applicable twenty-six-face balance. -/
theorem original {k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl} (S:DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk k) (hm:M.diagram.m=30) (hb:M.diagram.B=16) : k.val<3205 := by
  by_contra! extra
  have few:=DiskCovering.N30.Lower.B17.Base16.B16.TenFourExit.at_most_one M P T hk S hm hb
  obtain ⟨c,align⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenQuadModels.matches k extra few
  obtain ⟨R⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenAnnulusFrame.physical M P T hk S (DiskCovering.N30.Lower.B17.Base16.B16.TenQuadModels.table c) align.1 (DiskCovering.N30.Lower.B17.Base16.B16.TenQuadModels.valid c).1
  exact DiskCovering.N30.Lower.B17.Base16.B16.TenQuadPlacement.impossible M P T hk S c R hm hb align

def lift (m:Fin 3205) : DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl := ⟨m.val,m.isLt.trans (by decide)⟩

include T in
/-- At ten shell sites the original labelled sixteen-face disk embeds one
of the 3205 original four-deep models, preserving every actual face and
the common signed cyclic shell order. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=16) :
    ∃m:Fin 3205,Nonempty (DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk (lift m)) := by
  obtain ⟨F,v,profile,_,G,actual,_⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenGeometry.physical M P T hk hm hb
  obtain ⟨k,s,a,p,pi,same⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenRecognition.recognize F profile
  obtain ⟨S⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.mount M P hk G actual k s a p pi same
  exact ⟨⟨k.val,original M P T hk S hm hb⟩,⟨S⟩⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenReduced
end
