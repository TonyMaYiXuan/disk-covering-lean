module

public import DiskCovering.N30.Lower.B16.K11.QuadData
meta import DiskCovering.N30.Lower.B16.K11.QuadData
public import DiskCovering.N30.Lower.B16.K12.AreaPriceFast
meta import DiskCovering.N30.Lower.B16.K12.AreaPriceFast
public import DiskCovering.N30.Lower.B17.Base16.Geometry215
meta import DiskCovering.N30.Lower.B17.Base16.Geometry215
public import DiskCovering.N30.Lower.B17.Base16.Geometry232
meta import DiskCovering.N30.Lower.B17.Base16.Geometry232
public import DiskCovering.N30.Lower.B17.Base16.Geometry238
meta import DiskCovering.N30.Lower.B17.Base16.Geometry238
public import DiskCovering.N30.Lower.B17.Base16.Geometry239
meta import DiskCovering.N30.Lower.B17.Base16.Geometry239
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralBarrier
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g}
variable {F : LongCells.Double.PairedTen.Six M C h P f g} {rev : Bool}
local notation "r₀" => optimalRadius M.count
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
local notation "V" => LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb
local notation "W" => LongCells.SixPlain.Strips.Whole.digits R rev

def earPoints {k : Fin 3} (A : EarFamily M R (rev:=rev) hb k) (v : Site) : Point :=
  if v.val<70 then LongCells.SixPlain.Strips.Whole.points M R K hb v else if v.val=70 ∧ k≠0 then placed M rev A.high else
    witness M rev (A.faces ⟨(v.val-LongCells.SixPlain.Strips.Eleven.Supplement.Ear.base k)%LongCells.SixPlain.Strips.Eleven.Supplement.Ear.count k,Nat.mod_lt _ (by
      dsimp [LongCells.SixPlain.Strips.Eleven.Supplement.Ear.count]; split_ifs <;> decide)⟩)

include K in
theorem reject_ear (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (hk : R.K=11) (fill : LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0)
    (loads : ∀ u : RunPort R, u.1≠R.mark → loadedPort M R u) (T : LongCells.SixPlain.Strips.Inside.Sides M R rev)
    (ear : LongCells.SixPlain.Strips.Inside.ear M R T=true) {k : Fin 3} (G : EarFamily M R (rev:=rev) hb k)
    (degree : (neighbors (((Classification.MinimumStress.original M).val).center) (R.shell (LongCells.SixPlain.Strips.Whole.index R rev (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.slot k)))).card=5)
    (width : W[LongCells.SixPlain.Strips.Eleven.Supplement.Ear.slot k]!+2+LongCells.SixPlain.Strips.Eleven.Supplement.Ear.count k=5) (i : Fin 125)
    (found : Matches (chartAt i.val) W (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.slot k) 5 .adjacentEar) : False := by
  obtain ⟨mw,mj,_,mk⟩ := found
  obtain ⟨raw,bills,patch,len,realL,realR⟩ := LongCells.SixPlain.Strips.Eleven.Supplement.Ear.read i k mk mj (by rw [mw,mj];exact width)
  rw [mw] at raw bills patch len realL realR
  let z := earPoints M R K hb G
  have collar (u : Site) (low : u.val<70) : z u=LongCells.SixPlain.Strips.Whole.points M R K hb u := ite_eq_left low
  let sites := earSite M R (rev:=rev) hb G.high
  have place (i : Fin (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.count k)) (v : ℕ) (mem : v∈corners (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.tri k i)) :
      z (node v)=placed M rev (sites v) := by
    rcases Bool.or_eq_true_iff.mp (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.corner i v mem) with extra | band
    · obtain ⟨rfl,yes⟩ := of_decide_eq_true extra
      simp [z,earPoints,sites,earSite,yes,node]
    · obtain ⟨bound,real⟩ := Bool.and_eq_true_iff.mp band
      have low := of_decide_eq_true bound
      have lim : (node v).val < 70 := by change v%96<70; rw [Nat.mod_eq_of_lt (by omega)];exact low
      rw [collar _ lim]; dsimp only [sites]; rw [earSite, ite_eq_right (by omega : v≠70)]
      exact (LongCells.SixPlain.Strips.Whole.source_site M R K hb (hk ▸ real)).2
  have witness' (i : Fin (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.count k)) : z (node (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.base k+i.val))=witness M rev (G.faces i) := by
    fin_cases k <;> first | change Fin 2 at i; fin_cases i <;> rfl | change Fin 3 at i; fin_cases i <;> rfl
  have caps (a : Fin (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.count k)) : CapBill M (z:=z) (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.base k+a.val) (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.tri k a) (G.faces a) :=
    cap_bill M (G.marks a) (place a (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.tri k a).1 (by simp [corners]))
      (place a (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.tri k a).2.1 (by simp [corners]))
      (place a (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.tri k a).2.2 (by simp [corners])) (witness' a)
  obtain ⟨L,exactSet⟩ := indexed_faces M (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.tri k) (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.injective k) G.faces sites T.left G.marks place
  have incl : L.selected ⊆ LongCells.SixPlain.Strips.Eleven.innerStar R (LongCells.SixPlain.Strips.Whole.index R rev (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.slot k)) := by
    rw [exactSet]
    intro f hf
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    exact G.inside j
  have hm : (((Classification.MinimumStress.original M).val).m)=30 := M.trace_initial.symm ▸ hn
  have amounts := partition_paid M R K hb hm hk z collar T.left L incl patch
    (by simpa only [List.length_ofFn] using len) degree (Or.inr rfl)
  have roots := LongCells.SixPlain.Strips.Inside.shared M R T ear
  have yl : z (node 36)=placed M rev T.y := by
    rw [roots.1,collar _ (by decide)]
    exact LongCells.SixPlain.Strips.Whole.shells M R K hb 5 (by omega)
  have yr : z (node 35)=placed M rev T.z := by
    rw [roots.2,collar _ (by decide)]
    exact LongCells.SixPlain.Strips.Whole.shells M R K hb 3 (by omega)
  have mirrors := core_mirrors M R K hb T z collar 36 35 yl yr
  apply impossible M R K hb hn hB S A two fill loads i z mw collar
  intro b mem
  rcases List.mem_append.mp mem with rod | amt
  · obtain ⟨v,seen,rfl⟩ := List.mem_map.mp rod
    rw [raw] at seen
    rcases List.mem_append.mp seen with old | fresh
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at old
      rcases old with rfl | rfl
      · exact LongCells.SixPlain.Strips.Eleven.Supplement.Short.old_rod M R K hb z collar false realL
      · exact LongCells.SixPlain.Strips.Eleven.Supplement.Short.old_rod M R K hb z collar true realR
    rcases List.mem_append.mp fresh with leg | mirrors'
    · obtain ⟨a,_,owned⟩ := List.mem_flatMap.mp leg
      exact cap_edges M (caps a) owned
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at mirrors'
      rcases mirrors' with rfl | rfl
      · exact mirrors.1
      · exact mirrors.2
  · obtain ⟨q,hit,rfl⟩ := List.mem_map.mp amt
    rw [bills] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · simpa only [LongCells.SixPlain.Strips.Eleven.Supplement.Ear.fan,List.length_ofFn] using amounts.1
    · exact amounts.2

/-- The single remaining long six-rod cell cannot occur in an original
sixteen-owner competing model. All five eleven-letter words are excluded. -/
theorem no_six (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (C : MinimumCell M w) (h : C.band=.six) (two : C.inside=2) : False := by
  obtain ⟨H,hk,dir,word,_,s,t,off,_,_,_,degree⟩ := low_profile M hn hb S A C h two
  obtain ⟨T⟩ := LongCells.SixPlain.Strips.Inside.sides M H.rim (rev:=dir)
  have ear : LongCells.SixPlain.Strips.Inside.ear M H.rim T=true := decide_eq_true (no_nonEar M hn hb S A two H hk word T)
  have atFlank := low_at_flank M hn hb S A two H hk word s off degree.le
  obtain ⟨j,which,atS⟩ : ∃ j : ℕ, (j=3 ∨ j=5) ∧ LongCells.SixPlain.Strips.Whole.index H.rim dir j=s := by
    rcases atFlank with l | r
    · exact ⟨3,Or.inl rfl,l.symm⟩
    · exact ⟨5,Or.inr rfl,r.symm⟩
  obtain ⟨k,pos,width,i,row⟩ := LongCells.SixPlain.Strips.Eleven.Supplement.Ear.lookup word which
  have b : (((Classification.MinimumStress.original M).val).B)=16 := M.trace_initial.symm ▸ hb
  have digit := LongCells.SixPlain.Strips.Whole.slot_eq H.rim dir (by rcases which with rfl | rfl <;> omega : j<H.rim.K)
  rw [atS] at digit
  have cnt := LongCells.SixPlain.Strips.Eleven.inner_count H.rim b s
  rw [← face_count H.rim s t,degree] at cnt
  have least := t.length_ge_two
  have sz : t.length=LongCells.SixPlain.Strips.Eleven.Supplement.Ear.count k+1 := by omega
  have loc : LongCells.SixPlain.Strips.Whole.index H.rim dir (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.slot k)=s := pos ▸ atS
  have family : Nonempty (EarFamily M H.rim (rev:=dir) b k) := by
    fin_cases k
    · have len : t.length=3 := sz
      obtain ⟨G,_⟩ := doubleFan M H.rim b hk (j:=3) (by decide) s loc t len
      exact ear_left_pair M H.rim b G T ear
    · have len : t.length=4 := sz
      obtain ⟨G⟩ := tripleFan M H.rim b hk (j:=3) (by decide) s loc t len
      exact ear_left_three M H.rim b G T ear
    · have len : t.length=4 := sz
      obtain ⟨G⟩ := tripleFan M H.rim b hk (j:=5) (by decide) s loc t len
      exact ear_right_three M H.rim b G T ear
  obtain ⟨G⟩ := family
  obtain ⟨K,_⟩ := H.roots dir
  exact reject_ear M H.rim K b hn hb S A two hk H.filling H.legs T ear G (loc.symm ▸ degree)
    (pos ▸ width) i (pos ▸ row)

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourMount
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.B16.StarFaceGeometry Separator.SmallSide
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z shell deep)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels (slot)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels
open scoped BigOperators
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11)
variable {k:DiskCovering.N30.Lower.B17.Base16.B16.ElevenResidual.Model} (S:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk k) (m:Mdl)

include T S in
theorem frame (align:agrees k m) : Nonempty (DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourBill.Frame D (fset m)) := by
  obtain ⟨F⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenAnnulusFrame.physical M P T hk S (fset m) align (fun j=>((verified m).2.2.1 j).2)
  exact ⟨F.toFrame⟩

include T S in
/-- Every one of the 648 labelled disks with two deep four-valent sites
contradicts the same original annular area bound. -/
theorem at_most_one (hm:M.diagram.m=30) (hb:M.diagram.B=16) : (fourSites k).card≤1 := by
  by_contra! two
  obtain ⟨m,exactFaces⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.«matches» two
  obtain ⟨F⟩:=frame M P T hk S m exactFaces
  exact (not_lt_of_gt (DiskCovering.N30.Lower.B17.Base16.B16.TwelveAnnulus.four_nine_floor M P T hm hb))
    (DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourBill.ceiling D m F (M.diagram.rho_lt.trans radius_lt_upperRadius))

include S T in
/-- At most one of the three actual original deeps is four-valent. -/
theorem physical_count (hm:M.diagram.m=30) (hb:M.diagram.B=16) :
    ((deepSites M.diagram.center).filter (fun z=>DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z=4)).card≤1 := by
  let siteAt:=fun j:Fin 3=>S.point (deep j)
  have di:Function.Injective siteAt:=S.point.injective.comp (by decide : ∀⦃i j:Fin 3⦄,deep i=deep j → i=j)
  have all : Finset.univ.image siteAt=deepSites M.diagram.center := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hz;exact S.inside _
    · rw [Finset.card_image_of_injective _ di,Finset.card_univ,Fintype.card_fin]
      have h:=T.partition;omega
  let U:=(deepSites M.diagram.center).filter (fun z=>DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z=4)
  have transfer : (fourSites k).image siteAt=U := by
    ext z
    have degree (j:Fin 3) := DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.star_degree M P T S.point S.point.injective k.faces S.originalFaces (deep j) (S.inside j)
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨S.inside j,(degree j).symm.trans (Finset.mem_filter.mp hj).2⟩
    · intro h
      obtain ⟨inside,four⟩:=Finset.mem_filter.mp h
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (all.symm ▸ inside)
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(degree j).trans four⟩,rfl⟩
  change U.card≤1
  rw [←transfer,Finset.card_image_of_injective _ di]
  exact at_most_one M P T hk S hm hb

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourMount
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadModels
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z shell deep)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels (V R Edge edge core rim embed owner fourSites)
open scoped BigOperators
noncomputable section

abbrev Case:=Fin 2221
def data:=DiskCovering.N30.Lower.B16.K11.ElevenQuadData.rows.decode.getD #[]
def hs:=DiskCovering.N30.Lower.B16.K11.ElevenQuadData.headers.decode.getD #[]
def slots:=DiskCovering.N30.Lower.B16.K11.ElevenQuadData.selected.decode.getD #[]
def lookup:=DiskCovering.N30.Lower.B16.K11.ElevenQuadData.index.decode.getD #[]
def code (c:Case) (i:R):=(data[26*c.val+i.val]?.getD 0).toNat
def header (c:Case):=(hs[c.val]?.getD 0).toNat
def start (c:Case) : I:=⟨header c%11, Nat.mod_lt _ (by decide)⟩
def center (c:Case) : Fin 3:=⟨(header c/11)%3, Nat.mod_lt _ (by decide)⟩
def missing (c:Case) : ℚ:=((header c/33:ℕ):ℚ)/10000
def q:ℚ:=7655/10000
def triple (c:Case) (i:R) : V×V×V:=let n:=code c i;(⟨n%25, Nat.mod_lt _ (by decide)⟩,⟨(n/25)%25, Nat.mod_lt _ (by decide)⟩,⟨(n/625)%25, Nat.mod_lt _ (by decide)⟩)
def table (c:Case) (i:R):=let t:=triple c i;({t.1,t.2.1,t.2.2}:Finset V)
def root (c:Case) : V:=embed (shell (start c))
def last (c:Case) : V:=embed (shell (start c+3))
def base (c:Case) : Edge:=edge (root c) (last c)
def cut (c:Case) : Fin 3→Edge := ![edge (owner (start c-1)) (root c),base c,edge (last c) (owner (start c+3))]
def starRow (j:Fin 4) : R:=Fin.castAdd 22 j
def payRow (c:Case) (j:Fin 17) : R:=⟨(slots[17*c.val+j.val]?.getD 0).toNat%26, Nat.mod_lt _ (by decide)⟩
def paid (c:Case) := Finset.univ.image starRow ∪ Finset.univ.image (payRow c)
def fee (c:Case) (j:Fin 17) := DiskCovering.N30.Lower.B16.K11.ElevenQuadData.charges[(code c (payRow c j)/15625)-1]?.getD ⟨0,0,0,0,0,0⟩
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
  (∃j:Fin 15,root c∈table c (core j) ∧ last c∈table c (core j)) ∧
  (∀i∈paid c,∃j:Z,j∉window c ∧ embed j∈table c i) ∧
  (∀i∈paid c,∃x y:Z,x≠y ∧ embed x∈table c i ∧ embed y∈table c i) ∧
  (∀j:Fin 17,(fee c j).a=0 ∧ (fee c j).b=0 ∧ 0≤(fee c j).cap ∧
    (code c (payRow c j)/15625)-1<DiskCovering.N30.Lower.B16.K11.ElevenQuadData.charges.size) ∧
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
theorem checks : DiskCovering.N30.Lower.B16.K11.ElevenQuadData.charges.all DiskCovering.N30.Lower.B16.K12.TwelveAreaPriceFast.checkFast=true := by native_decide

theorem scalar (c:Case) (j:Fin 17) : DiskCovering.N30.Lower.B16.K12.TwelveAreaPriceFast.checkFast (fee c j)=true := by
  have h:=((valid c).2.2.2.2.2.2.2.2.1 j).2.2.2
  simpa [fee,h] using Array.all_eq_true.mp checks _ h

def agrees (k:DiskCovering.N30.Lower.B17.Base16.B16.ElevenResidual.Model) (c:Case) :=
  ((Finset.univ:Finset (Fin 15)).image (fun j=>table c (core j))=k.faces.image (Finset.image embed)) ∧
    (k.faces.filter (fun f=>deep (center c)∈f)).card=4

instance (k:DiskCovering.N30.Lower.B17.Base16.B16.ElevenResidual.Model) (c:Case) : Decidable (agrees k c):=by unfold agrees;infer_instance

set_option maxRecDepth 100000 in
theorem all : ∀k:Fin DiskCovering.N30.Lower.B16.K11.ElevenResidualData.size,(fourSites (.residual k)).card≤1 →
    let n:=(lookup[k.val]?.getD 0).toNat
    if h:n-1<2221 then 0<n ∧ agrees (.residual k) ⟨n-1,h⟩ else False := by native_decide

theorem «matches» (k:Fin DiskCovering.N30.Lower.B16.K11.ElevenResidualData.size) (one:(fourSites (.residual k)).card≤1) : ∃c:Case,agrees (.residual k) c := by
  have h:=all k one
  dsimp only at h
  by_cases hc : (lookup[k.val]?.getD 0).toNat-1<2221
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
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenQuadModels
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenFourBill
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (I)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.TwoFiveStars
open scoped BigOperators
noncomputable section

variable {n : ℕ} {r : ℝ} (D : RadialStrictVoronoiCover n r) (m : Mdl)

structure Frame (table : R→Finset V) where
  v : V→Fin D.m
  F : R→D.Face
  tags : ∀i,(F i).val=(table i).image v
  injective : Function.Injective F
  deep : ∀b:Bool,v (center m b)∈deepSites D.center
  unique : ∀(b:Bool)(j:V),v j=v (center m b) ↔ j=center m b
  central : Finset.univ.image (fun j:Fin 16=>F (core j))=layer D (Q D) 3
  collar : Finset.univ.image (fun j:I=>F (rim j))=layer D (Q D) 2
  owner : ∀j:I,sector D (Finset.univ\Q D) (F (rim j))=angleAt (v (owner j)) (F (rim j))

variable (T : Frame D m (fset m))

theorem labels (i : R) :
    (T.F i).val={T.v (corners m i).1,T.v (corners m i).2.1,T.v (corners m i).2.2} := by
  simp only [T.tags,fset,Finset.image_insert,Finset.image_singleton]

theorem neq {α : Type*} [DecidableEq α] {a b c : α} (card : ({a,b,c}:Finset α).card=3) :
    a≠b ∧ a≠c ∧ b≠c := by
  constructor
  · rintro h;subst b
    have l:=(Finset.card_le_two : ({a,c}:Finset α).card≤2)
    simp at card;omega
  constructor
  · rintro h;subst c
    have l:=(Finset.card_le_two : ({a,b}:Finset α).card≤2)
    have e : ({a,b,a}:Finset α)={a,b} := by ext t;simp [or_comm]
    rw [e] at card;omega
  · rintro h;subst c
    have l:=(Finset.card_le_two : ({a,b}:Finset α).card≤2)
    simp at card;omega

private theorem distinct (i : R) :
    let t:=corners m i
    T.v t.1≠T.v t.2.1 ∧ T.v t.1≠T.v t.2.2 ∧ T.v t.2.1≠T.v t.2.2 :=
  neq ((labels D m T i) ▸ (T.F i).card)

def distance (u : Edge) := DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (T.v u.1) (T.v u.2)
private theorem edge_sq (a b : V) : distance D m T (edge a b)=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (T.v a) (T.v b) := by
  by_cases h : a≤b
  · simp [distance,edge,min_eq_left h,max_eq_right h]
  · have b' : b≤a := le_of_not_ge h
    simpa [distance,edge,min_eq_right b',max_eq_left b'] using DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.comm D (T.v b) (T.v a)

private theorem star_set (b:Bool) : Finset.univ.image (fun i:Fin 4=>T.F (head (part b i)))=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center (T.v (center m b)) := by
  ext f
  constructor
  · intro inp
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp inp
    rw [mem_star,labels,(verified m).1 b j];simp
  · intro hf
    have mem:=(mem_star _ _).mp hf
    have on:=at_deep D (T.deep b) mem
    rw [←T.central] at on
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp on
    rw [T.tags] at mem
    obtain ⟨u,hu,eq⟩:=Finset.mem_image.mp mem
    have index:=((verified m).2.1 b (core j)).mp (((T.unique b u).mp eq) ▸ hu)
    obtain ⟨i,ident⟩:=index
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg T.F ident.symm⟩

private theorem four (b:Bool) :
    (∑j:Fin 4,area (T.F (head (part b j))) upperRadius)≤
      (1/4:ℝ)*∑j:Fin 4,distance D m T (side m (part b j)) := by
  have raw : ∀(t:Bool)(i j:Fin 4),head (part t i)=head (part t j) → i=j:=by decide
  have inj : Function.Injective (fun j:Fin 4=>T.F (head (part b j))) := T.injective.comp (fun i j=>raw b i j)
  have interior:=mem_interiorSites.mp (Finset.mem_sdiff.mp (T.deep b)).1
  have degree : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center (T.v (center m b))).card=4 := by
    rw [←star_card D.normalizedCover interior,←star_set D m T,Finset.card_image_of_injective _ inj];simp
  have e:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.physical D interior degree
  rw [←star_set D m T,Finset.sum_image inj.injOn,Finset.sum_image inj.injOn] at e
  have support (j:Fin 4) : DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.rod D (T.v (center m b)) (T.F (head (part b j)))=distance D m T (side m (part b j)) := by
    have n:=distinct D m T (head (part b j))
    dsimp only at n
    have ids:=labels D m T (head (part b j))
    rw [(verified m).1 b j] at ids n
    rw [side,edge_sq]
    exact DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.named D ids n.1 n.2.1 n.2.2
  simpa only [support] using e

private theorem common_side (hU:D.rho<upperRadius) (j:Fin 8) : distance D m T (side m j)≤4 := by
  let t:=corners m (head j)
  let f:=T.F (head j)
  have ids:=labels D m T (head j)
  have n:=distinct D m T (head j)
  obtain ⟨r,r0,r1,_,_,sq,_,_⟩:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.circle_data D hU f (s:=T.v t.1) (C:=T.v t.2.1) (B:=T.v t.2.2)
    (by rw [show f.val=_ from ids];simp [t]) (by rw [show f.val=_ from ids];simp [t])
    (by rw [show f.val=_ from ids];simp [t]) n.1 n.2.1 n.2.2
  change distance D m T (edge t.2.1 t.2.2)≤4
  rw [edge_sq,DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.comm D (T.v t.2.1) (T.v t.2.2),sq]
  have rad : r^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ r0 r1 2
  have sin : (Real.sin (angleAt (T.v t.1) f))^2≤1:=by nlinarith only [Real.sin_sq_add_cos_sq (angleAt (T.v t.1) f),sq_nonneg (Real.cos (angleAt (T.v t.1) f))]
  nlinarith only [rad,sin,mul_nonneg (sub_nonneg.mpr sin) (sq_nonneg r)]

theorem two (hU:D.rho<upperRadius) :
    (∑j:Fin 8,area (T.F (head j)) upperRadius)≤
    (∑j:Fin 8,(weight m j:ℝ)*distance D m T (side m j))+(∑j:Fin 8,(1-4*(weight m j:ℝ))) := by
  let d:=fun j:Fin 8=>distance D m T (side m j)
  let a:=fun j:Fin 8=>area (T.F (head j)) upperRadius
  have split (u:Fin 8→ℝ) : (∑j:Fin 8,u j)=(∑j:Fin 4,u (part false j))+(∑j:Fin 4,u (part true j)) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    unfold part
    norm_num; ring
  have both : (∑j:Fin 8,a j)≤(1/4:ℝ)*∑j:Fin 8,d j:=by
    rw [split a,split d,mul_add]
    exact add_le_add (four D m T false) (four D m T true)
  have each (j:Fin 8) : (1/4:ℝ)*d j≤(weight m j:ℝ)*d j+(1-4*(weight m j:ℝ)) := by
    unfold weight
    split
    · norm_num
    · have bound:=common_side D m T hU j
      norm_num only [Rat.cast_zero,zero_mul,zero_add,mul_zero,sub_zero]
      dsimp only [d]
      linarith only [bound]
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each j)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at all
  exact both.trans all

private theorem individual (hU : D.rho<upperRadius) (i : Fin 18) :
    area (T.F (tail i)) upperRadius + ((charge m i).a:ℝ)*angleAt (T.v (corners m (tail i)).1) (T.F (tail i))+
      product m i (distance D m T)≤((charge m i).cap:ℝ) := by
  let t:=corners m (tail i)
  let f:=T.F (tail i)
  have ids:=labels D m T (tail i)
  have n:=distinct D m T (tail i)
  have prices:=(verified m).2.2.2.1 i
  have sign : (charge m i).a≤0 := by rw [prices.1];split <;> norm_num
  have paid:=DiskCovering.N30.Lower.B16.K12.TwelveAreaPriceFast.physicalFast D hU (charge m i) sign (by rw [prices.2.1]) prices.2.2
    (DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels.scalar m i) f (x:=T.v t.1) (y:=T.v t.2.1) (z:=T.v t.2.2)
    (by rw [show f.val=_ from ids];simp [t]) (by rw [show f.val=_ from ids];simp [t])
    (by rw [show f.val=_ from ids];simp [t]) n.1 n.2.1 n.2.2
  rw [prices.2.1] at paid
  simp only [product,edge_sq]
  dsimp only [t,f] at paid
  norm_num only [Rat.cast_zero,zero_mul,add_zero] at paid
  linarith only [paid]

private theorem splitRows (cost : R→ℝ) :
    (∑i:Fin 8,cost (head i))+(∑i:Fin 18,cost (tail i))=
    (∑i:Fin 16,cost (core i))+(∑i:I,cost (rim i)) := by
  have hi : Function.Injective head := fun _ _ h=>Fin.ext (by simpa only [head,Fin.val_castAdd] using congrArg Fin.val h)
  have ti : Function.Injective tail := fun _ _ h=>Fin.ext (by have v:=congrArg Fin.val h;simp [tail] at v;omega)
  have ci : Function.Injective core := fun _ _ h=>Fin.ext (by simpa only [core,Fin.val_castAdd] using congrArg Fin.val h)
  have ri : Function.Injective rim := fun _ _ h=>Fin.ext (by have v:=congrArg Fin.val h;simp [rim] at v;omega)
  rw [←Finset.sum_image hi.injOn,←Finset.sum_image ti.injOn,←Finset.sum_union (by decide),
    show Finset.univ.image head ∪ Finset.univ.image tail=Finset.univ by decide,
    ←Finset.sum_image ci.injOn,←Finset.sum_image ri.injOn,←Finset.sum_union (by decide),
    show Finset.univ.image core ∪ Finset.univ.image rim=Finset.univ by decide]

private theorem owner_sum : (∑i:Fin 18,((charge m i).a:ℝ)*angleAt (T.v (corners m (tail i)).1) (T.F (tail i)))=
    -0.64*∑f∈layer D (Q D) 2,sector D (Finset.univ\Q D) f := by
  have point (i : Fin 18) : ((charge m i).a:ℝ)*angleAt (T.v (corners m (tail i)).1) (T.F (tail i))=
      if h : 16≤(tail i).val then -0.64*sector D (Finset.univ\Q D) (T.F (tail i)) else 0 := by
    rw [((verified m).2.2.2.1 i).1]
    by_cases h : 16≤(tail i).val
    · let j:I:=⟨(tail i).val-16,by have := (tail i).isLt;omega⟩
      have e : tail i=rim j:=Fin.ext (by change (tail i).val=16+((tail i).val-16);omega)
      rw [ite_eq_left h,dite_eq_left h,e,((verified m).2.2.1 j).1,T.owner]
      norm_num
    · simp [h]
  have injRim : Function.Injective (fun j:I=>T.F (rim j)) :=
    fun i j e=>Fin.ext (by have v:=congrArg Fin.val (T.injective e);change 16+i.val=16+j.val at v;omega)
  rw [Finset.sum_congr rfl (fun i _=>point i),←T.collar,Finset.sum_image injRim.injOn]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.reduceSucc]
  norm_num [tail,rim]; ring

include T in
theorem ceiling (hU : D.rho<upperRadius) : (∑f∈layer D (Q D) 3,area f upperRadius)+
    ∑f∈layer D (Q D) 2,(area f upperRadius-0.64*sector D (Finset.univ\Q D) f)<24.53 := by
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>individual D m T hU i)
  simp only [Finset.sum_add_distrib,cancel,owner_sum D m T] at sum
  have capQ:=(verified m).2.2.2.2
  have capR : (∑i:Fin 18,((charge m i).cap:ℝ))+(∑j:Fin 8,(1-4*(weight m j:ℝ)))<24.53 := by
    have h:=(Rat.cast_lt (K:=ℝ)).mpr capQ;push_cast at h;linarith only [h]
  have totals:=splitRows (fun i=>area (T.F i) upperRadius)
  have ci : Function.Injective (fun j:Fin 16=>T.F (core j)) := T.injective.comp (fun _ _ e=>Fin.ext (by simpa only [core,Fin.val_castAdd] using congrArg Fin.val e))
  have oi : Function.Injective (fun j:I=>T.F (rim j)) := T.injective.comp (fun i j e=>Fin.ext (by
    have v:=congrArg Fin.val e;change 16+i.val=16+j.val at v;omega))
  rw [←T.central,←T.collar,Finset.sum_image ci.injOn,Finset.sum_sub_distrib,Finset.sum_image oi.injOn,
    ←Finset.mul_sum,Finset.sum_image oi.injOn]
  rw [←T.collar,Finset.sum_image oi.injOn] at sum
  linarith only [sum,capR,two D m T hU,totals]

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenFourBill
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenLayouts
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Base16.B16.TenForm (I J Form)
open scoped BigOperators

def layouts (A:Finset I) : List I→ℕ→List (List J)
  | [],r=>if r=0 then [[]] else []
  | i::is,r=>((List.finRange 4).filter (fun x:J=>decide (x.val≤r ∧ (i∈A ∨ x=0)))).flatMap
    (fun (x:J)=>(layouts A is (r-x.val)).map (fun xs:List J=>x::xs))

private theorem covers (A:Finset I) (h:I→J) (cold:∀i∉A,h i=0) (is:List I) :
    is.map h ∈ layouts A is ((is.map (fun i:I=>(h i).val)).sum) := by
  induction is with
  | nil => simp [layouts]
  | cons i is ih =>
    let n:=(is.map (fun j:I=>(h j).val)).sum
    change h i::is.map h ∈ layouts A (i::is) ((h i).val+n)
    apply List.mem_flatMap.mpr
    refine ⟨h i,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ⟨by omega,?_⟩⟩,?_⟩
    · by_cases e:i∈A
      · exact Or.inl e
      · exact Or.inr (cold i e)
    · apply List.mem_map.mpr
      exact ⟨is.map h,by simpa only [Nat.add_sub_cancel_left,n] using ih,rfl⟩

def readDigits (l:List J) (i:I) : J:=l.getD i.val 0

theorem listed {F:Form} (H:DiskCovering.N30.Lower.B17.Base16.B16.TenGeometry.Profile F) : List.ofFn F.hops ∈
    layouts F.active (List.finRange 10) (DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length F.kind) := by
  have h:=covers F.active F.hops H.cold (List.finRange 10)
  simpa only [←List.ofFn_eq_map,List.sum_ofFn,H.span] using h

theorem read_ofFn (f:I→J) : readDigits (List.ofFn f)=f := by
  funext i
  rw [readDigits,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

end DiskCovering.N30.Lower.B17.Base16.B16.TenLayouts
end
