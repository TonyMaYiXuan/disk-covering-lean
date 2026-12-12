module

public import DiskCovering.N30.Lower.B18.K10.Marked.Mesh
public import DiskCovering.N30.Lower.B18.K10.Zero.Exit

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedZero
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Zero.B18Actual.TenZeroMount Zero.B18Actual.TenZeroPlan
open scoped BigOperators

abbrev localName (z : Corner) (i : Site) := inside i=true ∨ i=z.link 2

def separate : Atom→Bool
  | .corner z _=>decide (localName z z.hub ∧ ∀i,localName z (z.link i))
  | _=>true

/-- Label each selected empty receiver by the preceding SSO owner in the
merged ring. All other vertices of its four real faces are interior. -/
def options (q v : ℚ) (F : Finset Tile) (Z : Finset (Fin 10)) :=
  let corners:=(List.finRange 10).flatMap fun i=>if i∈Z then
    ((List.finRange 10).map shell++([Sum.inr (Sum.inr false),Sum.inr (Sum.inr true)] : List Site)).filterMap fun x=>
      let owner:=own (DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedMesh.previous Z 10 i).val
      let z:Corner:=⟨shell i,![x,shell (i-1),owner,shell (i+1)]⟩
      (Zero.B18Actual.TenZeroRates.rates.find? (fun r=>r.1==rate q v x)).bind fun r=>
        let a:=Atom.corner z r
        if a.valid q v F && separate a then some a else none
    else []
  corners++surfaceAtoms q v F

def limit (q v : ℚ) (gain : Nat) :=
  (8.09+q+v)*(2*3.141592)-18*1.5968+(gain:ℚ)/10000

def quote (C : Finset Tile) (Z : Finset (Fin 10)) (gain : Nat) (r : ℚ×ℚ) :=
  let F:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedMesh.mesh C Z
  let B:=compose r.1 r.2 F (options r.1 r.2 F Z)
  ((search B F.card (2^F.card-1) {}).1).any fun h=>
    accept r.1 r.2 F (limit r.1 r.2 gain) h.2 && h.2.all separate

def pairs : List (ℚ×ℚ):=[(-0.30,-0.30),(0,-0.85),(0,-0.60)]++rates
def paid (C : Finset Tile) (Z : Finset (Fin 10)) (gain : Nat) :=
  decide ((Pairs.B18Actual.TenPairPlan.whole C).card=22 ∧ (DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedMesh.mesh C Z).card=22) &&
    pairs.any (quote C Z gain)

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "J" => Pairs.B18Actual.TenPairChart.actual M T hb

/-- No injectivity on the ten symbolic owners is needed. The four-face row
uses at most one such owner, and all twelve interior labels are unchanged. -/
theorem local_inj (z : Corner) (a b : Site) (ha : localName z a) (hb' : localName z b)
    (eq : J a=J b) : a=b:=by
  have eq':Pairs.B18Actual.TenPairChart.rename W a=Pairs.B18Actual.TenPairChart.rename W b:=
    Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge eq
  cases a with
  | inl j=>
    cases b with
    | inl k=>exact (ha.resolve_left (by simp [inside])).trans (hb'.resolve_left (by simp [inside])).symm
    | inr k=>cases eq'
  | inr j=>
    cases b with
    | inl k=>cases eq'
    | inr k=>exact eq'

theorem sum {F : Finset Tile} (e : ↥F≃↥(Pairs.B18Actual.TenPairChart.layers M))
    (faces : ∀i,(e i).val.val=i.val.image J) (q v c : ℚ) (rows : List Atom)
    (ok : accept q v F c rows=true) (safe : rows.all separate=true) :
    (∑f∈Pairs.B18Actual.TenPairChart.layers M,Pairs.B18Actual.TenPairGeometry.cost D (Pairs.B18Actual.TenPairExit.feeAt M T q v) f)<(c:ℝ):=by
  obtain ⟨cover,checked⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨unique,exactSet,ceiling⟩:=of_decide_eq_true cover
  let node (t : Tile) : M.diagram.Face:=if h:t∈F then (e ⟨t,h⟩).val else
    Classification.BoundaryFacePrices.face D (DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M T.P hb 0)
  let fee:=Pairs.B18Actual.TenPairGeometry.cost D (Pairs.B18Actual.TenPairExit.feeAt M T q v)
  have image (i : Tile) (h : i∈F) : (node i).val=i.image J:=by
    simpa only [node,dite_eq_left h] using faces ⟨i,h⟩
  have ratesAt (x : Site) : Pairs.B18Actual.TenPairExit.feeAt M T q v (J x)=(rate q v x:ℝ):=by
    have h:=Zero.B18Actual.TenZeroExit.name M T hb q v (Pairs.B18Actual.TenPairChart.rename W x)
    cases x <;> exact h
  have each (a : Atom) (used : a∈rows) : (a.cells.map (fee ∘ node)).sum≤(a.fare q v:ℝ):=by
    apply Zero.B18Actual.TenZeroCover.cells_at D q v J _ ratesAt F node image a (List.all_eq_true.mp checked _ used)
    · intro t ht
      rw [←exactSet]
      exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a,used,ht⟩)
    · intro z r matchRow corners
      subst a
      have names:=of_decide_eq_true (show decide (localName z z.hub ∧ ∀i,localName z (z.link i))=true from
        List.all_eq_true.mp safe _ used)
      obtain ⟨inj,away,_⟩:=of_decide_eq_true corners
      exact ⟨fun i j same=>inj (local_inj M T hb z _ _ (names.2 i) (names.2 j) same),
        fun i same=>away i (local_inj M T hb z _ _ names.1 (names.2 i) same)⟩
  have agg (L : List Atom) (sub : ∀a∈L,a∈rows) : ((L.flatMap Zero.B18Actual.TenZeroPlan.Atom.cells).map (fee ∘ node)).sum≤
      (((L.map (Zero.B18Actual.TenZeroPlan.Atom.fare q v)).sum:ℚ):ℝ):=by
    induction L with
    | nil=>simp
    | cons a L ih=>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Rat.cast_add]
      exact add_le_add (each a (sub a (by simp))) (ih (fun b hb=>sub b (List.mem_cons_of_mem a hb)))
  have account:((rows.flatMap Zero.B18Actual.TenZeroPlan.Atom.cells).map (fee ∘ node)).sum=∑f∈Pairs.B18Actual.TenPairChart.layers M,fee f:=by
    calc _=∑t∈(rows.flatMap Zero.B18Actual.TenZeroPlan.Atom.cells).toFinset,(fee ∘ node) t:=(List.sum_toFinset _ unique).symm
         _=∑t : ↥F,fee (e t).val:=by
           rw [exactSet,Finset.sum_subtype F (fun _=>Iff.rfl)]
           exact Finset.sum_congr rfl (fun t _=>by simp [node,t.property])
         _=∑s : ↥(Pairs.B18Actual.TenPairChart.layers M),fee s.val:=e.sum_comp (fun s=>fee s.val)
         _=∑f∈Pairs.B18Actual.TenPairChart.layers M,fee f:=(Finset.sum_subtype _ (fun _=>Iff.rfl) fee).symm
  have bound:=agg rows (fun a h=>h)
  rw [account] at bound
  exact bound.trans_lt (by exact_mod_cast ceiling)

theorem ear_gain (one : ears D=1) : 5636≤Degrees.B18Actual.TenDegreeScore.score W:=by
  obtain ⟨e,k,mark⟩:=Caps.B18Actual.CapRead.original M T.P T.ten T.whole one
  have skip : ((originalWord M T.P T.ten T.whole).skip) e k=true:=by simpa using mark e k
  have belongs : k∈Degrees.B18Actual.TenDegreeScore.skipped W e:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,skip⟩
  have pos : 0<(Degrees.B18Actual.TenDegreeScore.skipped W e).card:=Finset.card_pos.mpr ⟨k,belongs⟩
  have part : 5636≤Degrees.B18Actual.TenDegreeScore.earned W e:=by
    dsimp only [Degrees.B18Actual.TenDegreeScore.earned]
    split_ifs <;> omega
  exact part.trans (Finset.single_le_sum (f:=Degrees.B18Actual.TenDegreeScore.earned W) (fun i _=>Nat.zero_le _) (Finset.mem_univ e))

include hb in
theorem physical (hm : M.diagram.m=30)
    (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (Z : Finset (Fin 10)) (empty : ∀i∈Z,((originalWord M T.P T.ten T.whole).width) i=0) (gain : Nat) (income : gain≤Degrees.B18Actual.TenDegreeScore.score W)
    (settled : paid C Z gain=true) : False:=by
  obtain ⟨size,used⟩:=Bool.and_eq_true_iff.mp settled
  obtain ⟨original,merged⟩:=of_decide_eq_true size
  obtain ⟨r,member,hit⟩:=List.any_eq_true.mp used
  have positive:0<(8.09:ℚ)+r.1+r.2:=by
    simp [pairs,rates] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  obtain ⟨e,faces⟩:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedMesh.chart_few M T hb hm T.ears_max C src Z empty original merged
  let F:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedMesh.mesh C Z
  let B:=compose r.1 r.2 F (options r.1 r.2 F Z)
  change ((search B F.card (2^F.card-1) {}).1).any _=true at hit
  cases res : (search B F.card (2^F.card-1) {}).1 with
  | none=>simp [res] at hit
  | some witness=>
    obtain ⟨verified,safe⟩:=Bool.and_eq_true_iff.mp (show
      accept r.1 r.2 F (limit r.1 r.2 gain) witness.2 && witness.2.all separate=true by simpa [res] using hit)
    have upper:=sum M T hb e faces r.1 r.2 _ witness.2 verified safe
    rw [Pairs.B18Actual.TenPairExit.account_at] at upper
    have outer:=Fans.Four.B18Actual.FourFanGain.inner M T.P T.whole hb T.ears_max
    have gain':=Degrees.B18Actual.TenDegreeScore.lower M T.P T.ten T.whole hb T.ears_max
    have amp:0≤((8.09:ℝ)+(r.1:ℝ)+(r.2:ℝ)):=by
      have h : ((0:ℚ):ℝ)≤((8.09+r.1+r.2:ℚ):ℝ):=Rat.cast_le.mpr positive.le
      norm_num at h ⊢
      linarith only [h]
    have pi:=mul_le_mul_of_nonneg_left Real.pi_gt_d6.le amp
    have takes : (gain:ℝ)≤Degrees.B18Actual.TenDegreeScore.score W:=by exact_mod_cast income
    unfold limit at upper
    push_cast at upper
    linarith only [upper,outer,gain',pi,takes]

end
end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedZero
