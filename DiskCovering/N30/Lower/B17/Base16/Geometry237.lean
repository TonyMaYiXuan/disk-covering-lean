module

public import DiskCovering.N30.Lower.B16.K11.FourData
meta import DiskCovering.N30.Lower.B16.K11.FourData
public import DiskCovering.N30.Lower.B16.K12.AreaPriceFast
meta import DiskCovering.N30.Lower.B16.K12.AreaPriceFast
public import DiskCovering.N30.Lower.B16.K10.ModelData
meta import DiskCovering.N30.Lower.B16.K10.ModelData
public import DiskCovering.N30.Lower.B17.Base16.Geometry236
meta import DiskCovering.N30.Lower.B17.Base16.Geometry236
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z shell deep)
open scoped BigOperators
noncomputable section

abbrev Mdl:=Fin 648
abbrev V:=Fin 25
abbrev R:=Fin 26
abbrev Edge:=V×V
def data:=DiskCovering.N30.Lower.B16.K11.ElevenFourData.rows.decode.getD #[]
def lookup:=DiskCovering.N30.Lower.B16.K11.ElevenFourData.index.decode.getD #[]
def enc (m:Mdl) (i:R):=(data[26*m.val+i.val]?.getD 0).toNat
def corners (m:Mdl) (i:R) : V×V×V := let k:=enc m i;(⟨k%25, Nat.mod_lt _ (by decide)⟩,⟨(k/25)%25, Nat.mod_lt _ (by decide)⟩,⟨(k/625)%25, Nat.mod_lt _ (by decide)⟩)
def fset (m:Mdl) (i:R) := let t:=corners m i;({t.1,t.2.1,t.2.2}:Finset V)
def embed (j:Z) : V:=Fin.castAdd 11 j
def core (i:Fin 15) : R:=Fin.castAdd 11 i
def rim (i:I) : R:=Fin.natAdd 15 i
def owner (i:I) : V:=Fin.natAdd 14 i
def head (i:Fin 8) : R:=Fin.castAdd 18 i
def tail (i:Fin 18) : R:=Fin.natAdd 8 i
def part (b:Bool) (i:Fin 4) : Fin 8:=if b then Fin.natAdd 4 i else Fin.castAdd 4 i
def center (b:Bool) : V:=if b then 13 else 11
def charge (m:Mdl) (i:Fin 18) : DiskCovering.N30.Lower.B16.K12.TwelveAreaPrice.Fee:=
  DiskCovering.N30.Lower.B16.K11.ElevenFourData.charges[(enc m (tail i))/15625]?.getD ⟨0,0,0,0,0,0⟩
def weight (m:Mdl) (i:Fin 8) : ℚ:=if (enc m (head i))/15625=0 then 1/4 else 0
def edge (a b:V) : Edge:=(min a b,max a b)
def side (m:Mdl) (j:Fin 8):=let t:=corners m (head j);edge t.2.1 t.2.2
def coeff (m:Mdl) (i:Fin 18) (e:Edge) : ℚ :=
  let t:=corners m (tail i);let w:=charge m i
  (if e=edge t.2.2 t.2.1 then w.x else 0)+(if e=edge t.1 t.2.2 then w.y else 0)+(if e=edge t.2.1 t.1 then w.z else 0)

set_option maxRecDepth 100000 in
theorem coefficients : ∀m:Mdl,∀e:Edge,
    (∑i:Fin 18,coeff m i e)=∑j:Fin 8,if e=side m j then weight m j else 0 := by native_decide

def report (m:Mdl) : Prop :=
  (∀b:Bool,∀j:Fin 4,(corners m (head (part b j))).1=center b) ∧
  (∀b:Bool,∀i:R,center b∈fset m i ↔ ∃j:Fin 4,i=head (part b j)) ∧
  (∀j:I,(corners m (rim j)).1=owner j ∧ fset m (rim j)={owner j,embed (shell j),embed (shell (j+1))}) ∧
  (∀i:Fin 18,(charge m i).a=(if 15≤(tail i).val then -0.64 else 0) ∧ (charge m i).b=0 ∧ 0≤(charge m i).cap) ∧
  (∑i:Fin 18,(charge m i).cap)+(∑j:Fin 8,(1-4*weight m j))<24.53

instance (m:Mdl) : Decidable (report m):=by unfold report;infer_instance

theorem verified : ∀m:Mdl,report m := by native_decide

set_option maxRecDepth 100000 in
theorem scalar_gate : DiskCovering.N30.Lower.B16.K11.ElevenFourData.charges.all DiskCovering.N30.Lower.B16.K12.TwelveAreaPriceFast.checkFast=true := by native_decide

private theorem range : ∀m:Mdl,∀i:Fin 18,(enc m (tail i))/15625<DiskCovering.N30.Lower.B16.K11.ElevenFourData.charges.size := by native_decide

theorem scalar (m:Mdl) (i:Fin 18) : DiskCovering.N30.Lower.B16.K12.TwelveAreaPriceFast.checkFast (charge m i)=true := by
  have h:=range m i
  have all:=Array.all_eq_true.mp scalar_gate _ h
  simpa [charge,h] using all

def product (m:Mdl) (i:Fin 18) (d:Edge→ℝ) : ℝ :=
  let t:=corners m (tail i);let w:=charge m i
  (w.x:ℝ)*d (edge t.2.2 t.2.1)+(w.y:ℝ)*d (edge t.1 t.2.2)+(w.z:ℝ)*d (edge t.2.1 t.1)

theorem cancel (m:Mdl) (d:Edge→ℝ) : (∑i:Fin 18,product m i d)=∑j:Fin 8,(weight m j:ℝ)*d (side m j) := by
  have term (u:Edge) (w:ℚ) : (∑e:Edge,((if e=u then w else 0:ℚ):ℝ)*d e)=(w:ℝ)*d u := by
    calc (∑e:Edge,((if e=u then w else 0:ℚ):ℝ)*d e)
        = ∑e:Edge,if e=u then (w:ℝ)*d e else 0 := Finset.sum_congr rfl fun e _=>by by_cases h : e=u <;> simp [h]
      _ = (w:ℝ)*d u := by rw [Finset.sum_ite_eq'];simp
  have one (i:Fin 18) : (∑e:Edge,(coeff m i e:ℝ)*d e)=product m i d := by
    simp only [coeff,product,Rat.cast_add,add_mul,Finset.sum_add_distrib,term]
  have rel (e:Edge) : (∑i:Fin 18,(coeff m i e:ℝ))=∑j:Fin 8,if e=side m j then (weight m j:ℝ) else 0 := by
    have h:=congrArg (Rat.cast (K:=ℝ)) (coefficients m e)
    rw [Rat.cast_sum,Rat.cast_sum] at h
    refine h.trans (Finset.sum_congr rfl fun j _=>?_)
    by_cases hj : e=side m j <;> simp [hj]
  simp_rw [←one]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,rel,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

def fourSites (k:DiskCovering.N30.Lower.B17.Base16.B16.ElevenResidual.Model) :=
  (Finset.univ:Finset (Fin 3)).filter (fun j=>(k.faces.filter (fun f=>deep j∈f)).card=4)

def agrees (k:DiskCovering.N30.Lower.B17.Base16.B16.ElevenResidual.Model) (m:Mdl) :=
  (Finset.univ:Finset (Fin 15)).image (fun i=>fset m (core i))=k.faces.image (Finset.image embed)

instance (k:DiskCovering.N30.Lower.B17.Base16.B16.ElevenResidual.Model) (m:Mdl) : Decidable (agrees k m):=by unfold agrees;infer_instance

set_option maxRecDepth 100000 in
private theorem old : ∀k:Fin 2297,(fourSites (.original k)).card≤1 := by native_decide

set_option maxRecDepth 100000 in
private theorem newRows : ∀k:Fin DiskCovering.N30.Lower.B16.K11.ElevenResidualData.size,1<(fourSites (.residual k)).card →
    let n:=(lookup[k.val]?.getD 0).toNat
    if h:n-1<648 then 0<n ∧ agrees (.residual k) ⟨n-1,h⟩ else False := by native_decide

theorem «matches» {k:DiskCovering.N30.Lower.B17.Base16.B16.ElevenResidual.Model} (two:1<(fourSites k).card) : ∃m:Mdl,agrees k m := by
  cases k with
  | original j => have h:=old j;omega
  | residual j =>
    have h:=newRows j two
    dsimp only at h
    by_cases hc : (lookup[j.val]?.getD 0).toNat-1<648
    · rw [dite_eq_left hc] at h
      exact ⟨_,h.2⟩
    · rw [dite_eq_right hc] at h
      exact h.elim

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralBarrier
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g}
variable {F : LongCells.Double.PairedTen.Six M C h P f g} {rev : Bool}
local notation "r₀" => optimalRadius M.count
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
variable (T : LongCells.SixPlain.Strips.Inside.Sides M R rev) (L : TripleFan M R (rev:=rev) hb 3) (U : TripleFan M R (rev:=rev) hb 5)
variable (mid : (((Classification.MinimumStress.original M).val).Face))
local notation "V" => LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb
local notation "face" => faceAt M R hb T L U mid
local notation "z" => eulerPoints M R K hb T L U mid
local notation "side" => deepSide M R T

theorem dropped_avoids (plus t : Bool) (mode : t=touch M R hb T L U plus)
    (deep : side plus∈deepSites (((Classification.MinimumStress.original M).val).center)) (yz : T.y≠T.z) :
    ∀ i ∈ LongCells.SixPlain.Strips.Eleven.Supplement.Equality.dropped plus t, side plus ∉ (face i).val := by
  have shell (k : ℕ) : side plus ≠ V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k) := by
    rw [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name]
    exact LongCells.SixPlain.Strips.Eleven.Deep.off_shell M R deep _
  have a : side plus≠V 42 := shell 2
  have b : side plus≠V 35 := shell 3
  have c : side plus≠V 32 := shell 4
  have d : side plus≠V 36 := shell 5
  have e : side plus≠V 46 := shell 6
  have ls := (left_triple M R hb L T).2
  have us := (right_triple M R hb U T).2
  have lNe : L.sites 1≠T.y := ls ▸ L.sites.injective.ne (by decide : (1:Fin 4)≠2)
  have uNe : U.sites 2≠T.z := us ▸ U.sites.injective.ne (by decide : (2:Fin 4)≠1)
  have f0 : (face 0).val={V 35,V 32,T.y} := by
    rw [show face 0=T.left from rfl,mark_names T.leftMark,
      show 35=LongCells.SixPlain.Strips.Whole.shellNode 3 from rfl,show 32=LongCells.SixPlain.Strips.Whole.shellNode 4 from rfl,LongCells.SixPlain.Strips.Whole.shell_name,LongCells.SixPlain.Strips.Whole.shell_name]
  have f1 : (face 1).val={V 32,V 36,T.z} := by
    rw [show face 1=T.right from rfl,mark_names T.rightMark,
      show 32=LongCells.SixPlain.Strips.Whole.shellNode 4 from rfl,show 36=LongCells.SixPlain.Strips.Whole.shellNode 5 from rfl,LongCells.SixPlain.Strips.Whole.shell_name,LongCells.SixPlain.Strips.Whole.shell_name]
  have f2 : (face 2).val={V 42,V 35,L.sites 1} := by
    change (L.faces 0).val=_
    rw [mark_names (L.marks 0)]
    change {L.sites 0,V 35,L.sites 1}=_
    rw [L.start,show LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before 3)=42 from by decide]
  have f3 : (face 3).val={L.sites 1,V 35,T.y} := by
    change (L.faces 1).val=_
    rw [mark_names (L.marks 1)]
    change {L.sites 1,V 35,L.sites 2}=_
    rw [ls]
  have f4 : (face 4).val={T.z,V 36,U.sites 2} := by
    change (U.faces 1).val=_
    rw [mark_names (U.marks 1)]
    change {U.sites 1,V 36,U.sites 2}=_
    rw [us]
  have f5 : (face 5).val={U.sites 2,V 36,V 46} := by
    change (U.faces 2).val=_
    rw [mark_names (U.marks 2)]
    change {U.sites 2,V 36,U.sites 3}=_
    rw [U.stop,show LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle (LongCells.SixPlain.Strips.Eleven.Supplement.Short.after 5)=46 from by decide]
  intro i hi
  cases plus <;> cases t <;>
    simp only [LongCells.SixPlain.Strips.Eleven.Supplement.Equality.dropped,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hi <;>
    simp only [deepSide,Bool.false_eq_true,↓reduceIte] at a b c d e ⊢ <;>
    simp only [touch,Bool.false_eq_true,↓reduceIte] at mode <;>
    rcases hi with h | h <;> first
      | subst i; (first | rw [f0] | rw [f1] | rw [f2] | rw [f5]); simp only [Finset.mem_insert,Finset.mem_singleton]; grind
      | rcases h with h | h <;> first
          | subst i; rw [f2]; simp only [Finset.mem_insert,Finset.mem_singleton]; grind
          | rcases h with h | h <;> subst i <;>
            (first | rw [f3] | rw [f4] | rw [f5]) <;>
            simp only [Finset.mem_insert,Finset.mem_singleton] <;> grind

theorem euler_payments (hn : (((Classification.MinimumStress.original M).val).m)=30) (hk : R.K=11) (plus t : Bool)
    (mode : t=touch M R hb T L U plus) (deep : side plus∈deepSites (((Classification.MinimumStress.original M).val).center))
    (deg : (neighbors (((Classification.MinimumStress.original M).val).center) (side plus)).card=5) (yz : T.y≠T.z)
    (core : Mark (Classification.MinimumStress.original M).val rev mid T.y (R.shell R.mark) T.z) (neq : T.left≠T.right)
    (ml : mid≠T.left) (mr : mid≠T.right) (inner : mid∉collarSet R) :
    Fits (z plus t) r₀ (LongCells.SixPlain.Strips.Eleven.Supplement.FaceBill.charge ⟨true,LongCells.SixPlain.Strips.Eleven.Supplement.Equality.full.map (LongCells.SixPlain.Strips.Eleven.Supplement.Equality.tri plus t),8*triCap⟩) ∧
    Fits (z plus t) r₀ (LongCells.SixPlain.Strips.Eleven.Supplement.FaceBill.charge ⟨true,(LongCells.SixPlain.Strips.Eleven.Supplement.Equality.dropped plus t).map (LongCells.SixPlain.Strips.Eleven.Supplement.Equality.tri plus t),LongCells.SixPlain.Strips.Eleven.Supplement.Equality.cutRate t⟩) := by
  have source := euler_legs M R K hb T L U mid plus t mode core
  have oneDeep : T.y∈deepSites (((Classification.MinimumStress.original M).val).center) ∨ T.z∈deepSites (((Classification.MinimumStress.original M).val).center) := by cases plus <;> first | exact Or.inl deep | exact Or.inr deep
  have inj : Function.Injective face := by
    intro i j eq
    have nodup := seven_distinct M R hb hk T L U mid core yz neq ml mr oneDeep
    exact Fin.ext (congrArg Fin.val (nodup.injective_get eq))
  have collar (v : Site) (hv : v.val<70) : z plus t v=LongCells.SixPlain.Strips.Whole.points M R K hb v := ite_eq_left hv
  let E := Finset.univ \ collarSet R
  let select (ids : List (Fin 7)) := (ids.map face).toFinset
  have inside (i : Fin 7) : face i∉collarSet R := by
    fin_cases i
    · exact T.left_inner
    · exact T.right_inner
    · exact (Finset.mem_sdiff.mp (L.inside 0)).2
    · exact (Finset.mem_sdiff.mp (L.inside 1)).2
    · exact (Finset.mem_sdiff.mp (U.inside 1)).2
    · exact (Finset.mem_sdiff.mp (U.inside 2)).2
    · exact inner
  have sub (ids : List (Fin 7)) : select ids ⊆ E := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,inside i⟩
  have total := (diagram_faces (Classification.MinimumStress.original M).val).2
  have all : Fintype.card (((Classification.MinimumStress.original M).val).Face)=42 := by
    have e : Fintype.card (((Classification.MinimumStress.original M).val).Face)=(((Classification.MinimumStress.original M).val).faces.card) := Fintype.card_coe _
    omega
  have size (ids : List (Fin 7)) (nd : ids.Nodup) : (E\select ids).card=15-ids.length := by
    rw [Finset.card_sdiff_of_subset (sub ids)]
    dsimp only [E,select]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,all,collar_size R hb,hk,List.toFinset_card_of_nodup (nd.map inj),List.length_map]
  have val (ids : List (Fin 7)) (nd : ids.Nodup) :=
    valuation_of_caps M R hb T L U mid (LongCells.SixPlain.Strips.Eleven.Supplement.Equality.tri plus t) (LongCells.SixPlain.Strips.Eleven.Supplement.Equality.witnessNode t) source inj ids nd
  constructor
  · apply complement_of_value M R K hb hk (z plus t) collar hn _ (select LongCells.SixPlain.Strips.Eleven.Supplement.Equality.full)
      (val _ (by decide)) (sub _) (8*triCap)
    have cap := region_cap M (E\select LongCells.SixPlain.Strips.Eleven.Supplement.Equality.full)
    rw [size _ (by decide),show 15-LongCells.SixPlain.Strips.Eleven.Supplement.Equality.full.length=8 from rfl] at cap
    simpa only [Rat.cast_mul,Rat.cast_ofNat,Nat.cast_ofNat] using cap
  · let keys := LongCells.SixPlain.Strips.Eleven.Supplement.Equality.dropped plus t
    have distinct : keys.Nodup := by cases plus <;> cases t <;> decide
    apply complement_of_value M R K hb hk (z plus t) collar hn _ (select keys) (val keys distinct) (sub _) (LongCells.SixPlain.Strips.Eleven.Supplement.Equality.cutRate t)
    have allStar : DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) (side plus) ⊆ E\select keys := by
      intro f hf
      have atY := (mem_star _ _).mp hf
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,LongCells.SixPlain.Strips.Eleven.Deep.inner_only M R deep atY⟩,?_⟩
      intro present
      obtain ⟨i,found,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp present)
      exact dropped_avoids M R hb T L U mid plus t mode deep yz i found atY
    have cap := LongCells.SixPlain.Strips.Eleven.region M (Finset.mem_sdiff.mp deep).1 deg.le (E\select keys) allStar
    have len : 15-keys.length=(if t then 13 else 11) := by cases plus <;> cases t <;> decide
    rw [size keys distinct,len,ite_eq_right (by omega : (neighbors (((Classification.MinimumStress.original M).val).center) (side plus)).card ≠ 4)] at cap
    cases t
    · simpa only [LongCells.SixPlain.Strips.Eleven.Supplement.Equality.cutRate,Bool.false_eq_true,↓reduceIte,
        Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat] using cap
    · simpa only [LongCells.SixPlain.Strips.Eleven.Supplement.Equality.cutRate,↓reduceIte,
        Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat] using cap

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue
open DiskCovering.N30.Lower.B17.Base16.B16.TenForm (Label)
open scoped BigOperators
abbrev Mdl := Fin 9526
abbrev I := Fin 10
abbrev J := Fin 4

def number : Label→ℕ := Sum.elim Fin.val (fun i=>10+i.val)
def data := DiskCovering.N30.Lower.B16.K10.TenModelData.faceCodes.decode.getD #[]
def types := DiskCovering.N30.Lower.B16.K10.TenModelData.kinds.decode.getD #[]
def kind (m:Mdl) : DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind := match (types[m.val]?.getD 0).toNat with
  | 0=>.diamond | 1=>.paw | 2=>.path | _=>.claw
def face (m:Mdl) (r:Fin 16) := let size:=(data[16*m.val+r.val]?.getD 0).toNat
  Finset.univ.filter (fun z:Label=>size.testBit (number z))
def original (m:Mdl) := Finset.univ.image (face m)
def neighbors (m:Mdl) (i:Label) := ((original m).filter (fun f=>i∈f)).biUnion (fun f=>f.erase i)
def degree (m:Mdl) (j:J) := ((original m).filter (fun f=>Sum.inr j∈f)).card
def few (m:Mdl) := Finset.univ.filter (fun j:J=>degree m j=4)
def cap (m:Mdl) := (List.finRange 10).any (fun i=>decide (Sum.inl (i+3)∈neighbors m (Sum.inl i)))
def report (m:Mdl) : Prop :=
  (original m).card=16 ∧ (∀u∈original m,u.card=3) ∧ (∀j:J,4≤degree m j ∧ degree m j≤9) ∧
    (few m).card≤2 ∧ (∀e∈DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots (kind m),e.1∈few m → e.2∉few m) ∧
    (∀i j:J,Sum.inr j∈neighbors m (Sum.inr i) ↔ B15.PositiveCells.FourCensus.graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask (kind m)) i j=true) ∧
    (((few m).card≤1 ∧ ((few m).Nonempty → cap m=false)) ↔ m.val<3205)

instance (m:Mdl) : Decidable (report m) := by unfold report;infer_instance

private def reportFast (m:Mdl) : Bool :=
  let orig := original m
  let deg (j:J) := (orig.filter (fun f=>Sum.inr j∈f)).card
  let fw := Finset.univ.filter (fun j:J=>deg j=4)
  let nb (i:Label) := (orig.filter (fun f=>i∈f)).biUnion (fun f=>f.erase i)
  let cp := (List.finRange 10).any (fun i=>decide (Sum.inl (i+3)∈nb (Sum.inl i)))
  decide (orig.card=16) &&
    decide (∀r:Fin 16,(face m r).card=3) &&
    decide (∀j:J,4≤deg j ∧ deg j≤9) &&
    decide (fw.card≤2) &&
    decide (∀e∈DiskCovering.N30.Lower.B17.Base16.B16.TenRidges.slots (kind m),e.1∈fw → e.2∉fw) &&
    decide (∀i j:J,Sum.inr j∈nb (Sum.inr i) ↔ B15.PositiveCells.FourCensus.graphAt (DiskCovering.N30.Lower.B17.Base16.B16.TenCore.mask (kind m)) i j=true) &&
    decide ((fw.card≤1 ∧ (fw.Nonempty → cp=false)) ↔ m.val<3205)

set_option maxRecDepth 100000 in
private theorem verifiedFast : ∀m:Mdl,reportFast m=true := by native_decide

theorem verified : ∀m:Mdl,report m := by
  intro m
  have h := verifiedFast m
  simp only [reportFast, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  refine ⟨h1, ?_, h3, h4, h5, h6, h7⟩
  intro u hu
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
  exact h2 r

set_option maxRecDepth 100000 in
theorem counts :
    ((Finset.univ:Finset Mdl).filter (fun m=>(few m).card=2)).card=3889 ∧
    ((Finset.univ:Finset Mdl).filter (fun m=>(few m).card=1 ∧ cap m=true)).card=2432 := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue
end
