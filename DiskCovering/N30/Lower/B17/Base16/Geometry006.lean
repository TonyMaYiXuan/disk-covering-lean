module

public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.N30.Lower.B16.LongCells.Minimum
meta import DiskCovering.N30.Lower.B16.LongCells.Minimum
public import DiskCovering.N30.Lower.B17.Base16.Geometry005
meta import DiskCovering.N30.Lower.B17.Base16.Geometry005
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Energy.IntegerGramSchur
meta import DiskCovering.N30.Lower.Energy.IntegerGramSchur

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.Leaf.Chart
open Root (upperRadius)
open DiskCovering.N30.Lower.B16.Leaf (Collar frame loose_reflection)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B16Profile.SixteenProfile DiskCovering.N30.Lower.B17.Base16.B16.Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B18.Terminal DiskCovering.N30.Lower.B16.Individual.Hermitian Energy.Graph.IntegerGram
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {p x : Fin D.m}
variable {k : ℕ} {t : Fin k→ℕ} (C : Collar D p x k t) (hb : D.B=16)
variable (r : DiskCovering.N30.Lower.B16.Leaf.Price.Row) (j : ℕ) (b : Bool)
local notation "H" => (Header.mk r.slots r.faces)
variable (A : Selected D C ((Header.mk r.slots r.faces)) j b) (fit : Fits (List.ofFn t) ((Header.mk r.slots r.faces)) j b)
variable (head : r.slots.take 34=List.range 34)
local notation "Z" => position D C hb A
local notation "nameOf" => @siteName n R D p x k t C (Header.mk r.slots r.faces) j b

include fit in
theorem ordinary {a v : ℕ} (small : a<96) (i : Fin r.faces.length)
    (who : r.slots[a]?=some (100+i.val)) (touch : v∈corners (r.faces.get i)) :
    sqDist (Z (node a)) (Z (node v))≤D.rho^2:=by
  rw [witness_position D C hb A small i who,vertex_position D C hb A fit i v touch,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror_distance]
  exact D.witness_rods (A.S i) (face_mem D C A i v touch)

private theorem mirror_other (b : Bool) (a c q : Point) :
    DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b a) (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b c) (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b q)=
      PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other a c q) := by
  cases b
  · rfl
  · dsimp [PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror,DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other]; exact Prod.ext (by ring) (by ring)

include head fit in
theorem reflected (hU : D.rho<upperRadius) (hr : 1/5≤D.rho) {a v : ℕ}
    (lt : a<16) (i : Fin r.faces.length) (vs : v∈corners (r.faces.get i))
    (asite : 16+a∈corners (r.faces.get i)) (bsite : 16+(a+15)%16∈corners (r.faces.get i))
    (va : v≠16+a) (vb : v≠16+(a+15)%16) :
    sqDist (Z (node v)) (DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other (Z (own a)) (Z (own (a+15))) (Z (pin a)))+
      5*sqDist (Z (pin a)) (Z (own a))≤6*D.rho^2 := by
  let u : Fin 16:=⟨a,lt⟩
  let I:=outer D hb C.frame.start b
  let base:=pointIndex D hb C.frame.start b u
  let src:=D.center (nameOf v)
  let pinPt:=D.boundary.switch base
  have prev : (u-1).val=(a+15)%16:=(show ∀l : Fin 16,(l-1).val=(l.val+15)%16 by decide +kernel) u
  have nextId : nameOf (16+a)=D.boundary.owner (I u):=owner_name D C hb head u
  have prevId : nameOf (16+(a+15)%16)=D.boundary.owner (I (u-1)):=by
    rw [←prev];exact owner_name D C hb head (u-1)
  have inside:=face_mem D C A i v vs
  have ma:=face_mem D C A i (16+a) asite
  have mb:=face_mem D C A i _ bsite
  have inj:=face_inj D C A i
  have na : nameOf v≠nameOf (16+a):=fun e=>va (inj (List.mem_toFinset.mpr vs) (List.mem_toFinset.mpr asite) e)
  have nb : nameOf v≠nameOf (16+(a+15)%16):=fun e=>vb (inj (List.mem_toFinset.mpr vs) (List.mem_toFinset.mpr bsite) e)
  rw [nextId] at ma na
  rw [prevId] at mb nb
  have he:=endpoints D hb C.frame.start b u
  have qv : Z (pin a)=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b pinPt:=pin_position D C hb A head u
  have L : Z (own a)=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.center (D.boundary.owner (I u))):=owner_position D C hb A head u
  have eq : own (a+15)=own (u-1).val:=by rw [prev];simp [own]
  have U : Z (own (a+15))=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.center (D.boundary.owner (I (u-1)))):=eq ▸ owner_position D C hb A head (u-1)
  rw [vertex_position D C hb A fit i v vs,L,U,qv,mirror_other,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror_distance,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror_distance]
  have tie:=D.boundary.switch_equidistant base
  have comm (a b q : Point) : DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other a b q=DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other b a q:=by
    unfold DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other;exact Prod.ext (by ring) (by ring)
  change sqDist src (DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other (D.center (D.boundary.owner (I u)))
    (D.center (D.boundary.owner (I (u-1)))) pinPt)+5*sqDist pinPt (D.center (D.boundary.owner (I u)))≤_
  cases b with
  | false=>
    change base=I (u-1) ∧ D.boundary.next base=I u at he
    rw [←he.1] at mb nb ⊢
    rw [←he.2] at ma na ⊢
    rw [comm,←tie]
    exact loose_reflection D hr hU base (A.S i) mb ma inside nb na
  | true=>
    change base=I u ∧ D.boundary.next base=I (u-1) at he
    rw [←he.1] at ma na ⊢
    rw [←he.2] at mb nb ⊢
    exact loose_reflection D hr hU base (A.S i) ma mb inside na nb

include fit head in
theorem paid (hn : D.m≤30) (hU : D.rho<upperRadius) (hr : 1/5≤D.rho)
    (legal : r.coupons.all DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.legal=true) (parts : r.coupons.all (fun e=>decide (Uses r e))=true) :
    Paid r Z D.rho := by
  intro e mem
  obtain ⟨ub,_⟩:=of_decide_eq_true (List.all_eq_true.mp legal _ mem)
  have uses:=of_decide_eq_true (List.all_eq_true.mp parts _ mem)
  let c:=e.code
  have anchors:=anchor_fields D C hb A head e.a
  obtain ⟨un,av,tie,wall⟩:=anchors
  by_cases hi : 7≤e.code
  · have pay:=DiskCovering.N30.Lower.B17.Base16.B16.Leaf.FaceBills.paid D C r j b A Z (vertex_position D C hb A fit) hb hn
      ((DiskCovering.N30.Lower.B17.Base16.B16.Leaf.SelectedArea.owner_cycle D Z b (outer D hb C.frame.start b) (outer_order D hb C.frame.start b)
        (owner_position D C hb A head)).trans (DiskCovering.N30.Lower.B17.Base16.B16.Leaf.SelectedArea.all_amount D).symm) e hi ub uses
    rw [ite_eq_right (by omega)]
    exact pay
  have u8 : valuation Z (diag (pin e.a))=8:=by rw [diagonal,un,mul_one]
  rcases (show e.code=0 ∨ e.code=1 ∨ e.code=2 ∨ e.code=3 ∨ e.code=4 ∨ e.code=5 ∨ e.code=6 by omega)
    with eq|eq|eq|eq|eq|eq|eq
  · simp [eq,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.form,u8,cost,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.bias,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.tariff]
  · simp only [eq,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.form,distance]
    norm_num [cost,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.bias,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.tariff,eq]; linarith only [av]
  · simp only [eq,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.form,distance]
    norm_num [cost,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.bias,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.tariff,eq]; linarith only [av,tie]
  · simp [eq,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.form,value_append,distance,tie,cost,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.bias,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.tariff]
  · simp only [Uses,eq] at uses
    obtain ⟨small,_,h,hh,who,touch⟩:=uses
    let i : Fin r.faces.length:=⟨h,List.mem_range.mp hh⟩
    have vi : e.b∈corners (r.faces.get i):=by
      simpa only [List.getElem?_eq_getElem i.isLt,Option.getD_some,List.get_eq_getElem,i] using touch
    have pay:=ordinary D C hb r j b A fit small i who vi
    simp only [eq,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.form,distance]
    norm_num [cost,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.bias,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.tariff,eq]; linarith only [pay]
  · simp only [Uses,eq] at uses
    obtain ⟨lt,_,f,memf,v,one,two,va,vb⟩:=uses
    obtain ⟨i,ei⟩:=List.mem_iff_get.mp memf
    rw [←ei] at v one two
    have pay:=reflected D C hb r j b A fit head hU hr lt i v one two va vb
    let U:=Z (own e.a)
    let V:=Z (own (e.a+15))
    let P:=Z (pin e.a)
    let S:=Z (node e.b)
    have coeff : valuation Z (formRod [(pin e.a,1),(node e.b,1),(own e.a,-1),(own (e.a+15),-1)])=
        8*sqDist S (DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other U V P):=by
      unfold valuation
      rw [formRod,incidence_value]
      simp [DiskCovering.N30.Lower.B16.Individual.Hermitian.Incidence.cost,linear,P,S,U,V,sqDist,DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other]; ring
    simp only [eq,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.form,value_append,coeff,distance]
    norm_num [cost,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.bias,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.tariff,eq]; linarith only [pay]
  · have zero:=(anchor_fields D C hb A head 0).1
    simp only [eq,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.form,value_append,value_scale,diagonal,zero]
    norm_num [cost,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.bias,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.tariff,eq]; linarith only [wall]

end
end DiskCovering.N30.Lower.B17.Base16.B16.Leaf.Chart
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.Geometry.Basic (cross dot sqNorm vsmul)
open DiskCovering.Geometry.Circle (sqDist_scale)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B18.Terminal DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
open DiskCovering.N30.Lower.Classification Classification.MinimumStress Classification.MinimumWeights B15.PositiveCells
open Energy.Graph.IntegerGram
open scoped BigOperators
noncomputable section

def cost (a : Charge) (r : ℝ) := 8*((a.bias:ℝ)+r^2*(a.rate:ℝ))

def Fits (z : Site→Point) (r : ℝ) (a : Charge) : Prop :=
  if a.equality then valuation z a.form=cost a r else valuation z a.form≤cost a r

def Placed (s u : ℕ) (z : Site→Point) (r : ℝ) : Prop := ∀ a∈charges s u,Fits z r a

def LocalPlacement (s u : ℕ) (z : Site→Point) (r : ℝ) : Prop :=
  ∀ a∈(localCharges s u).1++(localCharges s u).2,Fits z r a

theorem account (xs : Items) (z : Site→Point) (r : ℝ)
    (each : ∀ e∈xs,(e.2:ℝ)*valuation z e.1.form≤(e.2:ℝ)*cost e.1 r) :
    valuation z (composite xs)≤8*((constant xs:ℝ)+r^2*(tariff xs:ℝ)) := by
  induction xs with
  | nil=>simp [composite,constant,tariff,value]
  | cons e xs ih=>
    have one:=each e List.mem_cons_self
    have tail:=ih (fun x hx=>each x (List.mem_cons_of_mem _ hx))
    change value (scale e.2 e.1.form ++ composite xs) (Energy.Graph.Physical.coords z)≤_
    rw [value_append,value_scale]
    unfold valuation at one tail
    simp only [constant,tariff,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast]
    change _≤8*((e.1.bias:ℝ)*e.2+(constant xs:ℝ)+r^2*((e.1.rate:ℝ)*e.2+(tariff xs:ℝ)))
    dsimp only [cost] at one
    nlinarith only [one,tail]

theorem impossible (row : Row) (checkedRow : checkRow row=true) (z : Site→Point) (r : ℝ)
    (r0 : 0≤r) (rU : r≤(unitCap:ℝ)) (paid : Placed row.shape row.shift z r)
    (floor : 8*(floorCap:ℝ)≤valuation z objective) : False := by
  obtain ⟨tests,gram⟩:=Bool.and_eq_true_iff.mp checkedRow
  obtain ⟨_,legal,strict⟩:=of_decide_eq_true tests
  have each (e : Charge×ℤ) (mem : e∈row.items) :
      (e.2:ℝ)*valuation z e.1.form≤(e.2:ℝ)*cost e.1 r := by
    have h:=paid e.1 (List.of_mem_zip mem).1
    unfold Fits at h
    by_cases eq : e.1.equality=true
    · rw [ite_eq_left eq] at h
      rw [h]
    · rw [ite_eq_right eq] at h
      have pass:=List.all_eq_true.mp legal e mem
      have nn : 0≤e.2:=of_decide_eq_true (by simpa [Bool.eq_false_iff.mpr eq] using pass)
      exact mul_le_mul_of_nonneg_left h (by exact_mod_cast nn)
  have s:=account row.items z r each
  have g:=DiskCovering.N30.Lower.Energy.IntegerGramSchur.checkForm_sound 1 _ gram (Energy.Graph.Physical.coords z)
  rw [value_append,value_scale,Int.cast_neg] at g
  have er:=pow_le_pow_left₀ r0 rU 2
  let t:=(tariff row.items:ℝ)
  have pay : r^2*t≤(unitCap:ℝ)^2*max 0 t:=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg r)).trans
      (mul_le_mul_of_nonneg_right er (le_max_left _ _))
  have cap : (constant row.items:ℝ)+max 0 t*(unitCap:ℝ)^2<(den:ℝ)*(floorCap:ℝ):=by
    dsimp only [t];exact_mod_cast strict
  have limit:=mul_le_mul_of_nonneg_left floor (show 0≤(den:ℝ) by norm_num [den])
  dsimp only [t] at pay cap
  linarith only [g,s,pay,cap,limit]

theorem original_circle_row {ρ : ℝ} (M : StrictModel ρ) (j : Fin (original M).val.B) :
    let p:=originalPin M j
    let q:=originalPin M ((original M).val.boundary.next j)
    4*cross p q+sqDist p q=8*summand (2*assignedArc M j) := by
  let k:=(original M).val.boundary.next j
  let p:=originalPin M j
  let q:=originalPin M k
  have nn : 0<(Q M)^2:=sq_pos_of_pos (zero_lt_one.trans (admissible M).1)
  have times (a b : Point) : cross (vsmul (Q M) a) (vsmul (Q M) b)=(Q M)^2*cross a b ∧
      dot (vsmul (Q M) a) (vsmul (Q M) b)=(Q M)^2*dot a b:=by
    constructor <;> dsimp [cross,dot,vsmul] <;> ring
  have sc:=assigned_sine_any M j
  change cross (vsmul (Q M) p) (vsmul (Q M) q)=(Q M)^2*Real.sin (2*assignedArc M j) at sc
  rw [(times p q).1] at sc
  have co:=assigned_cosine M j
  change dot (vsmul (Q M) p) (vsmul (Q M) q)=(Q M)^2*Real.cos (2*assignedArc M j) at co
  rw [(times p q).2] at co
  have d : sqDist p q=sqNorm p+sqNorm q-2*dot p q:=by dsimp [sqDist,sqNorm,dot];ring
  rw [pin_unit M j,pin_unit M k,mul_left_cancel₀ nn.ne' co] at d
  change 4*cross p q+sqDist p q=8*summand (2*assignedArc M j)
  rw [mul_left_cancel₀ nn.ne' sc,d,summand]
  ring

/-- The circle cost on the same minimum as the cap rods. Every summand uses its
true oriented gap, including the seam and possible coincidence of switches. -/
theorem minimum_floor {ρ : ℝ} (M : StrictModel ρ) (hb : (original M).val.B=16)
    (z : Site→Point) (pins : ∀ i : Fin 16,z (pin i.val)=originalPin M (Fin.cast hb.symm i)) :
    8*(floorCap:ℝ)≤valuation z objective := by
  let g (i : Fin 16):=2*assignedArc M (Fin.cast hb.symm i)
  have next (i : Fin 16) : (original M).val.boundary.next (Fin.cast hb.symm i)=Fin.cast hb.symm (i+1):=by
    apply Fin.ext
    rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (original M).val.boundary,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    change (i.val+1)%(original M).val.B=(i.val+1)%16
    rw [hb]
  have fstep (i : Fin 16) : pin (i.val+1)=pin (i+1).val:=by
    apply Fin.ext
    change ((i.val+1)%16)%96=(((i.val+1)%16)%16)%96
    simp
  apply objective_of_rows z g
  · intro i
    have h:=common_gap_bound M (Fin.cast hb.symm i)
    exact ⟨h.1,by dsimp only [g];linarith only [h.2,Real.pi_lt_d4]⟩
  · simp only [g,←Finset.mul_sum]
    have h:=Equiv.sum_comp (finCongr hb.symm) (assignedArc M)
    rw [show (∑ i : Fin 16,assignedArc M (Fin.cast hb.symm i))=∑ i,assignedArc M i from h,(assigned_budget M).1]
  · intro i
    let j:=Fin.cast hb.symm i
    rw [fstep,pins,pins,←next]
    exact original_circle_row M j

/-- Ten mixed, nine plain and eighteen marked original placements. Reflection
changes the whole common owner order, including the side of the marked ear. -/
inductive Description where
  | mixed (offset : Fin 10)
  | plain (offset : Fin 9)
  | marked (offset : Fin 9) (rightEar : Bool)

def Description.chart : Description → ℕ×ℕ
  | .mixed k => (0,min (3+k.val) (12-k.val))
  | .plain k => (2,min (4+k.val) (12-k.val))
  | .marked k rightEar => (1,if rightEar then 12-k.val else 4+k.val)

def Description.index (d : Description) : Fin 19 :=
  let (s,k):=d.chart
  let n:=if s=0 then k-3 else if s=1 then 5+(k-4) else 14+(k-4)
  ⟨n%19,Nat.mod_lt _ (by decide)⟩

theorem Description.lookup (d : Description) :
    words[d.index.val]?=some [d.chart.1,d.chart.2] := by
  cases d with
  | mixed k => revert k; native_decide
  | plain k => revert k; native_decide
  | marked k b => revert k b; native_decide

theorem Description.selected (d : Description) :
    (entry d.index).shape=d.chart.1 ∧ (entry d.index).shift=d.chart.2 := by
  have eq:=Option.some.inj ((entry_word d.index).symm.trans d.lookup)
  simpa only [Row.word,List.cons.injEq,and_true] using eq

theorem minimum_exit {ρ : ℝ} (M : StrictModel ρ) (hb : (original M).val.B=16)
    (i : Fin 19) (z : Site→Point)
    (pins : ∀ j : Fin 16,z (pin j.val)=originalPin M (Fin.cast hb.symm j)) :
    ¬Placed (entry i).shape (entry i).shift z (optimalRadius M.count) := by
  intro h
  exact impossible (entry i) (entry_checked i) z _ (by linarith only [M.above_fifth])
    (radius_bound M).le h (minimum_floor M hb z pins)

theorem placement_exit {ρ : ℝ} (M : StrictModel ρ) (hb : (original M).val.B=16)
    (d : Description) (z : Site→Point)
    (pins : ∀ j : Fin 16,z (pin j.val)=originalPin M (Fin.cast hb.symm j)) :
    ¬Placed d.chart.1 d.chart.2 z (optimalRadius M.count) := by
  have exit:=minimum_exit M hb d.index z pins
  simpa only [d.selected.1,d.selected.2] using exit

theorem pin_bound {ρ : ℝ} (M : StrictModel ρ) (i : Fin (original M).val.B) (b : Bool) :
    sqDist (originalPin M i) (originalCenter M (Classification.MinimumWeights.site (.inr (i,b))))≤(optimalRadius M.count)^2 := by
  have h : sqDist (vsmul (Q M) (originalPin M i)) (vsmul (Q M) (originalCenter M (Classification.MinimumWeights.site (.inr (i,b)))))≤1:=by
    cases b
    · exact sub_nonpos.mp (rods M (.inr (i,false)))
    · exact sub_nonpos.mp (rods M (.inr (i,true)))
  rw [sqDist_scale] at h
  have hr : 0<optimalRadius M.count:=by linarith only [M.above_fifth]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (zero_lt_one.trans (admissible M).1))).mp
  change (Q M)^2*sqDist _ _≤(Q M)^2*(optimalRadius M.count)^2
  rw [show (Q M)^2*(optimalRadius M.count)^2=1 by rw [Q,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]]
  exact h

theorem boundary_bills (z : Site→Point) (r : ℝ)
    (unit : ∀ i : Fin 16,sqNorm (z (pin i.val))=1)
    (weak : ∀ i : Fin 16,sqDist (z (pin i.val)) (z (own i.val))≤r^2 ∧
      sqDist (z (pin (i+1).val)) (z (own i.val))≤r^2) :
    ∀ a∈(pinRods.map fun p=>chargeRod p.2)++((List.range 16).map chargePin),Fits z r a:=by
  intro a mem
  rcases List.mem_append.mp mem with legs|circles
  · obtain ⟨p,hp,rfl⟩:=List.mem_map.mp legs
    obtain ⟨k,hk,hp⟩:=List.mem_flatMap.mp hp
    have kl : k<16:=List.mem_range.mp hk
    let i : Fin 16:=⟨k,kl⟩
    have ownId : node (16+k)=own i.val:=by simp [own,i,Nat.mod_eq_of_lt kl]
    have pinId : node k=pin i.val:=by simp [pin,i,Nat.mod_eq_of_lt kl]
    have seam : node ((k+1)%16)=pin (i+1).val:=by
      change node ((k+1)%16)=node (((k+1)%16)%16)
      rw [Nat.mod_mod]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · simp only [Fits,chargeRod,cost,Bool.false_eq_true,ite_false,Rat.cast_zero,Rat.cast_one]
      rw [distVec,distance,pinId,ownId]
      have h:=(weak i).1
      norm_num only [Int.cast_ofNat,mul_one,zero_add]
      linarith only [h]
    · simp only [Fits,chargeRod,cost,Bool.false_eq_true,ite_false,Rat.cast_zero,Rat.cast_one]
      rw [distVec,distance,seam,ownId]
      have h:=(weak i).2
      norm_num only [Int.cast_ofNat,mul_one,zero_add]
      linarith only [h]
  · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp circles
    let i : Fin 16:=⟨k,List.mem_range.mp hk⟩
    simp only [Fits,chargePin,cost,ite_true,Rat.cast_zero,Rat.cast_one]
    rw [diagonal,show pin k=pin i.val from rfl,unit i]
    ring

theorem extend_ring (d : Description) (z : Site→Point) (r : ℝ)
    (unit : ∀ i : Fin 16,sqNorm (z (pin i.val))=1)
    (weak : ∀ i : Fin 16,sqDist (z (pin i.val)) (z (own i.val))≤r^2 ∧
      sqDist (z (pin (i+1).val)) (z (own i.val))≤r^2)
    (localCaps : LocalPlacement d.chart.1 d.chart.2 z r) : Placed d.chart.1 d.chart.2 z r := by
  intro a mem
  change a∈(((pinRods.map fun p=>chargeRod p.2)++(localCharges d.chart.1 d.chart.2).1)++
    (List.range 16).map chargePin)++(localCharges d.chart.1 d.chart.2).2 at mem
  simp only [List.mem_append] at mem
  rcases mem with ((legs|cut)|circles)|tail
  · exact boundary_bills z r unit weak a (List.mem_append_left _ legs)
  · exact localCaps a (List.mem_append_left _ cut)
  · exact boundary_bills z r unit weak a (List.mem_append_right _ circles)
  · exact localCaps a (List.mem_append_right _ tail)

/-- Once the circle and the owner sites have their original labels, its sixteen
unit-radius anchor equations and all thirty-two weak owner legs follow from the
chosen minimizing trace. Only the local caps enter the placement contract. -/
theorem boundary_exit {ρ : ℝ} (M : StrictModel ρ) (hb : (original M).val.B=16)
    (d : Description) (z : Site→Point)
    (pins : ∀ i : Fin 16,z (pin i.val)=originalPin M (Fin.cast hb.symm i))
    (owners : ∀ i : Fin 16,z (own i.val)=originalCenter M
      ((original M).val.boundary.owner ((original M).val.boundary.next (Fin.cast hb.symm i)))) :
    ¬LocalPlacement d.chart.1 d.chart.2 z (optimalRadius M.count) := by
  intro localCaps
  apply placement_exit M hb d z pins
  refine extend_ring d z _ ?_ ?_ localCaps
  · intro i
    rw [pins,pin_unit]
  · intro i
    let j:=Fin.cast hb.symm i
    have nxt : (original M).val.boundary.next j=Fin.cast hb.symm (i+1):=by
      apply Fin.ext
      rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (original M).val.boundary,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      change (i.val+1)%(original M).val.B=(i.val+1)%16
      rw [hb]
    rw [pins,pins,owners,←nxt]
    exact ⟨pin_bound M j true,pin_bound M ((original M).val.boundary.next j) false⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end

section
namespace DiskCovering.N30.Lower.B17.Base16.Separator.SmallSide
open DiskCovering.N30.Lower.Classification Classification.ThreeEdge Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open scoped BigOperators
variable {n : ℕ} [NeZero n]

def middle (k : Fin n) : Finset (Fin n):=Finset.univ.filter fun t=>0<t.val ∧ t.val<k.val

def closedAt (k : Fin n) (S : Finset (Fin n)) : Prop:=0∉S ∧ k∉S ∧
  ∀j : Fin n,j≠0 → j≠k → j+1≠0 → j+1≠k → (j∈S ↔ j+1∈S)
instance (k : Fin n) (S : Finset (Fin n)) : Decidable (closedAt k S):=by
  unfold closedAt
  haveI : DecidablePred (fun j : Fin n => j≠0 → j≠k → j+1≠0 → j+1≠k → (j∈S ↔ j+1∈S)) := fun _ => inferInstance
  haveI : Decidable (∀ j : Fin n, j≠0 → j≠k → j+1≠0 → j+1≠k → (j∈S ↔ j+1∈S)) := Fintype.decidableForallFintype
  infer_instance

theorem short_component (sizes : n=10 ∨ n=11) (k : Fin n) (len : k=2 ∨ k=3) (S : Finset (Fin n)) (nonempty : S.Nonempty)
    (small : S.card≤2) (closed : closedAt k S) : S=middle k:=by
  let all:=(Finset.univ : Finset (Fin n)).powersetCard 1∪Finset.univ.powersetCard 2
  have check : all.checkAll (fun T=>decide (closedAt k T → T=middle k))=true:=by
    rcases sizes with rfl|rfl <;> (have hi : ‹NeZero _› = Nat.instNeZeroSucc := Subsingleton.elim _ _; subst hi; rcases len with rfl|rfl <;> native_decide)
  have pos:=Finset.card_pos.mpr nonempty
  have choice : S.card=1 ∨ S.card=2:=by omega
  have mem : S∈all:=Finset.mem_union.mpr (choice.imp
    (fun h=>Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩)
    (fun h=>Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩))
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp check S mem) closed

theorem nonconsecutive (sizes : n=10 ∨ n=11) (k : Fin n) (len : k=2 ∨ k=3) : ∀t : Fin n,({0,k}:Finset (Fin n))≠{t,t+1}:=by
  rcases sizes with rfl|rfl <;> (have hi : ‹NeZero _› = Nat.instNeZeroSucc := Subsingleton.elim _ _; subst hi; rcases len with rfl|rfl <;> decide +kernel)

end DiskCovering.N30.Lower.B17.Base16.Separator.SmallSide
end
