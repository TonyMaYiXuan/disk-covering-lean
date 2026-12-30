module

public import DiskCovering.N29.Lower.B17.K10.Twin.RegionBank
public import DiskCovering.N29.Lower.B17.K10.Twin.Moment
meta import DiskCovering.N29.Lower.B17.K10.Twin.RegionBank
meta import DiskCovering.N29.Lower.B17.K10.Twin.Moment

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Costs
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (far radial ratio scaled_injective testR)
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (cut owner_at_pose)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (holds)
open Geometry.Basic (cross dot length length_nonneg length_sq length_vsub_triangle sqDist_pos sqNorm vsub)
open Geometry.Radial (length_vsmul_nonneg sqDist_swap)
open DiskCovering.Energy.Schur.Exact.HermitianSchur Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open Geometry.Basic.OrthogonalPhase DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed
open DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame
open scoped BigOperators Classical Fin.NatCast
def storage (s:DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) := decide (s.groupCount≤10 ∧ ∀ (v:Nat×Nat),v∈s.empty→v.1<s.faces.length ∧ 22≤(s.sourceVertex v.2).val)
theorem storage_ok : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.bank.all storage=true:=by native_decide

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
variable {C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover} {t : Ticket} {x y : Fin n} {b : Bool} {s : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row}

theorem head_mem {f:DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Face} (size:f.length=3) : f.headD 0∈f:=by cases f <;> simp_all

theorem contact_rules (W : Contacts C t x y b s) :
    (∀ fee∈s.probes,fee.holds W.centers) ∧ (∀ fee∈s.vacant,fee.holds W.centers) ∧ ∀fee∈s.equidistant,fee.holds W.centers:=by
  have safe:=of_decide_eq_true (List.all_eq_true.mp rows_safe s W.active)
  have data:=of_decide_eq_true (List.all_eq_true.mp storage_ok s W.active)
  obtain ⟨legs,empty,equal⟩:=receipts W
  constructor
  · intro fee hit
    obtain ⟨⟨f,j⟩,mem,rfl⟩:=List.mem_map.mp hit
    obtain ⟨h,id⟩:=List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp mem)
    change eval W.centers (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.rods j f)≤(3:ℝ)
    exact id ▸ legs j h
  constructor
  · intro fee hit
    obtain ⟨⟨j,i⟩,mem,rfl⟩:=List.mem_map.mp hit
    obtain ⟨hj,placed⟩:=data.2 (j,i) mem
    have fmem:=List.getElem_mem (l:=s.faces) hj
    simpa only [List.getElem?_eq_getElem hj,Option.getD_some] using empty j hj _ (head_mem (safe.2 _ fmem).1) _ placed
  · intro fee hit
    obtain ⟨⟨f,j⟩,mem,mapped⟩:=List.mem_flatMap.mp hit
    obtain ⟨i,tail,rfl⟩:=List.mem_map.mp mapped
    obtain ⟨h,id⟩:=List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp mem)
    subst f
    exact equal j h _ _ (List.mem_of_mem_tail tail) (head_mem (safe.2 _ (List.getElem_mem h)).1)

theorem deep_rules (W : Contacts C t x y b s) (real : Drawn C t x y) (xy : x≠y) (M:CappedMinimum 29 n r d) :
    DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.nearRule.holds W.centers ∧ (∀ fee∈DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.perp,fee.holds W.centers) ∧ ∀fee∈s.ratioRules,fee.holds W.centers:=by
  let X:=coord b d x
  let Y:=coord b d y
  let e:=vsub Y X
  have ne : X≠Y:=by
    intro eq
    have neq:=(scaled_injective M).ne xy
    cases b <;> simp [X,Y,coord,reflected,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.injective.eq_iff] at eq <;> exact neq eq
  have pos : 0<length e:=Real.sqrt_pos.mpr (sqDist_pos ne.symm)
  have legs : length e≤2:=by simpa [e,Y,X,coord,reflected_length_sub] using real.leg
  have abs_same : |cross X Y|=|cross (scaled d x) (scaled d y)|:=by cases b <;> simp [X,Y,coord,reflected,reflect_cross]
  have near : (length X)^2+2*(testR:ℝ)/length e*|cross X Y|≤1-(testR:ℝ)^2:=by
    rw [abs_same];simpa only [X,Y,e,coord,reflected_length,reflected_length_sub] using real.pair.2.1
  have non:0≤(testR:ℝ):=by norm_num [testR,B18.Classification.Eighteen.Chord.q]
  have test_eq : (testR:ℝ)=(B18.Classification.Eighteen.Chord.q:ℝ)-(4:ℚ) := by norm_num [testR,B18.Classification.Eighteen.Chord.q]
  have scale : (testR:ℝ)≤2*(testR:ℝ)/length e:=(le_div_iff₀ pos).mpr (by nlinarith only [mul_le_mul_of_nonneg_left legs non])
  have per:=(mul_le_mul_of_nonneg_right scale (abs_nonneg (cross X Y))).trans (by linarith only [near] :
    2*(testR:ℝ)/length e*|cross X Y|≤1-(testR:ℝ)^2-(length X)^2)
  constructor
  · change eval W.centers _≤_
    simp only [DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.nearRule,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.radial,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,W.near,Rat.cast_one,one_mul,add_zero,Rat.cast_sub,Rat.cast_pow]
    rw [←test_eq]
    change sqNorm X≤1-(testR:ℝ)^2
    rw [←length_sq];nlinarith only [per,mul_nonneg non (abs_nonneg (cross X Y))]
  constructor
  · intro fee h
    obtain ⟨sign,where_,rfl⟩:=List.mem_map.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at where_
    have left:=mul_le_mul_of_nonneg_left (neg_le_abs (cross X Y)) non
    have right:=mul_le_mul_of_nonneg_left (le_abs_self (cross X Y)) non
    rcases where_ with rfl|rfl <;>
      simp only [Form.Rule.holds,Bool.false_eq_true,ite_false,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,W.near,W.far,Rat.cast_one,Rat.cast_neg,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,one_mul,add_zero] <;>
      rw [←test_eq] <;>
      change _≤1-(testR:ℝ)^2 <;> dsimp only [X,Y] at per left right <;> rw [←length_sq] <;> nlinarith only [per,left,right]
  · intro fee h
    cases mode:s.weightedRatio with
    | false=>simp [Form.Row.ratioRules,mode] at h
    | true=>
      have good:=List.all_eq_true.mp DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.verified.2 s W.active
      simp only [Form.Row.valid,Bool.and_eq_true] at good
      obtain ⟨⟨_,someRay⟩,_⟩:=good
      have has : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.bank.any (fun v=>decide (v.code=s.code))=true:=by simpa [mode] using someRay
      obtain ⟨live,mem,ticket⟩:=List.any_eq_true.mp has
      cases found:DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.bank.find? (fun v=>decide (v.code=s.code)) with
      | none=>exact (List.find?_eq_none.mp found live mem ticket).elim
      | some ray=>
        have hit:=List.mem_of_find?_eq_some found
        let pred : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Ticket → Bool := fun v => decide (v.code=s.code)
        have paid : pred ray = true := List.find?_some (p:=pred) found
        have code : ray.code=s.code := of_decide_eq_true (show decide (ray.code=s.code)=true from paid)
        obtain ⟨eq,positive,_⟩:=of_decide_eq_true (List.all_eq_true.mp DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.verified.2.1 ray hit)
        have actual : ray.bounds.contains (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ratio X e):=by rw [eq,code];exact W.ratio
        have charge:=W.gains ray hit actual
        simp only [Form.Row.ratioRules,mode,ite_true,found,Option.getD_some,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl
        · have cq:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.chord_row (X:=X) (Y:=Y) (sqDist_pos ne.symm) W.ratio
          simp only [Form.Rule.holds,Bool.false_eq_true,ite_false,Rat.cast_zero]
          convert cq using 1
          simp only [Form.Row.ratioTerms,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.ChordRow,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.row,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.centerSq,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.halfWidthSq,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,W.near,W.far,Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_pow,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,add_zero]
          dsimp [X,Y,sqNorm,sqDist,dot,cross]
          ring_nf
        · have capR:(0:ℝ)≤ray.upper:=by exact_mod_cast positive.le
          have bd:=(sq_le_sq₀ (length_nonneg _) capR).mpr charge
          rw [length_sq] at bd
          simp only [Form.Rule.holds,Bool.false_eq_true,ite_false,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,W.near,W.far,Rat.cast_pow,Rat.cast_one,one_mul,add_zero]
          rw [sqDist_swap];exact bd

theorem moment_rule (W : Contacts C t x y b s) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) :
    s.moment.holds W.centers:=by
  have h:=DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Moment.original W M cap
  have eq : eval W.centers (s.supporters.flatMap DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.radial)=∑ i∈Finset.range s.groupCount,sqNorm (W.centers (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner i)):=by
    rw [DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Regions.eval_list]
    simp only [Form.Row.supporters,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.radial,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,Rat.cast_one,one_mul,add_zero,List.map_map]
    rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    rfl
  simp only [Form.Row.moment,Form.Rule.holds,Bool.false_eq_true,ite_false,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.eval_times,eq,Rat.cast_neg,Rat.cast_one,neg_one_mul]
  exact neg_le_neg h

theorem radius_rules (W : Contacts C t x y b s) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) :
    ∀ fee∈s.radials,fee.holds W.centers:=by
  have non : 0≤(q:ℝ):=by norm_num [q]
  have qr:(q:ℝ)*r≤1:=(mul_le_mul_of_nonneg_left cap non).trans (by norm_num [q,Root.cap])
  let p:=DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Placed.pose C t
  let who:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C p
  have ow (j:DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame.S) : who j∈positiveOwners d:=by
    dsimp only [who,Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner]
    rw [owner_at_pose];exact (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have lower (j:DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame.S) : (q:ℝ)-1≤length (scaled d (who j)):=by
    rw [scaled,length_vsmul_nonneg _ _ non];exact (DiskCovering.N29.Lower.Classification.EightPrice.owner_domain_at non M qr (ow j)).1
  have inside (j:DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame.S) : (q:ℝ)-3≤length (scaled d (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.sites C t (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j))):=by
    let z:=DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.sites C t (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j)
    by_cases eq:z=who j
    · have h:=lower j;change _≤length (scaled d z);rw [eq];linarith only [h]
    have face:=real_sso C t j
    have leg:=edge_legs D M.covering cap (adjacent_of_face face (Ne.symm eq) (by simp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.verts,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame.sso,who,p]) (by simp [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.verts,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame.sso,z]))
    have tri:=length_vsub_triangle (scaled d (who j)) (scaled d z) (0,0)
    have zero (u : Point) : vsub u (0,0)=u := by simp [vsub]
    rw [zero,zero] at tri
    have lo:=lower j;change _≤length (scaled d z);linarith only [tri,leg,lo]
  intro fee h
  obtain ⟨v,inStock,rfl⟩:=List.mem_map.mp h
  have sq : ((if v.val<32 then (q-1)^2 else (q-3)^2:ℚ):ℝ)≤sqNorm (W.centers v):=by
    rcases List.mem_append.mp inStock with own|sh
    · obtain ⟨j,mem,rfl⟩:=List.mem_map.mp own
      have small:=List.mem_range.mp mem
      have top:=(of_decide_eq_true (List.all_eq_true.mp storage_ok s W.active)).1
      have id:(DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner j).val=22+j:=by dsimp [DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner];omega
      have bound: (q:ℝ)-1≤length (W.centers (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.owner j)):=by
        rw [W.site _ (by omega),point,ite_eq_left (by omega),id,show 22+j-22=j by omega,coord,reflected_length]
        exact lower _
      rw [ite_eq_left (by omega),←length_sq];push_cast
      exact (sq_le_sq₀ (by norm_num [q]) (length_nonneg _)).mpr bound
    · obtain ⟨j,mem,rfl⟩:=List.mem_map.mp sh
      let i:DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame.S:=⟨j,List.mem_range.mp mem⟩
      have localAt : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.shell j=DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame.center (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex i):=by
        change ((32+j%10:Nat):DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Vertex)=((32+j:Nat):DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Vertex)
        rw [Nat.mod_eq_of_lt (List.mem_range.mp mem)]
      have cut : ¬(DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.shell j).val<32:=by dsimp [DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.shell];have k:=Nat.mod_lt j (by decide:0<10);omega
      rw [ite_eq_right cut,localAt,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Frame.center_stored W,←length_sq,coord,reflected_length];push_cast
      exact (sq_le_sq₀ (by norm_num [q]) (length_nonneg _)).mpr (inside i)
  simp only [Form.Rule.holds,Bool.false_eq_true,ite_false,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.eval_times,DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.radial,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,Rat.cast_neg,Rat.cast_one,neg_one_mul,one_mul,add_zero]
  exact neg_le_neg sq
end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Costs
