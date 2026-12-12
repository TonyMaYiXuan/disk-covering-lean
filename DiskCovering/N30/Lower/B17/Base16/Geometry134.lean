module

public import DiskCovering.N30.Lower.B17.Base16.Geometry133
meta import DiskCovering.N30.Lower.B17.Base16.Geometry133
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Energy.Graph.IntegerGram
open Classification.ShortSeparator (path)
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ} (C : MinimumCell M w)
variable (eight : C.band=.eight) (K : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.Original M C eight) (hb : (original M).val.B=16)
variable (y : Fin (original M).val.m) {p : Shape} (F : Faces (original M).val (rawCut M C eight K) y p)

def coords (v : Site) : Point:=
  let cap:=packet (C.inside+1) p
  if v.val<40 then DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K hb v
  else if v.val=40 then originalCenter M y
  else if h : v.val-41<cap.length then
    originalWitness M (F.original ⟨cap[v.val-41],List.getElem_mem h⟩) else (0,0)

theorem near (v : Site) (hv : v.val<40) : coords M C eight K hb y F v=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K hb v:=ite_eq_left hv

theorem mask_coord {i : Vertex} (h : i∈live (C.inside+1)) (_width : C.inside=3 ∨ C.inside=4) :
    coords M C eight K hb y F (node (port i))=originalCenter M (label (original M).val (rawCut M C eight K) y i):=by
  let D:=(original M).val
  rcases inner_slots i with small|rfl|rfl|rfl
  · let t:Fin 16:=⟨i.val,by omega⟩
    have stem : node (port i)=own t.val:=by simp [port,small,own,t,Nat.mod_eq_of_lt (by omega : i.val<16)]
    have low : (own t.val).val<40:=by
      change (16+i.val%16)%96<40
      omega
    rw [stem,near M C eight K hb y F _ low,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.owner_position]
    apply congrArg (originalCenter M)
    change DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.O M C i.val=(if i.val<6 then _ else _)
    rw [ite_eq_left small]
    apply congrArg D.boundary.owner
    change ((finRotate D.B)^[i.val+1]) C.first=((finRotate D.B)^[i.val]) (D.boundary.next C.first)
    rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary,Function.iterate_add_apply]
    rfl
  · rfl
  · rfl
  · rfl

theorem witness_coord (width : C.inside=3 ∨ C.inside=4) (hp : p∈shapes (C.inside+1))
    {j : ℕ} {t : Triple} (h : (packet (C.inside+1) p)[j]?=some t) :
    coords M C eight K hb y F (node (41+j))=originalWitness M (F.original ⟨t,List.mem_of_getElem? h⟩):=by
  have size : C.inside+1=4 ∨ C.inside+1=5:=by omega
  have card:=(packet_ok size p hp).1
  obtain ⟨ij,eq⟩:=List.getElem?_eq_some_iff.mp h
  have v : (node (41+j)).val=41+j:=Nat.mod_eq_of_lt (by omega : 41+j<96)
  simp only [coords,v,show ¬41+j<40 by omega,show 41+j≠40 by omega,ite_false,
    Nat.add_sub_cancel_left, dite_eq_left ij]
  exact congrArg (fun u=>originalWitness M (F.original u)) (Subtype.ext eq)

theorem cap_fees (width : C.inside=3 ∨ C.inside=4) (hp : p∈shapes (C.inside+1)) :
    ∀c∈capRods (C.inside+1) p,Fits (coords M C eight K hb y F) (optimalRadius M.count) c:=by
  let k:=C.inside+1
  have size : k=4 ∨ k=5:=by dsimp [k];omega
  intro c hc
  obtain ⟨⟨t,j⟩,jmem,hc⟩:=List.mem_flatMap.mp hc
  have named:=(List.mk_mem_zipIdx_iff_getElem?).mp jmem
  have mt:=List.mem_of_getElem? named
  obtain ⟨a,b,c,_,_,_⟩:=(packet_ok size p hp).2 t mt
  let f:=F.original ⟨t,mt⟩
  have labels:=F.marks ⟨t,mt⟩
  obtain ⟨v,mv,rfl⟩:=List.mem_map.mp hc
  obtain ⟨u,mu,rfl⟩:=List.mem_map.mp mv
  simp only [Fits,chargeRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one]
  change valuation _ (formRod (distVec (41+j) u))≤8*(0+(optimalRadius M.count)^2*1)
  rw [distVec,distance,witness_coord M C eight K hb y F width hp named]
  norm_num only [Int.cast_ofNat,zero_add,mul_one]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤8)
  change u∈[port t.1,port t.2.1,port t.2.2] at mu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mu
  rcases mu with rfl|rfl|rfl
  · rw [mask_coord M C eight K hb y F a width];exact physical_face_rod M f ⟨_,by rw [labels];exact Finset.mem_insert_self _ _⟩
  · rw [mask_coord M C eight K hb y F b width];exact physical_face_rod M f ⟨_,by rw [labels];exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  · rw [mask_coord M C eight K hb y F c width];exact physical_face_rod M f ⟨_,by rw [labels];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

def smallTerms (s : QForm) := s.all (fun t=>decide ((axis t.1.1).val<40 ∧ (axis t.1.2).val<40))
theorem original_terms (k : ℕ) (size : k=4 ∨ k=5) (mode : ℕ) :
    (basePrices k mode).all (fun c=>smallTerms c.form)=true:=by
  have canonical : ∀ k : Fin 2,∀ e : Fin 2,(basePrices (4+k.val) e.val).all (fun c=>smallTerms c.form)=true:=by native_decide
  have h01 : (basePrices 4 1).all (fun c=>smallTerms c.form)=true:=canonical 0 1
  have h11 : (basePrices 5 1).all (fun c=>smallTerms c.form)=true:=canonical 1 1
  rcases size with rfl|rfl <;> by_cases zero : mode=0
  · exact zero.symm ▸ canonical 0 0
  · simpa only [basePrices,ite_eq_right zero,show (1:ℕ)≠0 by decide,ite_false] using h01
  · exact zero.symm ▸ canonical 1 0
  · simpa only [basePrices,ite_eq_right zero,show (1:ℕ)≠0 by decide,ite_false] using h11

theorem on_base (width : C.inside=3 ∨ C.inside=4) {mode : ℕ} {b : Charge} (mem : b∈basePrices (C.inside+1) mode) :
    Fits (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K hb) (optimalRadius M.count) b → Fits (coords M C eight K hb y F) (optimalRadius M.count) b:=by
  have small:=List.all_eq_true.mp (original_terms _ (by omega) mode) b mem
  unfold Fits
  rw [agree_below _ _ b.form (near M C eight K hb y F) small]
  exact id

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Classical Fin.NatCast Fin.CommRing
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable {C : MinimumCell M w} {c : C.band=.six} {P f g} {F : Double.PairedTen.Six M C c P f g}
variable {rev : Bool} (K : SixPacket M F true rev)
variable (W : Ring ((original M).val) ((((original M).val).boundary.next) C.first) P.middle (if rev then 1 else 2)) {row : Fin 73}
variable (U : Window W rev (key row)) (hb : (((original M).val).B)=16)

def origin16 := origin M hb C.first (.marked 0 rev)
def background (v : Site) : Point:=
  if v.val<40 then Double.Source.interior M (sixChunk M K) ⟨[],[]⟩ v
  else if v.val<52 then originalCenter M (W.shell (shellNumber W rev U (v.val-40)))
  else originalWitness M (faceFor W rev U (v.val-52))
def z := circleChart M hb (origin16 M (C:=C) (rev:=rev) hb) rev (background M K W U)

theorem pin_label (i : Fin 16) : idx M hb (origin16 M (C:=C) (rev:=rev) hb) rev i=
    pinIndex (a:=((original M).val).boundary.next C.first) rev hb i:=by
  let start:=((original M).val).boundary.next C.first
  apply (finCongr hb).injective
  have step : Fin.cast hb start=Fin.cast hb C.first+1:=by
    rw [←show afterPin M C.first 1=start from after_step M C.first 0]
    simpa using pin_phase M hb C.first 1
  change Fin.cast hb (idx M hb (origin M hb C.first (.marked 0 rev)) (Description.marked 0 rev).reversed i)=
    Fin.cast hb (pinIndex (a:=start) rev hb i)
  rw [chart_phase];dsimp only [pinIndex];rw [Fin.cast_cast,Fin.cast_eq_self]
  dsimp only [start] at step;rw [step]
  cases rev <;> dsimp [Double.Description.address,Double.Description.reversed,Double.Description.width] <;> ring

theorem pin_coord (j : ℕ) : z M K W U hb (pin j)=outerPin M C hb rev (j:Fin 16):=by
  have slot : pin j=pin ((j:Fin 16)).val:=by change node (j%16)=node ((j%16)%16);rw [Nat.mod_mod]
  rw [slot,z,on_pin,physicalPin,pin_label];rfl

theorem owner_coord (j : ℕ) : z M K W U hb (own j)=placed M rev (outerSite M C hb rev (j:Fin 16)):=by
  let start:=((original M).val).boundary.next C.first
  let i:Fin 16:=j
  have slot : own j=own i.val:=by change node (16+j%16)=node (16+(j%16)%16);rw [Nat.mod_mod]
  rw [slot,z,owner_at]
  apply congrArg (fun k=>reflect rev (originalCenter M ((((original M).val).boundary.owner) k)))
  change (if rev then idx M hb _ rev i else idx M hb _ rev (i+1))=ownerIndex (a:=start) rev hb i
  rw [pin_label,pin_label]
  cases rev
  · change Fin.cast hb.symm (Fin.cast hb start+(i+1)-1)=Fin.cast hb.symm (Fin.cast hb start+i)
    congr 1;abel
  · rfl

theorem low_slot {j : ℕ} (room : j<40) :
    z M K W U hb (node j)=circleChart M hb (origin16 M (C:=C) (rev:=rev) hb) rev
      (Double.Source.interior M (sixChunk M K) ⟨[],[]⟩) (node j):=by
  have inside : (node j).val<40:=by change j%96<40;rw [Nat.mod_eq_of_lt (by omega)];exact room
  simp only [z,circleChart,background,ite_eq_left inside]

theorem root_read :
    Slots M (z M K W U hb) rev 32 (sixChunk M K).slots ∧ Tips M (z M K W U hb) rev 37 (sixChunk M K).caps:=by
  let c:=sixChunk M K
  let e : Chunk M:=⟨[],[]⟩
  let a:=origin16 M (C:=C) (rev:=rev) hb
  have sz : 32+(book M c e).length≤96:=by change 32+8≤96;decide
  have marks:=first_slots M hb a rev c e sz
  have tips:=all_tips M hb a rev c e sz
  constructor <;> intro j u h
  · obtain ⟨small,_⟩:=List.getElem?_eq_some_iff.mp h
    have live : j<5:=small
    rw [low_slot M K W U hb (by omega)]
    exact marks j u h
  · obtain ⟨small,_⟩:=List.getElem?_eq_some_iff.mp h
    have live : j<3:=small
    rw [low_slot M K W U hb (by omega)]
    exact tips j u (by change (c.caps++[])[j]?=some u;simpa using h)

theorem shell_coord (i : ℕ) (hi : i<(key row).word.length) :
    z M K W U hb (node (shell (key row) i))=placed M rev (W.shell (shellNumber W rev U i)):=by
  have root:=root_read M K W U hb
  have pair:=root_slots M K W
  by_cases mid : i=marker (key row)
  · subst i
    rw [shell,ite_eq_left rfl,shell_center,W.at_mark]
    exact root.1 0 _ rfl
  by_cases pred : i+1=marker (key row)
  · rw [shell,ite_eq_right mid,ite_eq_left pred,before_shell W rev U pred,←pair.2.2.1]
    exact root.1 3 _ rfl
  by_cases succ : i=marker (key row)+1
  · rw [shell,ite_eq_right mid,ite_eq_right pred,ite_eq_left succ,after_shell W rev U succ,←pair.2.2.2]
    exact root.1 4 _ rfl
  have tags:=(of_decide_eq_true (Bool.and_eq_true_iff.mp U.map_index).1).1
  have size : W.K=U.pre.length+U.core.length+U.post.length:=by simpa [runWord,Nat.add_assoc] using congrArg List.length U.split
  have width:=W.size
  have val : (node (40+i)).val=40+i:=Nat.mod_eq_of_lt (by omega)
  simp only [shell,ite_eq_right mid,ite_eq_right pred,ite_eq_right succ,z,circleChart,background,val]
  rw [dite_eq_right (by omega),dite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    show 40+i-40=i by omega]
  rfl

theorem tip_coord (j : ℕ) (small : j<(key row).word.length) :
    z M K W U hb (node (52+j))=Coordinates M C rev W U j:=by
  have tags:=(of_decide_eq_true (Bool.and_eq_true_iff.mp U.map_index).1).1
  have size : W.K=U.pre.length+U.core.length+U.post.length:=by simpa [runWord,Nat.add_assoc] using congrArg List.length U.split
  have width:=W.size
  have val : (node (52+j)).val=52+j:=Nat.mod_eq_of_lt (by omega)
  simp only [z,circleChart,background,val]
  rw [dite_eq_right (by omega),dite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    show 52+j-52=j by omega]
  rfl

theorem nucleus (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (two : C.inside=2) :
    Wired M (z M K W U hb) cap 37 [K.faces 0,K.faces 1,K.faces 2] [K.left.face,K.right.face] ∧
    PathMap M C rev (z M K W U hb) cap:=by
  let chart:=Description.marked 0 rev
  have reading:=original_reading M hb C.first (afterPin M C.first chart.actualShift) chart rfl
  have ring:= (whole_rims M hb reading (background M K W U)).1
  have slots:=root_read M K W U hb
  have mo (j : Fin 4) : z M K W U hb (node (16+0+j.val))=placed M rev
      (sixSite (original M).val P rev ⟨j.val,by omega⟩):=by
    have name:=six_site M P rev j
    have e:=ring.owners j.val j.isLt
    have v : node (16+0+j.val)=own (0+j.val):=by simp [own,Nat.mod_eq_of_lt (by have :=j.isLt;omega : j.val<16)]
    rw [v,name];exact e
  exact ⟨six_wired M K _ 0 32 37 mo slots.1 slots.2,six_path M hB S two K 0 32 (by decide) ring slots.1⟩

structure Placement where
  points : Site→Point
  pins : ∀j : ℕ,points (pin j)=outerPin M C hb rev (j:Fin 16)
  owners : ∀j : ℕ,points (own j)=placed M rev (outerSite M C hb rev (j:Fin 16))
  shells : ∀j : ℕ,j<(key row).word.length →
    points (node (shell (key row) j))=placed M rev (W.shell (shellNumber W rev U j))
  tips : ∀ j : ℕ,j<(key row).word.length → points (node (52+j))=Coordinates M C rev W U j
  wired : Wired M points cap 37 [K.faces 0,K.faces 1,K.faces 2] [K.left.face,K.right.face]
  chain : PathMap M C rev points cap

theorem placement (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (two : C.inside=2) :
    Nonempty (Placement M K W U hb):=by
  obtain ⟨actual,chain⟩:=nucleus M K W U hb hB S two
  exact ⟨⟨z M K W U hb,pin_coord M K W U hb,owner_coord M K W U hb,
    shell_coord M K W U hb,tip_coord M K W U hb,actual,chain⟩⟩

def Charted (w : Leg (original M).val→ℝ) : Prop:=∀ (C : MinimumCell M w) (six : C.band=.six),C.inside=2 →
  ∃ B f g, ∃ (F : Double.PairedTen.Six M C six B f g),DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val B 0 ∨
    ∃ (rev : Bool) (W : Ring (original M).val ((((original M).val).boundary.next) C.first) B.middle (if rev then 1 else 2))
      (K : SixPacket M F true rev) (i : Fin 73) (U : Window W rev (key i)) (hb : (((original M).val).B)=16),
      Fits (runWord W rev) (key i) ∧ Impossible i ∧ RingFaces M C hb rev W (key i) U ∧
        Nonempty (Placement M K W U hb)

theorem placed_cap (hn : M.diagram.m=30) (hB : M.diagram.B=16) (hN : M.count≤30) :
    ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ Charted M w:=by
  obtain ⟨w,S,shape,faces⟩:=all_faces M hB hn hN
  refine ⟨w,S,?_⟩
  intro Q six two
  obtain ⟨B,f,g,F,L⟩:=shape Q six two
  refine ⟨B,f,g,F,?_⟩
  rcases L with plain|⟨r,R,K,i,fit,blocked,_,_,_,_,size,_,_,_,U,_⟩
  · exact Or.inl plain
  · exact Or.inr ⟨r,R,K,i,U,size,fit,blocked,faces Q two size r _ _ R (by cases r <;> simp) _ U,
      placement M K R U size hB S two⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end
