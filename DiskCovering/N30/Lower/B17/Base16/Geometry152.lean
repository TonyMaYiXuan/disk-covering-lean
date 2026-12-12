module

public import DiskCovering.N30.Lower.B17.Base16.Geometry151
meta import DiskCovering.N30.Lower.B17.Base16.Geometry151
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.FaceStressModel Classification.MinimumStress Classification.MinimumWeights B15.PositiveCells
open DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B18.Terminal DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source Energy.Graph.IntegerGram
noncomputable section

def rigid := ((pinRods.drop 1).filter (fun p=>!cap.loose.contains p.1)).map Prod.snd++rootRods
def turns := (cornersOfChain cap.chain).map (fun t=>(⟨triangle t,0,0,false⟩:Charge))
def standard : List Charge:=
  [cut baseFaces]++(List.range 16).map (fun j=>wall (16+j) (if j=0 ∨ j=3 then 5 else 1))++
  cap.radial.map (fun p=>wall p.1 p.2)++rigid.map SixRing.Bank.unitRow++turns++
  (cap.faces++cap.roots.flatMap Double.Layout.support).map negative++[1,2,3].map SixRing.Bank.tie++[cut []]
def preliminary : List Charge:=(pinRods.map Prod.snd++seedRods).map chargeRod++(List.range 16).map chargePin++standard

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {six : C.band=.six} {P f g} {F : Double.PairedTen.Six M C six P f g}
variable {rev : Bool} (K : SixPacket M F false rev) (hb : (Classification.MinimumStress.original M).val.B=16)
local notation "array" => z M K hb
local notation "r" => optimalRadius M.count

theorem core (hB : M.diagram.B=16) (hn : M.diagram.m=30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (two : C.inside=2) (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0) : ∀c∈preliminary,Fits array r c:=by
  let origin:=SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb
  have boundary:=boundary_bills array r
    (fun j=>by simpa only [z,on_pin] using (original_ring M hb origin rev j).1)
    (fun j=>by
      simpa only [z,on_pin,on_owner] using And.intro
        (original_ring M hb origin rev j).2.1 (original_ring M hb origin rev j).2.2.1)
  obtain ⟨B,L⟩:=nucleus M K hb hB S two
  have card : (labels M K).toFinset.card=5:=(congrArg Finset.card (label_set M K)).trans (Double.PairedTen.five_eq M F fill hb)
  have head:=(residual M K hb hn baseFaces (labels M K) card card (base_value M K hb B)).1
  have whole:=(residual M K hb hn [] [] (by simp) (by simp) rfl).1
  have ref : valuation array reference=8*r^2:=rim_legs M K hb S A hB hn two (distVec 0 16) (by decide +kernel)
  have loaded (t : Fin 16) :=SixRing.Bank.circle_legs M (C:=C) (rev:=rev) hb array (pin_coord M K hb)
    (owner_coord M K hb) (S:=S) A hB hn two t
  intro c hc
  rcases List.mem_append.mp hc with earlier|localRows
  · rcases List.mem_append.mp earlier with rods|pins
    · obtain ⟨v,mem,rfl⟩:=List.mem_map.mp rods
      rcases List.mem_append.mp mem with pub|seed
      · obtain ⟨p,hp,rfl⟩:=List.mem_map.mp pub
        exact boundary _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
      · simp only [Fits,chargeRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one]
        simpa using seed_paid M K hb B seed
    · exact boundary c (List.mem_append_right _ pins)
  simp only [standard,turns,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at localRows
  rcases localRows with h|own|powers|fix|bends|pos|ties|h
  · subst c;exact head
  · obtain ⟨j,mem,rfl⟩:=List.mem_map.mp own
    by_cases ends : j=0 ∨ j=3
    · rcases ends with rfl|rfl
      all_goals exact power_paid M K hb hB S L _ _ (Or.inl (by decide +kernel))
    · rw [ite_eq_right ends]
      exact power_paid M K hb hB S L _ _ (Or.inr ⟨⟨j,List.mem_range.mp mem⟩,rfl,rfl⟩)
  · obtain ⟨q,h,rfl⟩:=List.mem_map.mp powers
    exact power_paid M K hb hB S L _ _ (Or.inl (List.mem_append_right _ h))
  · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp fix
    have frozen : valuation array (formRod v)=8*r^2:=by
      rcases List.mem_append.mp hv with rim|root
      · obtain ⟨p,hp,rfl⟩:=List.mem_map.mp rim
        have row:=List.mem_filter.mp hp
        obtain ⟨t,_,hit⟩:=List.any_eq_true.mp (List.all_eq_true.mp SixRing.Bank.pin_cases p (List.mem_of_mem_drop row.1))
        obtain ⟨idx,dir⟩:=of_decide_eq_true hit
        have clear : t.val∉cap.loose:=idx ▸ (show p.1∉cap.loose by simpa using row.2)
        rcases dir with l|rr
        · rw [l,(loaded t).1];exact (loaded t).2 clear
        · rw [rr];exact (loaded t).2 clear
      · exact roots_fixed M K hb B root
    simp only [Fits,SixRing.Bank.unitRow,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,↓reduceIte,Rat.cast_zero]
    dsimp only [valuation]
    rw [value_append,neg,value_scale]
    change valuation array (formRod v)+(-1:ℤ)*valuation array reference=_
    rw [frozen,ref];norm_num
  · obtain ⟨v,mem,rfl⟩:=List.mem_map.mp bends
    simp only [Fits,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
    simpa using clockwise M K hb L mem
  · obtain ⟨v,mem,rfl⟩:=List.mem_map.mp pos
    have sign : 0≤Double.LocalLedger.turn array v:=by
      rcases List.mem_append.mp mem with caps|roots
      · exact signs M K hb B (Or.inl (List.mem_append_left _ caps))
      · exact signs M K hb B (Or.inr roots)
    simp only [Fits,negative,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
    dsimp only [valuation]
    rw [neg,value_scale]
    change (-1:ℤ)*valuation array (triangle v)≤_
    rw [show valuation array (triangle v)=4*Double.LocalLedger.turn array v from triangle_value array _ _ _]
    push_cast;linarith only [sign]
  · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp ties
    have small : j=1 ∨ j=2 ∨ j=3:=by simpa using hj
    have equal : valuation array (formRod (distVec j (16+(j-1))))=valuation array (formRod (distVec j (16+j))):=by
      rcases small with rfl|rfl|rfl <;> first | exact (loaded 1).1 | exact (loaded 2).1 | exact (loaded 3).1
    simp only [Fits,SixRing.Bank.tie,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,↓reduceIte,Rat.cast_zero]
    dsimp only [valuation]
    rw [value_append,neg,value_scale]
    change valuation array (formRod (distVec j (16+(j-1))))+(-1:ℤ)*valuation array (formRod (distVec j (16+j)))=_
    rw [equal];norm_num
  · subst c;exact whole

def low (v : Fin 192) : Prop := v.val%96<40
instance (v : Fin 192) : Decidable (low v) := inferInstanceAs (Decidable (v.val%96<40))
def confined (q : QForm) : Bool:=q.all (fun e=>decide (low e.1.1 ∧ low e.1.2))

private theorem core_labels : preliminary.all (fun c=>confined c.form)=true:=by native_decide

theorem transport {a b : Site→Point} (same : ∀i : Site,i.val<40 → a i=b i) {q : QForm} (known : confined q=true) :
    valuation a q=valuation b q:=by
  have coord (j : Fin 192) (h : low j) : Energy.Graph.Physical.coords a j=Energy.Graph.Physical.coords b j:=by
    refine Fin.addCases (n:=96) (m:=96) (motive:=fun j=>low j → Energy.Graph.Physical.coords a j=Energy.Graph.Physical.coords b j) ?_ ?_ j h
    · intro u hu
      have small : u.val<40:=by simpa only [low,Fin.val_castAdd,Nat.mod_eq_of_lt u.isLt] using hu
      simpa only [Energy.Graph.Physical.coords,Fin.addCases_left] using congrArg Prod.fst (same u small)
    · intro u hu
      have small : u.val<40:=by simpa only [low,Fin.val_natAdd,Nat.add_mod_left,Nat.mod_eq_of_lt u.isLt] using hu
      simpa only [Energy.Graph.Physical.coords,Fin.addCases_right] using congrArg Prod.snd (same u small)
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  obtain ⟨l,hr⟩:=of_decide_eq_true (List.all_eq_true.mp known e he)
  rw [coord _ l,coord _ hr]

theorem any_tail (hB : M.diagram.B=16) (hn : M.diagram.m=30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (two : C.inside=2) (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0) (b : Site→Point)
    (agree : ∀i : Site,i.val<40 → b i=array i) : ∀c∈preliminary,Fits b r c:=by
  intro c hc
  have eq:=transport agree (List.all_eq_true.mp core_labels c hc)
  have paid:=core M K hb hB hn S A two fill c hc
  unfold Fits at paid ⊢
  rw [eq];exact paid

def CoreReadings (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (six : C.band=.six),C.inside=2 →
  ∃ B f g, ∃ (F : Double.PairedTen.Six M C six B f g) (hb : (Classification.MinimumStress.original M).val.B=16),DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val B 0 ∧
    ∀rev : Bool,∃K : SixPacket M F false rev,∀b : Site→Point,(∀i : Site,i.val<40 → b i=z M K hb i) →
      ∀c∈preliminary,Fits b (optimalRadius M.count) c

theorem installed (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    CoreReadings M w:=by
  intro C six two
  obtain ⟨B,f,g,F,fill,_⟩:=SixRing.Bank.only_plain M hn hB S A C six two
  have hb : (Classification.MinimumStress.original M).val.B=16:=M.trace_initial.symm ▸ hB
  refine ⟨B,f,g,F,hb,fill,?_⟩
  intro rev
  obtain ⟨K⟩:=six_packet M hb F two false rev fill
  exact ⟨K,any_tail M K hb hB hn S A two fill⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.ShortSeparator Classification.ShortCaps Classification.BoundaryFacePrices
open Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel B15.PositiveCells
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink B15.PositiveCells.ShellFan
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price
open scoped BigOperators Fin.NatCast Fin.CommRing
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "r" => optimalRadius M.count
variable (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P full)
local notation "s" => DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z

def firstAnchor := (finRotate (((original M).val).B)).symm (switch M s)
def origin (hb : (((original M).val).B)=16) (rev : Bool) : Fin 16 := (firstAnchor M P full Z).cast hb+(if rev then 3 else 0)

theorem seam : s=(M.trace_initial ▸ (((original M).val).boundary.next) (firstAnchor M P full Z)) := by
  have next : (((original M).val).boundary.next) (firstAnchor M P full Z)=switch M s := by
    rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (((original M).val).boundary)];exact Equiv.apply_symm_apply _ _
  rw [next]
  exact (DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.recover M.trace_initial.symm s).symm

def interior (i : Fin P.size) (rev : Bool) (x : Site) : Point :=
  if x.val=32 then originalWitness M (originalFace M (atom M P full Z.root Z.seam))
  else if x.val=33 then originalCenter M (originalSite M (P.vertex Z.root))
  else tail M P i rev x

def chart (hb : (((original M).val).B)=16) (i : Fin P.size) (rev : Bool) :=
  circleChart M hb (origin M P full Z hb rev) rev (interior M P full Z i rev)

theorem bankTail (hb : (((original M).val).B)=16) (i : Fin P.size) (rev : Bool) (v : Site) (high : 35≤v.val) :
    chart M P full Z hb i rev v=reflect rev (tail M P i rev v) := by
  simp [chart,circleChart,interior,show ¬v.val<16 by omega,show ¬v.val<32 by omega,
    show v.val≠32 by omega,show v.val≠33 by omega]

private theorem addrs (hb : (((original M).val).B)=16) (j : ℕ) :
    originalSite M (O D (path D s j))=(((original M).val).boundary.owner) (idx M hb ((firstAnchor M P full Z).cast hb) false (j+1:ℕ)) ∧
    switch M (path D s j)=idx M hb ((firstAnchor M P full Z).cast hb) false (j+1:ℕ) := by
  have e:=DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.address M.trace_initial.symm s j
  have next : switch M s=(((original M).val).boundary.next) (firstAnchor M P full Z) := by
    rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate (((original M).val).boundary)];exact (Equiv.apply_symm_apply _ _).symm
  change originalSite M (O D (path D s j))=(((original M).val).boundary.owner) (path (original M).val (switch M s) j) ∧
    switch M (path D s j)=path (original M).val (switch M s) j at e
  simpa [next,DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.afterFirst M hb] using e

theorem headOwner (hb : (((original M).val).B)=16) (i : Fin P.size) (rev : Bool) (j : Fin 3) :
    chart M P full Z hb i rev (own j.val)=ownerPoint M rev (path D s (if rev then 2-j.val else j.val)) := by
  let a:=(firstAnchor M P full Z).cast hb
  let y:=interior M P full Z i rev
  let p : Fin 16:=(j.val:Fin 16)
  have addr : own j.val=own p.val:=by dsimp only [p];simp only [own,Fin.val_natCast,Nat.mod_mod]
  rw [chart,addr,owner_at,ownerPoint,(addrs M P full Z hb _).1]
  cases rev
  · simp [origin,p,placed]
  · have diff : a+3-p=a+((2-j.val+1:ℕ):Fin 16) := by
      have h:=j.isLt
      simp only [p,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : j.val≤2),Nat.cast_ofNat]
      ring
    change placed M true ((((original M).val).boundary.owner) (Fin.cast hb.symm (a+3-p)))=placed M true ((((original M).val).boundary.owner) (Fin.cast hb.symm _))
    rw [diff]
    simp only [ite_true,LongCells.Double.order,Equiv.coe_fn_mk]
    rfl

theorem headPin (hb : (((original M).val).B)=16) (i : Fin P.size) (rev : Bool) (j : Fin 2) :
    chart M P full Z hb i rev (pin (j.val+1))=pinPoint M rev (path D s (if rev then 1-j.val else j.val)) := by
  let a:=(firstAnchor M P full Z).cast hb
  let p : Fin 16:=((j.val+1:ℕ):Fin 16)
  have addr : pin (j.val+1)=pin p.val:=by dsimp only [p];simp only [pin,Fin.val_natCast,Nat.mod_mod]
  rw [chart,addr,on_pin,pinPoint,(addrs M P full Z hb _).2]
  cases rev
  · simp [origin,p,physicalPin]
  · have diff : a+3-p=a+((1-j.val+1:ℕ):Fin 16) := by
      have h:=j.isLt
      simp only [p,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : j.val≤1)]
      ring
    change reflect true (originalPin M (Fin.cast hb.symm (a+3-p)))=reflect true (originalPin M (Fin.cast hb.symm _))
    rw [diff]
    simp only [ite_true,LongCells.Double.order,Equiv.coe_fn_mk]
    rfl

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple
end
