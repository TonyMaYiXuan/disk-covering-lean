module

public import DiskCovering.N30.Lower.B17.Base16.Geometry137
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Basic (length sqNorm)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source Energy.Graph.IntegerGram
open DiskCovering.N30.Lower.B16.Individual.Hermitian
open scoped Classical Fin.NatCast
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable {C : MinimumCell M w} {c : C.band=.six} {P f g} {F : Double.PairedTen.Six M C c P f g}
variable {rev : Bool} (K : SixPacket M F true rev)
variable (W : Ring ((original M).val) ((((original M).val).boundary.next) C.first) P.middle (if rev then 1 else 2)) {i : Fin 73}
variable (U : Window W rev (key i)) (hb : (((original M).val).B)=16) (H : RingFaces M C hb rev W (key i) U)
local notation "Z" => z M K W U hb
local notation "r" => optimalRadius M.count

theorem fixed_root (B : Wired M Z cap 37 [K.faces 0,K.faces 1,K.faces 2] [K.left.face,K.right.face])
    {v : Vec} (hv : v∈cap.roots.flatMap (fun c=>faceRods c.w c.tri)) : valuation Z (formRod v)=8*r^2:=by
  obtain ⟨q,hq,hv⟩:=List.mem_flatMap.mp hv
  obtain ⟨n,mem,rfl⟩:=List.mem_map.mp hv
  obtain ⟨_,_,E⟩:=partner B.rootRows hq
  rw [distVec,distance,E.rods n mem];norm_num

theorem seed_legs (B : Wired M Z cap 37 [K.faces 0,K.faces 1,K.faces 2] [K.left.face,K.right.face])
    {v : Vec} (hv : v∈seedRods) : valuation Z (formRod v)≤8*r^2:=by
  rcases List.mem_append.mp hv with capOrRoot|mir
  · rcases List.mem_append.mp capOrRoot with root|capRow
    · exact (fixed_root M K W U hb B root).le
    · obtain ⟨⟨q,j⟩,listed,leg⟩:=List.mem_flatMap.mp capRow
      obtain ⟨_,_,E⟩:=partner B.capRows (List.mk_add_mem_zipIdx_iff_getElem?.mpr (List.mem_zipIdx_iff_getElem?.mp listed))
      obtain ⟨n,mem,rfl⟩:=List.mem_map.mp leg
      rw [distVec,distance];push_cast;linarith only [E.rods n mem]
  · obtain ⟨q,mem,rfl⟩:=List.mem_map.mp mir
    obtain ⟨_,_,E⟩:=partner B.rootRows mem
    rw [Double.LocalLedger.image_mirror];linarith only [E.mirrored]

include H in
theorem strip_legs {v : Vec} (hv : v∈runRods (key i)) : valuation Z (formRod v)≤8*r^2:=by
  obtain ⟨j,inRun,leg⟩:=List.mem_flatMap.mp hv
  have small:=List.mem_range.mp inRun
  rcases List.mem_append.mp leg with soo|sso
  · obtain ⟨k,fee,rfl⟩:=List.mem_map.mp soo
    obtain ⟨E⟩:=H.soo j k small (List.mem_range.mp fee)
    let t:=beginOwner (key i) j+k
    let sh:=shell (key i) j
    have cost : valuation Z (formRod (aff (key i) j k))=
        8*sqDist (Z (node sh)) (other (Z (own t)) (Z (own (t+1))) (Z (pin (t+1)))):=by
      dsimp only [valuation];rw [aff,formRod,incidence_value]
      simp only [SOO,soff,own,pin,sh,DiskCovering.N30.Lower.B16.Individual.Hermitian.Incidence.cost,linear,other,sqDist,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,add_zero,Int.cast_neg,Int.cast_one]
      dsimp only [t];ring
    have h1 : ((t+1:ℕ):Fin 16)=(t:Fin 16)+1:=by simp [Nat.cast_add]
    rw [cost,shell_coord M K W U hb j small,owner_coord,owner_coord,pin_coord,h1]
    dsimp only [t]
    linarith only [E.reflected]
  · by_cases used : usesSSO (key i) j=true
    · rw [ite_eq_left used] at sso
      obtain ⟨v,corner,rfl⟩:=List.mem_map.mp sso
      have found:=H.sso j small used
      obtain ⟨ul,um,ur,_⟩:=found
      rw [distVec,distance,tip_coord M K W U hb j small]
      have modSmall : (j+1)%(key i).word.length<(key i).word.length:=Nat.mod_lt _ (by omega)
      change v∈[shell (key i) j,soff (endOwner (key i) j),shell (key i) ((j+1)%(key i).word.length)] at corner
      simp only [List.mem_cons,List.not_mem_nil,or_false] at corner
      rcases corner with rfl|rfl|rfl
      · rw [shell_coord M K W U hb j small];push_cast;linarith only [ul]
      · change (8:ℝ)*sqDist _ (Z (own (endOwner (key i) j)))≤_
        rw [owner_coord];linarith only [um]
      · rw [shell_coord M K W U hb _ modSmall];push_cast;exact mul_le_mul_of_nonneg_left ur (by norm_num)
    · simp [used] at sso

private theorem power_codes : (cap.ends++cap.radial).all (fun p=>decide (PowerAt cap p))=true:=by decide +kernel
private theorem turn_codes : (cornersOfChain cap.chain).all (fun q=>decide (TurnAt cap q))=true:=by decide +kernel

theorem radial_paid (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (L : PathMap M C rev Z cap)
    {v q : ℕ} (charge : (v,q)∈cap.ends++cap.radial ∨ (∃ k : Fin 16,v=16+k.val ∧ q=1)) :
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits Z r (wall v q):=by
  have unit : sqNorm (Z (pin 0))=1:= (original_ring M hb (origin16 M (C:=C) (rev:=rev) hb) rev 0).1
  have pay : sqNorm (Z (node v))+(q:ℝ)*r^2≤1:=by
    rcases charge with slot|⟨k,rfl,rfl⟩
    · exact power_row M hB S C L (of_decide_eq_true (List.all_eq_true.mp power_codes _ slot))
    · have idx : node (16+k.val)=own k.val:=by simp [own,Nat.mod_eq_of_lt k.isLt]
      rw [idx,owner_coord,placed]
      have norm (p : Point) : sqNorm (reflect rev p)=sqNorm p:=by cases rev <;> simp [reflect,sqNorm]
      rw [norm];norm_num only [Nat.cast_one,one_mul];exact world_wall M _
  simp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits,wall,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
  change valuation Z (diag (node v)++DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.neg (diag (pin 0)))≤8*(0+r^2*((-(q:ℚ):ℚ):ℝ))
  dsimp only [valuation];rw [value_append,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.neg,value_scale]
  change valuation Z (diag (node v))+(-1:ℤ)*valuation Z (diag (pin 0))≤8*(0+r^2*((-(q:ℚ):ℚ):ℝ))
  rw [diagonal,diagonal,unit]
  push_cast
  nlinarith only [pay]

include H in
theorem local_pay (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (hB : M.diagram.B=16) (hn : M.diagram.m=30)
    (two : C.inside=2) {a : Charge} (ha : a∈common) : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits Z r a:=by
  obtain ⟨B,L⟩:=nucleus M K W U hb hB S two
  have seed : seedFaces.Sublist (selected (key i)):=List.sublist_append_left _ _
  have firstCut : [(16,17,18)].Sublist seedFaces:=by decide +kernel
  simp only [common,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with ((((((head|owners)|powers)|equal)|bends)|positive)|ties)|tail
  · subst a;exact priced_complement M K W U hb H hn _ seed
  · obtain ⟨j,mem,rfl⟩:=List.mem_map.mp owners
    have fit:=List.mem_range.mp mem
    by_cases end' : j=0 ∨ j=3
    · rw [ite_eq_left end']
      rcases end' with rfl|rfl
      all_goals exact radial_paid M K W U hb hB S L (Or.inl (by decide +kernel))
    · rw [ite_eq_right end']
      exact radial_paid M K W U hb hB S L (Or.inr ⟨⟨j,fit⟩,rfl,rfl⟩)
  · obtain ⟨p,mem,rfl⟩:=List.mem_map.mp powers
    exact radial_paid M K W U hb hB S L (Or.inl (List.mem_append_right _ mem))
  · obtain ⟨v,inFixed,rfl⟩:=List.mem_map.mp equal
    have price : valuation Z (formRod v)=8*r^2:=by
      rcases List.mem_append.mp inFixed with rims|roots
      · obtain ⟨p,hp,rfl⟩:=List.mem_map.mp rims
        have age:=List.mem_filter.mp hp
        have inside : p∈pinRods:=List.mem_of_mem_drop age.1
        have ok : p.1∉cap.loose:=by simpa using age.2
        exact fixed_leg M K W U hb S A hB hn two p inside ok
      · exact fixed_root M K W U hb B roots
    have ref:=fixed_leg M K W U hb S A hB hn two (0,distVec 0 16) (by decide +kernel) (by decide +kernel)
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits,unitRow,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,↓reduceIte,Rat.cast_zero]
    change valuation Z (formRod v++DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.neg (formRod (distVec 0 16)))=8*(0+r^2*0)
    dsimp only [valuation];rw [value_append,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.neg,value_scale]
    change valuation Z (formRod v)+(-1:ℤ)*valuation Z (formRod (distVec 0 16))=8*(0+r^2*0)
    rw [price,ref];norm_num
  · obtain ⟨q,mem,rfl⟩:=List.mem_map.mp bends
    have fee:=turn_row M C L (of_decide_eq_true (List.all_eq_true.mp turn_codes q mem))
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
    change valuation Z (triangle q)≤8*(0+r^2*0)
    rw [show valuation Z (triangle q)=4*Double.LocalLedger.turn Z q from triangle_value Z _ _ _]
    linarith only [fee]
  · obtain ⟨q,mem,rfl⟩:=List.mem_map.mp positive
    have sign : 0≤Double.LocalLedger.turn Z q:=by
      rcases List.mem_append.mp mem with caps|roots
      · obtain ⟨n,inx⟩:=List.mem_iff_get.mp caps
        have qr : cap.faces[n.val]?=some q:=List.getElem?_eq_some_iff.mpr ⟨n.isLt,inx⟩
        have row:=partner B.capRows (List.mk_add_mem_zipIdx_iff_getElem?.mpr qr)
        exact row.choose_spec.2.positive
      · obtain ⟨rt,mem,mark⟩:=List.mem_flatMap.mp roots
        exact (partner B.rootRows mem).choose_spec.2.positive q mark
    simp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
    change valuation Z (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.neg (triangle q))≤8*(0+r^2*0)
    dsimp only [valuation];rw [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.neg,value_scale]
    change (-1:ℤ)*valuation Z (triangle q)≤8*(0+r^2*0)
    rw [show valuation Z (triangle q)=4*Double.LocalLedger.turn Z q from triangle_value Z _ _ _]
    push_cast;linarith only [sign]
  · obtain ⟨j,mem,rfl⟩:=List.mem_map.mp ties
    exact equal_tie M K W U hb S A hB hn two j mem
  · subst a;exact priced_complement M K W U hb H hn _ (firstCut.trans seed)

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end
