module

public import DiskCovering.N30.Lower.B17.Base16.Geometry134
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.N30.Lower.B16.LongCells.Eight (left right)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Energy.Graph.IntegerGram DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable (C : MinimumCell M w) (eight : C.band=.eight) (K : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.Original M C eight)
variable (count : (original M).val.B=16) {s : ℕ} (size : C.inside=s) (bound : s≤4)

include size bound in
theorem path_power (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (j : Fin 9) (p : ℕ)
    (eq : p=j.val*(8-j.val)) :
    Fits (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count) (optimalRadius M.count) (lowerPower (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.orderSites s j,p)):=by
  let ix:=j.cast (congrArg (·+1) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.size M C eight))
  have n:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.size M C eight
  have h:=world_power M hb S C ix
  have rate : p=ix.val*(2*C.pairs-ix.val):=by change p=j.val*(2*C.pairs-j.val);rw [←n];exact eq
  have rp : (p:ℝ)=(ix.val:ℝ)*((2*C.pairs-ix.val:ℕ):ℝ):=by exact_mod_cast rate
  let z:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count
  simp only [Fits,lowerPower,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
  change valuation z (diag (node (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.orderSites s j))++neg (diag (pin 0)))≤8*(0+(optimalRadius M.count)^2*(-(p:ℚ):ℚ))
  change sqNorm (world M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.point M C eight j))+(ix.val:ℝ)*((2*C.pairs-ix.val:ℕ):ℝ)*(optimalRadius M.count)^2≤1 at h
  rw [←rp] at h
  dsimp only [valuation];rw [value_append,neg,value_scale]
  change valuation z (diag (node (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.orderSites s j)))+(-1:ℤ)*valuation z (diag (pin 0))≤8*(0+(optimalRadius M.count)^2*(-(p:ℚ):ℚ))
  dsimp only [z]
  rw [diagonal,diagonal,show DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count (pin 0)=_ from DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.pin_position M C eight K count 0,
    pin_unit,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.walked M C eight K count s size bound]
  norm_num only [Int.cast_neg,Int.cast_one,Rat.cast_neg,Rat.cast_natCast]
  linarith only [h]

include size bound in
theorem path_turn (i j k : Fin 9) (ij : i.val+1=j.val) (jk : j.val+1=k.val) :
    Fits (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count) (optimalRadius M.count)
      (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.turn (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.orderSites s i,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.orderSites s j,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.orderSites s k)):=by
  let ix (a : Fin 9):=a.cast (congrArg (·+1) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.size M C eight))
  have h:=consecutive M C (a:=ix i) (b:=ix j) (c:=ix k) ij jk
  simp only [Fits,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.turn,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
  change valuation _ (triangle _ )≤8*(0+(optimalRadius M.count)^2*0)
  rw [triangle_value,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.walked M C eight K count s size bound,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.walked M C eight K count s size bound,
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.walked M C eight K count s size bound]
  change orient (world M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.point M C eight i)) (world M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.point M C eight j))
    (world M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.point M C eight k))≤0 at h
  linarith only [h]

include size bound in
theorem kernel_support (j : Fin 3) (t : Tri) (mem : t∈Double.Layout.support ⟨34+j.val,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.rootTri s j,0⟩) :
    Fits (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count) (optimalRadius M.count) ⟨neg (triangle t),0,0,false⟩:=by
  let D:=(original M).val
  let z:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count
  let f:=K.face j
  let a:=K.site j.castSucc
  let b:=K.site j.succ
  let c:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.rootTip M C eight K j
  have facts:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.root_marks M C eight K j
  have t0:=(K.kernel j).edge
  have more:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover f)
    t0 (positiveTriangle_vertices f ▸ facts.1) facts.2.2.2.2.2.symm facts.2.2.2.2.1.symm
  have world:=world_kernel M (K.kernel j)
  have l (v u : Fin D.m) (h : (v,u)∈directedEdges (positiveTriangle f)) :
      0≤orient (originalCenter M v) (originalCenter M u) (originalWitness M f):=world.center ▸ world.supports h
  simp only [Fits,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
  change valuation z (neg (triangle t))≤8*(0+(optimalRadius M.count)^2*0)
  dsimp only [valuation];rw [neg,value_scale,Int.cast_neg,Int.cast_one]
  change -1*valuation z (triangle t)≤8*(0+(optimalRadius M.count)^2*0)
  rw [triangle_value]
  have left:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.center M C eight K count s size bound j.castSucc
  have right:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.center M C eight K count s size bound j.succ
  have third:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.third M C eight K count j
  have wit:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.witness M C eight K count j
  simp only [Double.Layout.support,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.rootTri,List.mem_cons,List.not_mem_nil,or_false] at mem
  dsimp only [z]
  rcases mem with rfl|rfl|rfl
  · change -1*(4*orient (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count _) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count _) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count _))≤_
    rw [left,right,wit];linarith only [l _ _ t0]
  · change -1*(4*orient (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count _) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count _) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count _))≤_
    rw [right,third,wit];linarith only [l _ _ more.1]
  · change -1*(4*orient (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count _) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count _) (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count _))≤_
    rw [third,left,wit];linarith only [l _ _ more.2]

include size bound in
theorem extra_paid (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) :
    ∀ b∈extra s,Fits (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count) (optimalRadius M.count) b:=by
  intro b member
  rcases List.mem_append.mp member with first|kernel
  · rcases List.mem_append.mp first with powers|turns
    · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp powers
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl
      · exact path_power M C eight K count size bound hb S 3 15 rfl
      · exact path_power M C eight K count size bound hb S 5 15 rfl
      · exact path_power M C eight K count size bound hb S 2 12 rfl
      · exact path_power M C eight K count size bound hb S 4 16 rfl
      · exact path_power M C eight K count size bound hb S 6 12 rfl
    · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp turns
      apply path_turn M C eight K count size bound
      all_goals have lim:=i.isLt;simp only [Fin.coe_natCast_eq_mod];omega
  · obtain ⟨u,hu,m⟩:=List.mem_flatMap.mp kernel
    rw [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.roots_eq] at hu
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hu
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp m
    exact kernel_support M C eight K count size bound j t ht

theorem base_paid (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (width : C.inside=3 ∨ C.inside=4) (T : Sides M C eight K) (mode : ℕ) :
    ∀ b∈basePrices (C.inside+1) mode,Fits (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count) (optimalRadius M.count) b:=by
  let s:=C.inside
  let z:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z M C eight K count
  let r:=optimalRadius M.count
  have bd : s≤4:=by dsimp [s];omega
  obtain ⟨lw,rightWall,lt,rt⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.ends_paid M C eight K count hb S s rfl bd
  let a:=C.first.cast count
  have ring:=boundary_bills z r (fun i=>by simpa only [z,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z,on_pin] using (original_ring M count a false i).1)
    (fun i=>by simpa only [z,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.z,on_pin,on_owner] using
      And.intro (original_ring M count a false i).2.1 (original_ring M count a false i).2.2.1)
  intro b mem
  simp only [basePrices,Nat.add_sub_cancel,List.mem_append] at mem
  rcases mem with ((((circ|legs)|root)|outline)|extras)|chord
  · exact ring b (List.mem_append_right _ circ)
  · exact ring b (List.mem_append_left _ legs)
  · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp root
    exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.root_rods M C eight K count s rfl bd v hv
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at outline
    rcases outline with rfl|rfl|rfl|rfl|rfl
    · exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.sole_bill M C eight K count s rfl width hn T
    · exact lw
    · simpa only [show 16+(C.inside+1)=17+s by dsimp [s];omega] using rightWall
    · exact lt
    · simpa only [show 16+(C.inside+1)=17+s by dsimp [s];omega] using rt
  · by_cases skip : mode=0
    · simp [skip] at extras
    · exact extra_paid M C eight K count rfl bd hb S b (by simpa [skip] using extras)
  · by_cases short : C.inside+1=4
    · have mem : b=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.chord:=by simpa [short] using chord
      subst b
      have h:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.chord_bound M C eight hb S (by omega)
      simp only [Fits,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.chord,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
      change valuation z (formRod (distVec 0 5))≤8*(((93/50:ℚ):ℝ)+r^2*0)
      rw [distVec,distance,show z (node 0)=_ from DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.pin_position M C eight K count 0,
        show z (node 5)=_ from DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.pin_position M C eight K count 5]
      norm_num only [Int.cast_ofNat,Rat.cast_div,Rat.cast_ofNat]
      change sqDist (originalPin M (afterPin M C.first ((0:Fin 16).val))) (originalPin M (afterPin M C.first ((5:Fin 16).val)))≤93/50 at h
      linarith only [h]
    · simp [short] at chord

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Classical BigOperators Fin.NatCast Fin.CommRing
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable {C : MinimumCell M w} {c : C.band=.six} {P f g} {F : Double.PairedTen.Six M C c P f g}
variable {rev : Bool} (K : SixPacket M F true rev)
variable (W : Ring ((original M).val) ((((original M).val).boundary.next) C.first) P.middle (if rev then 1 else 2)) {i : Fin 73}
variable (U : Window W rev (key i)) (hb : (((original M).val).B)=16)

def site (v : ℕ) := siteName W rev hb U (number (key i) v)

theorem site_owner (j : ℕ) : site M W U hb (soff j)=outerSite M C hb rev (j:Fin 16):=by
  have hj : j%16<16:=Nat.mod_lt _ (by decide)
  have eq : (((j%16:ℕ):Fin 16))=(j:Fin 16):=by simp [Fin.ext_iff]
  simp only [site,siteName,number,soff,ite_eq_left (by omega : 16+j%16<32),Nat.add_sub_cancel_left,
    ite_eq_left hj,eq,outerSite]

theorem site_shell {j : ℕ} (hj : j<(key i).word.length) :
    site M W U hb (shell (key i) j)=W.shell (shellNumber W rev U j):=by
  rw [site,shell_number i hj,siteName,ite_eq_right (by omega),show 16+j-16=j by omega]

theorem startName (j : Fin 4) :
    site M W U hb (16+j.val)=sixSite (original M).val P rev ⟨j.val,by omega⟩:=by
  have small : j.val<16:=by have :=j.isLt;omega
  rw [show 16+j.val=soff j.val from by simp [soff,Nat.mod_eq_of_lt small],site_owner,six_site]
  apply congrArg (((original M).val).boundary.owner)
  apply (finCongr hb).injective
  have start : Fin.cast hb ((((original M).val).boundary.next) C.first)=Fin.cast hb C.first+1:=by
    rw [←show afterPin M C.first 1=(((original M).val).boundary.next) C.first from after_step M C.first 0];simpa using pin_phase M hb C.first 1
  change Fin.cast hb (ownerIndex (a:=(((original M).val).boundary.next) C.first) rev hb (j.val:Fin 16))=
    Fin.cast hb (afterPin M C.first ((if rev then 4-1-j.val else j.val)+1))
  rw [pin_phase,ownerIndex,Fin.cast_cast,Fin.cast_eq_self,start]
  cases rev
  · simp;abel
  · have uj : j.val≤3:=by have :=j.isLt;omega
    simp only [ite_true,show 4-1=3 by decide,Nat.cast_add,Nat.cast_one,Nat.cast_sub uj]
    ring

theorem inner_names :
    site M W U hb 32=P.middle ∧ site M W U hb 35=K.left.extra ∧ site M W U hb 36=K.right.extra:=by
  have hmeta:=of_decide_eq_true (Bool.and_eq_true_iff.mp U.map_index).1
  obtain ⟨len,lo,hi,_⟩:=hmeta
  let m:=marker (key i)
  have left : shell (key i) (m-1)=35:=by
    have eq : m-1+1=m:=by omega
    simp only [shell,show m-1≠marker (key i) by change m-1≠m;omega,ite_false,eq,m,ite_true]
  have right : shell (key i) (m+1)=36:=by
    simp only [shell,show m+1≠marker (key i) by change m+1≠m;omega,ite_false,
      show m+1+1≠marker (key i) by change m+1+1≠m;omega,m,ite_true]
  have top : shell (key i) m=32:=by simp [shell,m]
  obtain ⟨_,_,pl,pr⟩:=root_slots M K W
  refine ⟨?_,?_,?_⟩
  · rw [←top,site_shell M W U hb (by dsimp [m];omega),shell_center,W.at_mark]
  · rw [←left,site_shell M W U hb (by dsimp [m];omega),before_shell W rev U (by dsimp [m];omega),pl]
  · rw [←right,site_shell M W U hb (by dsimp [m];omega),after_shell W rev U rfl,pr]

def Says (t : Tri) (u : (((original M).val).Face)) := Mark (original M).val rev u (site M W U hb t.1) (site M W U hb t.2.1) (site M W U hb t.2.2)

include K in
theorem first_five {t : Tri} (h : t∈seedFaces) : ∃u,Says M W U hb t u:=by
  have o0 : site M W U hb 16=sixSite (original M).val P rev 0:=startName M W U hb 0
  have o1 : site M W U hb 17=sixSite (original M).val P rev 1:=startName M W U hb 1
  have o2 : site M W U hb 18=sixSite (original M).val P rev 2:=startName M W U hb 2
  have o3 : site M W U hb 19=sixSite (original M).val P rev 3:=startName M W U hb 3
  obtain ⟨mid,dl,dr⟩:=inner_names M K W U hb
  have e : site M W U hb 32=sixSite (original M).val P rev 4:=by simpa [sixSite,reversedSite,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.name] using mid
  change t∈[(16,17,18),(16,18,32),(18,19,32),(16,32,35),(32,19,36)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨K.faces 0,by unfold Says;dsimp only;rw [o0,o1,o2];exact K.oriented 0⟩
  · exact ⟨K.faces 1,by unfold Says;dsimp only;rw [o0,o2,e];exact K.oriented 1⟩
  · exact ⟨K.faces 2,by unfold Says;dsimp only;rw [o2,o3,e];exact K.oriented 2⟩
  · exact ⟨K.left.face,by unfold Says;dsimp only;rw [o0,e,dl];exact K.left.mark⟩
  · exact ⟨K.right.face,by unfold Says;dsimp only;rw [e,o3,dr];exact K.right.mark⟩

variable (H : RingFaces M C hb rev W (key i) U)

include K H in
theorem triangles {t : Tri} (h : t∈selected (key i)) : ∃u,Says M W U hb t u:=by
  rcases List.mem_append.mp h with head|tail
  · exact first_five M K W U hb head
  obtain ⟨v,hv,hit⟩:=List.mem_flatMap.mp tail
  have sz:=List.mem_range.mp hv
  rcases List.mem_append.mp hit with soo|sso
  · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp soo
    obtain ⟨E⟩:=H.soo v k sz (List.mem_range.mp hk)
    let t:Fin 16:=((beginOwner (key i) v+k:ℕ):Fin 16)
    refine ⟨E.face,?_⟩
    change Mark (original M).val rev E.face (site M W U hb (soff _)) (site M W U hb (soff _)) (site M W U hb (shell _ _))
    rw [site_shell M W U hb sz,site_owner,site_owner,Nat.cast_add (beginOwner (key i) v+k) 1,Nat.cast_one]
    exact E.labels
  · by_cases use : usesSSO (key i) v=true
    · rw [ite_eq_left use,List.mem_singleton] at sso
      subst t
      have small : (v+1)%(key i).word.length<(key i).word.length:=Nat.mod_lt _ (by omega)
      refine ⟨faceFor W rev U v,?_⟩
      change Mark (original M).val rev _ (site M W U hb (shell _ _)) (site M W U hb (soff _)) (site M W U hb (shell _ _))
      rw [site_shell M W U hb sz,site_shell M W U hb small,site_owner]
      exact current_face W rev hb U (by cases rev <;> simp) sz use
    · simp [use] at sso

theorem face_equation {t : Tri} {u : (((original M).val).Face)} (h : Says M W U hb t u) :
    u.val=(mask (key i) t).image (siteName W rev hb U):=by
  rw [named M h]
  simp only [mask,corners,List.toFinset_cons,List.toFinset_nil,Finset.image_insert,Finset.image_empty,site]
  ext;simp

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end
