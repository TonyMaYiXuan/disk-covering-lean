module

public import DiskCovering.N30.Lower.B17.Base16.Geometry003
public import DiskCovering.N30.Lower.B17.Base16.Geometry004
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.Leaf.FaceBills
open DiskCovering.N30.Lower.B16.Leaf (Collar frame)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross length vsub)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B16Profile.SixteenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Classification.OwnerAreaBudget
open DiskCovering.N30.Lower.B17.Base16.B16.Leaf.Chart DiskCovering.N30.Lower.B17.Base16.B16.Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {p x : Fin D.m}
variable {k : ℕ} {t : Fin k→ℕ} (C : Collar D p x k t)

private theorem distinct_points (u v w : Point) (h : 0<orient u v w) : u≠v ∧ u≠w ∧ v≠w := by
  refine ⟨?_,?_,?_⟩ <;> intro e <;> rw [e] at h <;> dsimp [orient,cross,vsub] at h <;> nlinarith only [h]

private theorem mirror_absolute (b : Bool) (a c d : Point)
    (p : 0<orient (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b a) (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b c) (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b d)) :
    |orient a c d|=orient (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b a) (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b c) (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b d) := by
  cases b with
  | false => exact abs_of_pos p
  | true =>
    have eq : orient (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror true a) (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror true c) (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror true d)= -orient a c d:=by
      dsimp [PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror,orient,cross,vsub];ring
    rw [eq] at p ⊢
    exact abs_of_neg (by linarith)

variable (r : Row) (j : ℕ) (b : Bool) (A : Selected D C ⟨r.slots,r.faces⟩ j b) (z : Site→Point)
variable (zf : ∀ (i : Fin r.faces.length) (u : ℕ),u∈corners (r.faces.get i) →
    z (node u)=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.center (name D C (label ⟨r.slots,r.faces⟩ k j b u))))

include zf in
theorem triangle_paid (i : Fin r.faces.length) :
    valuation z (triangle (r.faces.get i))=DiskCovering.N30.Lower.B17.Base16.B16.Leaf.SelectedArea.amount D (A.S i) := by
  let f:=r.faces.get i
  let h (u : ℕ):=name D C (label ⟨r.slots,r.faces⟩ k j b u)
  let xyz (s : Fin D.m):=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.center s)
  have pos : 0<orient (xyz (h f.1)) (xyz (h f.2.1)) (xyz (h f.2.2)):=A.positive i
  have ne:=distinct_points _ _ _ pos
  have names : (A.S i).val={h f.1,h f.2.1,h f.2.2}:=by
    simpa only [labels,marks,Finset.image_insert,Finset.image_singleton] using A.vertices i
  have a : h f.1∈(A.S i).val:=by rw [names];simp
  have c : h f.2.1∈(A.S i).val:=by rw [names];simp
  have d : h f.2.2∈(A.S i).val:=by rw [names];simp
  have amt:=named_area (r:=D.rho) a c d (fun eq=>ne.1 (congrArg xyz eq))
    (fun eq=>ne.2.1 (congrArg xyz eq)) (fun eq=>ne.2.2 (congrArg xyz eq))
  rw [mirror_absolute b _ _ _ pos] at amt
  have each (u : ℕ) (hu : u∈corners f) : z (node u)=xyz (h u):=zf i u hu
  change valuation z (triangle (f.1,f.2.1,f.2.2))=_
  rw [triangle_value,each _ (by simp [corners]),each _ (by simp [corners]),each _ (by simp [corners])]
  dsimp only [DiskCovering.N30.Lower.B17.Base16.B16.Leaf.SelectedArea.amount]
  rw [amt]
  field_simp [(positive_radius D).ne']; ring

include zf A in
theorem paid (hb : D.B=16) (hn : D.m≤30)
    (owners : valuation z (cycle own)=∑ f : D.Face,DiskCovering.N30.Lower.B17.Base16.B16.Leaf.SelectedArea.amount D f)
    (e : Coupon) (lo : 7≤e.code) (hi : e.code≤11) (uses : Uses r e) :
    valuation z (e.form r.faces)≤cost e r.faces.length D.rho := by
  have each:=triangle_paid D C r j b A z zf
  have sub : valuation z (r.faces.flatMap triangle)=∑ i,DiskCovering.N30.Lower.B17.Base16.B16.Leaf.SelectedArea.amount D (A.S i):=by
    rw [sum_value,←Fin.sum_ofFn]
    apply congrArg List.sum
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map,List.getElem_ofFn]
      exact each ⟨i,by simpa using h1⟩
  have four : valuation z ((r.faces.take 4).flatMap triangle)=∑ i : Fin 4,DiskCovering.N30.Lower.B17.Base16.B16.Leaf.SelectedArea.amount D (A.S (i.castLE A.four)):=by
    rw [sum_value,←Fin.sum_ofFn]
    apply congrArg List.sum
    apply List.ext_getElem
    · simp [List.length_take,Nat.min_eq_left A.four]
    · intro i h1 h2
      simp only [List.getElem_map,List.getElem_take,List.getElem_ofFn]
      have small : i<4:=by simpa using h2
      exact each ((⟨i,small⟩ : Fin 4).castLE A.four)
  obtain ⟨fourBound,totalBound,restLo,restHi,one⟩:=DiskCovering.N30.Lower.B17.Base16.B16.Leaf.SelectedArea.paid_areas D C.frame A.S hb hn A.star
  rcases (show e.code=7 ∨ e.code=8 ∨ e.code=9 ∨ e.code=10 ∨ e.code=11 by omega) with eq|eq|eq|eq|eq
  · simp only [DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.form,eq,four]
    norm_num [cost,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.bias,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.tariff,eq]; linarith only [fourBound]
  · simp only [DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.form,eq,owners]
    norm_num [cost,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.bias,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.tariff,triCap,eq] at totalBound ⊢; linarith only [totalBound]
  · simp only [DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.form,eq,value_append,value_scale,sub,owners]
    norm_num [cost,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.bias,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.tariff,triCap,eq] at restHi ⊢; linarith only [restHi]
  · simp only [DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.form,eq,value_append,value_scale,sub,owners]
    norm_num [cost,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.bias,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.tariff,eq] at restLo ⊢; linarith only [restLo]
  · have lt : e.a<r.faces.length:=by simpa only [Uses,eq] using uses
    let i : Fin r.faces.length:=⟨e.a,lt⟩
    have at_face : (r.faces[e.a]?).getD (0,0,0)=r.faces.get i:=by simp [List.getElem?_eq_getElem lt,i]
    have nonneg:=(one i).1
    simp only [DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.form,eq,value_scale,at_face,each i]
    norm_num [cost,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.bias,DiskCovering.N30.Lower.B16.Leaf.Price.Coupon.tariff,eq]; linarith only [nonneg]

end
end DiskCovering.N30.Lower.B17.Base16.B16.Leaf.FaceBills
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.Leaf.Chart
open DiskCovering.N30.Lower.B16.Leaf (Collar frame ownerAt)
open DiskCovering.Geometry.Basic (length sqNorm)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B16Profile.SixteenProfile DiskCovering.N30.Lower.B17.Base16.B16.Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {p x : Fin D.m}
variable {k : ℕ} {t : Fin k→ℕ} (C : Collar D p x k t) (hb : D.B=16)
variable {H : Header} {j : ℕ} {b : Bool} (A : Selected D C H j b)

def slot16 (u : ℕ) : Fin 16:=⟨u%16,Nat.mod_lt _ (by decide)⟩
def siteName (u : ℕ) :=name D C (label H k j b u)
def originalPosition (v : DiskCovering.N30.Lower.B16.Leaf.Price.Site) : Point:=
  let code:=role H v.val
  if code<16 then D.boundary.switch (pointIndex D hb C.frame.start b (slot16 code))
  else if code<100 then D.center (siteName D C (H:=H) (j:=j) (b:=b) v.val)
  else if h : code-100<H.faces.length then D.witness (A.S ⟨code-100,h⟩) else (0,0)

def position (v : DiskCovering.N30.Lower.B16.Leaf.Price.Site) := PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (originalPosition D C hb A v)

theorem named (head : H.slots.take 34=List.range 34) (v : ℕ) (small : v<34) : role H v=v:=by
  have he:=congrArg (fun s : List ℕ=>s[v]?) head
  simp only [List.getElem?_take,ite_eq_left small,List.getElem?_range small] at he
  simp [role,he]

theorem owner_name (head : H.slots.take 34=List.range 34) (i : Fin 16) :
    siteName D C (H:=H) (j:=j) (b:=b) (16+i.val)=D.boundary.owner (outer D hb C.frame.start b i) := by
  have hi:=i.isLt
  rw [siteName,label,named head _ (by omega),disk_owner]
  rw [outer_path]
  have u:=(ownPos b i).isLt
  simp [name,u,ownerAt]

theorem pin_position (head : H.slots.take 34=List.range 34) (i : Fin 16) :
    position D C hb A (pin i.val)=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.boundary.switch (pointIndex D hb C.frame.start b i)):=by
  have hi:=i.isLt
  have h : (pin i.val).val=i.val:=by simp [pin,node,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (show i.val<96 by omega)]
  have same : slot16 i.val=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [position,originalPosition,h,named head _ (by omega),ite_eq_left hi,same]

theorem owner_position (head : H.slots.take 34=List.range 34) (i : Fin 16) :
    position D C hb A (own i.val)=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.center (D.boundary.owner (outer D hb C.frame.start b i))) := by
  have hi:=i.isLt
  have h : (own i.val).val=16+i.val:=by simp [own,node,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (show 16+i.val<96 by omega)]
  rw [position,originalPosition,h,named head _ (by omega),ite_eq_right (by omega),ite_eq_left (by omega),owner_name D C hb head]

theorem vertex_position (fit : Fits (List.ofFn t) H j b) (i : Fin H.faces.length)
    (u : ℕ) (touch : u∈corners (H.faces.get i)) :
    position D C hb A (node u)=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.center (siteName D C (H:=H) (j:=j) (b:=b) u)):=by
  have E:=(fit.2.1 _ (List.get_mem _ i)).1 u touch
  have h : (node u).val=u:=Nat.mod_eq_of_lt E.1
  rw [position,originalPosition,h,ite_eq_right (by omega : ¬role H u<16),ite_eq_left E.2.2.1]

theorem witness_position {a : ℕ} (small : a<96) (i : Fin H.faces.length)
    (who : H.slots[a]?=some (100+i.val)) :
    position D C hb A (node a)=PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b (D.witness (A.S i)) := by
  have h : role H a=100+i.val:=by simp [role,who]
  have v : (node a).val=a:=Nat.mod_eq_of_lt small
  rw [position,originalPosition,v,h,ite_eq_right (by omega),ite_eq_right (by omega)]
  simp [i.isLt]

theorem face_vertices (i : Fin H.faces.length) :
    (A.S i).val=(corners (H.faces.get i)).toFinset.image (siteName D C (H:=H) (j:=j) (b:=b)) := by
  rw [A.vertices]
  simp [corners,labels,marks,siteName]

theorem face_mem (i : Fin H.faces.length) (u : ℕ) (touch : u∈corners (H.faces.get i)) :
    siteName D C (H:=H) (j:=j) (b:=b) u∈(A.S i).val:=by
  rw [face_vertices D C A i]
  exact Finset.mem_image.mpr ⟨u,List.mem_toFinset.mpr touch,rfl⟩

include A in
theorem face_inj (i : Fin H.faces.length) :
    Set.InjOn (siteName D C (H:=H) (j:=j) (b:=b)) (corners (H.faces.get i)).toFinset := by
  rw [←Finset.card_image_iff,←face_vertices D C A i,(A.S i).card]
  have big:=Finset.card_image_le (f:=siteName D C (H:=H) (j:=j) (b:=b))
    (s:=(corners (H.faces.get i)).toFinset)
  rw [←face_vertices D C A i,(A.S i).card] at big
  have small : (corners (H.faces.get i)).toFinset.card≤3:=(corners (H.faces.get i)).toFinset_card_le.trans (by simp [corners])
  omega

theorem anchor_fields (head : H.slots.take 34=List.range 34) (u : ℕ) :
    let z:=position D C hb A
    sqNorm (z (pin u))=1 ∧ sqDist (z (pin u)) (z (own u))≤D.rho^2 ∧
    sqDist (z (pin u)) (z (own (u+15)))=sqDist (z (pin u)) (z (own u)) ∧
    sqNorm (z (own u))≤1-D.rho^2 := by
  let i:=slot16 u
  have q : pin u=pin i.val:=by simp [pin,i,slot16]
  have o : own u=own i.val:=by simp [own,i,slot16]
  have o' : own (u+15)=own (i-1).val:=by
    apply congrArg node
    dsimp [own,i,slot16]
    have s : ∀h : Fin 16,(h-1).val=(h.val+15)%16:=by decide +kernel
    rw [s]
    simp [Nat.add_mod]
  dsimp only
  rw [q,o,o',pin_position D C hb A head,owner_position D C hb A head,owner_position D C hb A head]
  have norm (p : Point) : sqNorm (PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror b p)=sqNorm p:=by cases b <;> simp [PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror,sqNorm]
  simp only [norm,PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.mirror_distance]
  let a:=pointIndex D hb C.frame.start b i
  let q:=D.boundary.switch a
  have tie:=D.boundary.switch_equidistant a
  have rad:= (D.anchor_rods a).2
  have ax:=endpoints D hb C.frame.start b i
  refine ⟨D.boundary.switch_unit _,?_,?_,(D.radial_wall _).le⟩
  · cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ax
    · rw [←ax.2,←tie];exact rad
    · rw [←ax.1];exact rad
  · cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ax
    · rw [←ax.1,←ax.2];exact tie
    · rw [←ax.2,←ax.1];exact tie.symm

end
end DiskCovering.N30.Lower.B17.Base16.B16.Leaf.Chart
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double

def blocks : List Checked := [Block000.block]
def words : List (List Nat) := [Block000.words].flatten
def table := Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks

theorem table_size : table.val.size = 19 := by
  rw [table,Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks,List.map_cons,List.map_nil,Function.comp_apply,List.sum_cons,List.sum_nil,Block000.size_eq]
  decide

def entry (i : Fin 19) : Row := table.val.get (i.cast table_size.symm)

theorem entry_checked (i : Fin 19) : checkRow (entry i)=true :=
  table.property (i.cast table_size.symm)

theorem entry_word (i : Fin 19) : words[i.val]? = some (entry i).word := by
  have h := Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks Row.word (i.cast table_size.symm)
  have he : (blocks.map Subtype.val).flatten.map Row.word = words := by
    simp only [blocks,words,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.map_append,Block000.word_map]
  rw [he] at h
  exact h

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end

section
namespace DiskCovering.N30.Lower.B17.Base16.Separator.AllEars
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.N30.Lower.B17.Separator (tag_price unit)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ThreeEdge Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices
open Classification.ShortCaps hiding capFaces capChain insideSites outsideFaces coefficients cap_edge
open Classification.ShortSeparator (path)
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Price every marked pair exactly once on the complementary original owner
arc. Disjointness of its two-edge families follows from the original ear
faces. The two sides cannot split a single ear. -/
theorem price {a : Fin D.B} {k : ℕ} (P : Classification.ThreeEdge.Cut D a (path D a k)) (hk : k≤D.B) (hU : D.rho<upperRadius) :
    let E:=(Finset.univ : Finset (Fin D.B))\steps D a k
    (∑ j∈E,(unit*9.25*edgeTurn D j+faceFlux D (assigned D j)-edgeCross D j))≤(E.card:ℝ)*(unit*1.83):=by
  let E:=(Finset.univ : Finset (Fin D.B))\steps D a k
  let T:=E.filter (starts D)
  let B:=fun i=>unit*9.25*edgeTurn D i+faceFlux D (assigned D i)-edgeCross D i
  let c:=unit*1.83
  let H:=T.biUnion (pair D)
  change (∑j∈E,B j)≤(E.card:ℝ)*c
  have sub : H⊆E:=by
    intro j hj;obtain ⟨i,hi,ji⟩:=Finset.mem_biUnion.mp hj
    obtain ⟨ei,start⟩:=Finset.mem_filter.mp hi
    apply Finset.mem_sdiff.mpr;refine ⟨Finset.mem_univ _,?_⟩
    intro inArc
    have inside:=(boundary_face_side D P hk j).mpr inArc
    rw [same_face D (tag D i start) ji] at inside
    exact (Finset.mem_sdiff.mp ei).2 ((boundary_face_side D P hk i).mp inside)
  have dis : (T:Set (Fin D.B)).PairwiseDisjoint (pair D):=by
    intro i hi j hj ne
    exact separate D (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 ne
  have two (i : Fin D.B) : i≠N D i:=fun e=>(boundary_labels D i).2.2 (congrArg (O D) e)
  have groups : (∑j∈H,B j)≤(H.card:ℝ)*c:=by
    have group (i : Fin D.B) (hi : i∈T) : (∑j∈pair D i,B j)≤((pair D i).card:ℝ)*c:=by
      have si:=(Finset.mem_filter.mp hi).2
      let A:=tag D i si
      have paid:=tag_price D A hU
      rw [Finset.sum_pair (two i),Finset.card_pair (two i)]
      norm_num only [Nat.cast_ofNat]
      have hsame : face D (N D i)=face D i:=A.link.same
      have hti : (tag D i si).i=i:=rfl
      dsimp only [A] at paid
      rw [hti] at paid
      simp only [B,assigned,dite_eq_left si,dite_eq_right (successor_off D si),hsame,c]
      linarith only [paid]
    have sum:=Finset.sum_le_sum (s:=T) (fun i hi=>group i hi)
    rw [←Finset.sum_biUnion dis,←Finset.sum_mul] at sum
    have count : (H.card:ℝ)=∑i∈T,((pair D i).card:ℝ):=by
      dsimp only [H];rw [Finset.card_biUnion dis,Nat.cast_sum]
    simpa only [count] using sum
  have rest : (∑j∈E\H,B j)≤((E\H).card:ℝ)*c:=by
    have indiv (j : Fin D.B) (hj : j∈E\H) : B j≤c:=by
      obtain ⟨inE,off⟩:=Finset.mem_sdiff.mp hj
      have notStart : ¬starts D j:=fun h=>off (Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨inE,h⟩,Finset.mem_insert_self _ _⟩)
      have pay:=switch_payment D Classification.ThreeEdge.Price.boundaryTariff rfl (by norm_num [Classification.ThreeEdge.Price.boundaryTariff]) Classification.ThreeEdge.Price.paid_switch hU j
      have ord : unit*9.25*edgeTurn D j≤edgeCross D j-faceFlux D (face D j)+c:=by
        convert pay using 1 <;> norm_num [Classification.ThreeEdge.Price.boundaryTariff,unit,c]
      dsimp only [B];rw [assigned,dite_eq_right notStart];linarith only [ord]
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum indiv
  have balance:=Finset.sum_sdiff sub (f:=B)
  have count : ((E\H).card:ℝ)+(H.card:ℝ)=(E.card:ℝ):=by exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  linarith only [rest,groups,balance,congrArg (fun u : ℝ=>u*c) count]

theorem full {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m≤30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (span : MixedSpan M.diagram) : ShortCapacity M.diagram:=by
  let D:=M.diagram
  have hmD : D.m≤30:=hm
  have hbD : D.B=17 ∨ D.B=18:=hb
  intro a k P pos short
  have hshort : k+10≤D.B:=short
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have upper : D.B≤18:=by rcases hbD with h|h <;> omega
  have bill (l : ℕ) (ht : k+l=D.B):=allocated_budget D (assigned D) (injective D span M.root) P ht pos (by omega) (by omega) hU
    (fun _ h=>outside D P (by omega) h) (price D P (by omega) hU)
  by_contra! more
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩:=Finset.two_lt_card_iff.mp more
  have need:=three_inside_count D pos (by omega) P hx hy hz xy xz yz
  have faces : (Classification.ThreeEdge.outsideFaces D P).card+(Classification.ThreeEdge.capFaces D P).card=D.faces.card:=by
    rw [Classification.ThreeEdge.outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    exact Fintype.card_coe _
  have total:=(diagram_faces D).2
  rcases hbD with b|b
  · let j : Fin 7:=⟨k-1,by omega⟩
    have eq : j.val+1=k:=by dsimp [j];omega
    have cert:=Classification.ThreeEdge.Price.shared_checked j;rw [eq] at cert
    have floor:=residual_of_boundary_bill D P 17 17 b hU pos (by omega) (by omega) cert (bill (17-k) (by omega))
    omega
  · let j : Fin 8:=⟨k-1,by omega⟩
    have eq : j.val+1=k:=by dsimp [j];omega
    have cert:=Classification.ThreeEdge.Price.eighteen_checked j;rw [eq] at cert
    have floor:=residual_of_boundary_bill D P 18 15 b hU pos (by omega) (by omega) cert (bill (18-k) (by omega))
    omega

theorem all_strata {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=30) (hb : 16≤M.diagram.B ∧ M.diagram.B≤18) :
    ShortCapacity M.diagram:=by
  have hU:=M.diagram.rho_lt.trans radius_lt_upperRadius
  rcases (show M.diagram.B=16 ∨ M.diagram.B=17 ∨ M.diagram.B=18 by omega) with b|b|b
  · exact fun {i k} C=>two_site_capacity M.diagram C hm.le (Or.inl b) hU
  · exact fun {i k} C=>full M hm.le (Or.inl b) (mixed_span_seventeen M.diagram b hm.le hU) C
  · exact fun {i k} C=>full M hm.le (Or.inr b) (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm b).1 C

end
end DiskCovering.N30.Lower.B17.Base16.Separator.AllEars
end
