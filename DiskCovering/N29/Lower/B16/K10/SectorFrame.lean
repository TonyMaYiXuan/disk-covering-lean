module

public import DiskCovering.N29.Lower.B16.K10.SectorSelected

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (two)
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes Triangle)
open Residual.Twelve.Receiver.BridgeLeaf
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Fin.NatCast
open scoped BigOperators Classical
noncomputable section
theorem nodes_of_map {n m : Nat} (f : Fin n→Fin m) (t : Triangle n) :
    nodes (mapTri f t)=(nodes t).image f := by simp [mapTri,nodes]
theorem nodes_of_cyclic {t u : Tri13} (h : cyclic t u) : nodes t=nodes u := by
  rcases h with rfl|rfl|rfl <;> ext <;> simp [nodes] <;> tauto
def atNode (l : Layout) (base : Node→Point) (p : Site13→Point) (wit : Fin 14→Point) (m : Sector) (i : Node) :=
  if 42≤ i.val ∧ i.val<42+l.extra.length then p (vertex m l i)
  else if 68+l.extra.length≤ i.val then wit ⟨(i.val-(68+l.extra.length))%14,by omega⟩ else base (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.moveBack l.extra.length i)

variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl}
abbrev corept (R : SectorRoute D Q W L) (s : Site13) := R.pt (gcore s)
theorem neighbor_dist (R : SectorRoute D Q W L) (M : CappedMinimum 29 n r d) {a b : Site13}
    (h : neighbor R.model a b) : length (vsub (corept R a) (corept R b))≤2*r := by
  by_cases eq:a=b
  · subst b
    simpa [vsub,length,sqNorm] using (mul_nonneg (by norm_num : (0:ℝ)≤2) M.covering.1)
  rcases h with he|⟨u,mem,one,two⟩
  · contradiction
  have adj:=adjacent_of_face (R.trueFace mem) (R.relabel.injective.ne eq)
    (Finset.mem_map.mpr ⟨_,one,rfl⟩) (Finset.mem_map.mpr ⟨_,two,rfl⟩)
  have actual:=edge_length D M.covering adj
  have inv : ∀ (b : Bool) (u v : Point),length (vsub (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b u) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b v))=length (vsub u v) := by
    intro b u v
    change Real.sqrt (sqDist _ _)=Real.sqrt _
    rw [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
    rfl
  simpa only [corept,DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.SectorRoute.pt,R.go_core,inv] using actual

variable {R : SectorRoute D Q W L}
structure Actual (S : Selected R) extends Frame W.drawing S.sheet R.route R.flip R.start where
  localSite : ∀i,within S.layout i → z i=corept R (vertex R.model S.layout i)

theorem realize_sector (S : Selected R) (M : CappedMinimum 29 n r d) : Nonempty (Actual S) := by
  let l:=S.layout
  have fees:=S.fees
  obtain ⟨_,_,_,_,enough,sz,live,legs,_⟩:=fees
  have wb : S.sheet.word=R.row.word := S.sites.1.trans S.source.symm
  have chk : rodsOK (oldRow l S.sheet)=true := by
    apply List.all_eq_true.mpr
    intro leg mem;obtain ⟨s,hs,rfl⟩:=List.mem_map.mp mem
    exact decide_eq_true (of_decide_eq_true (List.mem_filter.mp hs).2).2.2
  obtain ⟨base⟩:=realize W.drawing (oldRow l S.sheet) R.route R.flip R.start chk (by simpa only [oldRow,wb] using R.chart.1)
  have common (i : Fin 14) : ∃ w : Point,i.val<l.faces.length →
      ∀ j∈nodes (l.faces.getD i.val (0,0,0)),sqDist (corept R (vertex R.model l j)) w≤r^2 := by
    by_cases valid:i.val<l.faces.length
    · let t:=l.faces.getD i.val (0,0,0)
      have mem : t∈l.faces := by simp [t,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem valid]
      have yes : mapTri (vertex R.model l) t ∈ named R.model l := List.mem_map.mpr ⟨t,mem,rfl⟩
      obtain ⟨u,inMesh,same⟩:=S.sites.2.2.2.2.1 _ yes
      obtain ⟨w,_,rods⟩:=D.face_rods M.covering (R.trueFace inMesh)
      refine ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip R.route R.flip) w,fun _ j hj=>?_⟩
      rw [corept,DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.SectorRoute.pt,R.go_core,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
      apply (rods _ _).1
      apply Finset.mem_map.mpr;refine ⟨_,?_,rfl⟩
      rw [←nodes_of_cyclic same,nodes_of_map]
      exact Finset.mem_image_of_mem _ hj
    · exact ⟨(0,0),fun x=>(valid x).elim⟩
  choose wit paid using common
  let z:=atNode l base.z (corept R) wit R.model
  have low (i : Node) (h : i.val<42) : z i=base.z i := by
    simp [z,atNode,DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.moveBack,show ¬42≤ i.val by omega,show ¬68+l.extra.length≤ i.val by omega,show ¬42+l.extra.length≤ i.val by omega]
  have surf (i : Node) (h : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length i) : z i=base.z (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.moveBack l.extra.length i) := by
    have x : ¬(42≤ i.val ∧ i.val<42+l.extra.length) := by rcases h with h|h <;> omega
    have y : ¬68+l.extra.length≤ i.val := by rcases h with h|h <;> omega
    simp [z,atNode,x,y]
  have onSite (i : Node) (hw : within l i) : z i=corept R (vertex R.model l i) := by
    obtain ⟨lo,hi⟩:=hw
    by_cases q:i.val<42
    · let j : Shell := ⟨i.val-32,by omega⟩
      have id : i=shell j := by ext;dsimp [j,shell];omega
      have mapped : mapSite l i=shell13 j := by
        rw [mapSite,ite_eq_left q]
        apply Fin.ext
        change (i.val-32)%10=i.val-32
        exact Nat.mod_eq_of_lt (by omega)
      have small : (shell13 j).val < 10 := j.isLt
      have vr : vertex R.model l i=shell13 j := by
        rw [vertex,mapped,recolor,ite_eq_left small]
      rw [low _ q,vr,id]
      change base.z (shell j)=R.pt (gcore (shell13 j))
      rw [R.pt_shell,base.shellAt,R.frame.shellAt]
    · simp [z,atNode,show 42≤ i.val by omega,hi]
  have onPiece (t : Fin 14) (h:t.val<l.faces.length) : z (witness l t)=wit t := by
    have bound : 68+l.extra.length+t.val<96 := by change S.layout.extra.length+S.layout.faces.length≤28 at enough;dsimp [l] at *;omega
    simp [z,atNode,witness,Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt t.isLt,
      show ¬68+l.extra.length+t.val<42+l.extra.length by omega]
  have hands (i : Hand) := low (anchor i) (by dsimp [anchor];omega)
  refine ⟨⟨⟨⟨z,?_,fun i=>(congrArg sqNorm (hands i)).trans (base.units i),?_⟩,base.apexAddress,
    fun i=>(hands i).trans (base.handAt i),fun i=>(low (owner i) (by dsimp [owner];omega)).trans (base.ownerAt i),
    fun j=>(low (shell j) (by dsimp [shell];omega)).trans (base.shellAt j)⟩,onSite⟩⟩
  · intro s hs
    by_cases old:oldLeg l S.sheet.word s
    · have member : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.moveLeg l.extra.length s ∈(oldRow l S.sheet).legs :=
        List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs,decide_eq_true old⟩,rfl⟩
      rw [surf _ old.1,surf _ old.2.1];exact base.rods _ member
    rcases (legs s hs).2 with prev|fresh|pair
    · contradiction
    · obtain ⟨t,ht,ha,hb,c⟩:=fresh
      have hit : l.faces.getD t.val (0,0,0)∈l.faces := by
        have index : t.val < l.faces.length := ht
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem index,Option.getD_some]
        exact List.getElem_mem index
      rw [ha,onPiece t ht,onSite s.b (live _ hit _ hb),c,sqDist_swap]
      simpa using paid t ht _ hb
    · rw [onSite _ pair.1,onSite _ pair.2.1]
      rcases S.sites.2.2.2.2.2 s hs pair old with h|⟨c,j,h1,h2⟩
      · have dist:=pow_le_pow_left₀ (length_nonneg _) (neighbor_dist R M h) 2
        rw [length_sq] at dist
        change sqDist (corept R (vertex R.model l s.a)) (corept R (vertex R.model l s.b)) ≤ (2*r)^2 at dist
        rcases pair.2.2 with c|c <;> rw [c] <;> norm_num <;> nlinarith only [dist,sq_nonneg r]
      · have triangle:=length_vsub_triangle (corept R (vertex R.model l s.a)) (corept R j) (corept R (vertex R.model l s.b))
        have leg : length (vsub (corept R (vertex R.model l s.a)) (corept R (vertex R.model l s.b)))≤4*r :=
          by linarith only [triangle,neighbor_dist R M h1,neighbor_dist R M h2]
        have dist:=pow_le_pow_left₀ (length_nonneg _) leg 2
        rw [length_sq] at dist
        change sqDist (corept R (vertex R.model l s.a)) (corept R (vertex R.model l s.b)) ≤ (4*r)^2 at dist
        rw [c]
        norm_num
        nlinarith only [dist]
  · rw [show z∘anchor=base.z∘anchor from funext hands];exact base.winding
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
