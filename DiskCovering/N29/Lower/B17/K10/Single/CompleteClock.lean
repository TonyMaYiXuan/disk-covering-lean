module

public import DiskCovering.N29.Lower.B17.K10.Single.CompletePopulation
public import DiskCovering.N29.Lower.B17.K10.Single.SevenCircle

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (shellR)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle B17Unit22.SecondFrontier Geometry.Basic.OrthogonalPhase DiskCovering.Energy.Schur.Exact.HermitianSchur
open Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

def Sequence (r:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Row):Prop:=∀ i j:Fin r.walk.length,i.val<j.val →
  let k:=j.val-i.val
  DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.trace r i k=j ∧ ∀ a b:Fin k,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.trace r i a.val=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.trace r i b.val → a=b
def Pairs (r:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Row):Prop:=
  let e:=r.walk.map (fun t=>crossNode t.a)
  e.zip (e.rotate 1)=List.ofFn (fun j:Fin r.walk.length=>(crossNode (r.walk.get j).a,
    crossNode (r.walk.get (finRotate r.walk.length j)).a))
theorem walk_structure (k:Fin 4) (r:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Row) (known:r.walk=cycle k):
    Sequence r ∧ Pairs r ∧ 8≤r.walk.length ∧ r.walk.length≤10:=by
  rcases r with ⟨f,m,w⟩;dsimp only at known;subst w
  have checked : ∀ j : Fin 4,
      let row : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Row := ⟨[], 0, cycle j⟩
      Sequence row ∧ Pairs row ∧ 8≤row.walk.length ∧ row.walk.length≤10 := by
    unfold Sequence Pairs
    decide +kernel
  exact checked k

noncomputable section
open scoped Classical
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cover}

theorem cross_sum (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (sy:sync W Z) (M:CappedMinimum 29 n r d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (s:Chart) (walk:cyc s=Z.row.walk):
    (177711/10000:ℝ)≤eval W.V (rimTerms (fullEvent s)):=by
  have edge:Pairs Z.row:=(walk_structure s.shape Z.row walk.symm).2.1
  change ((Z.row.walk.map (fun e=>crossNode e.a)).zip ((Z.row.walk.map (fun e=>crossNode e.a)).rotate 1))=_ at edge
  have area:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.winding_area Z M cap
  have hand:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.handedness Z M cap coarse W.direction (chain_area W)
  have currency (j:Fin Z.row.walk.length):
      cross (W.V (crossNode (Z.row.walk.get j).a)) (W.V (crossNode (Z.row.walk.get (finRotate Z.row.walk.length j)).a))=
      Z.sign*cross (Z.point j) (Z.point (finRotate Z.row.walk.length j)):=by
    rw [sy,sy,hand];cases turn : W.direction <;> simp [event,orientation,reflected,turn,reflect_cross]
  dsimp only [rimTerms,fullEvent];rw [walk,edge,eval_list,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,eval_times,im_value,currency,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  rw [←Finset.mul_sum,←Finset.mul_sum]
  linarith only [area]

theorem evolution (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (sy:sync W Z) (M:CappedMinimum 29 n r d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (s:Chart) (walk:cyc s=Z.row.walk)
    (j k:Nat) (sm:j<k) (fit:k<(cyc s).length):
    let u:=xNode s j;let v:=xNode s k;let p:=arc (cyc s).length (k-j);
    -(p.cosine:ℝ)*dot (W.V u) (W.V v)-(p.sine:ℝ)*cross (W.V u) (W.V v)≤((q-2:ℚ):ℝ)^2*(p.intercept:ℝ):=by
  obtain ⟨moves,_,lo,hi⟩:=walk_structure s.shape Z.row walk.symm
  rw [walk] at fit
  let a:Fin Z.row.walk.length:=⟨j,by omega⟩
  let b:Fin Z.row.walk.length:=⟨k,fit⟩
  let h:Fin 10:=⟨k-j,by omega⟩;let m:Fin 3:=⟨Z.row.walk.length-8,by omega⟩
  have full:Z.row.walk.length=m.val+8:=by dsimp [m];omega
  obtain ⟨back,one⟩:=moves a b sm
  have price:=full_arc W Z M coarse cap a b h m full (by dsimp [h];omega) (by dsimp [h];omega) back one
  have index (t:Fin Z.row.walk.length):position s t.val=Z.row.walk.get t:=by
    dsimp only [position];rw [walk];simp [List.getD_eq_getElem?_getD,List.get_eq_getElem]
  dsimp only [xNode]
  rw [show position s j=Z.row.walk.get a from index a,show position s k=Z.row.walk.get b from index b,
    sy,sy,walk,full]
  exact price

theorem adjacent_bound (W:Drawn C) (j:Nat) (k:Core) (h:k∈adjacentCore (deepIndex j)) (key:C.key=421):
    sqDist (W.V (coreNode (deepIndex j))) (W.V (coreNode k))≤4:=by
  obtain ⟨_,f,a,b⟩:=of_decide_eq_true (List.mem_filter.mp h).2
  have fold (i:Core) (hi:i∈verts (corner 421 f)):coreNode i∈verts (named C.key (faceCore f)):=by
    have n:=node_index.2.2.2.2.1 f;rw [named,ite_eq_left n.1,n.2,key]
    simp only [verts,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with h|h|h <;> simp [lift3,verts,h]
  have l:=pair_leg W (faceCore f) _ _ (fold _ b) (fold _ a)
  have t:=pow_le_pow_left₀ (length_nonneg _) l 2
  rw [length_sq] at t
  norm_num [sqDist,sqNorm,vsub] at t ⊢
  exact t

theorem size_at (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (sy:sync W Z) (M:CappedMinimum 29 n r d)
    (s:Chart) (walk:cyc s=Z.row.walk) (v:Node) (m:v∈fullRange s):sqNorm (W.V v)≤((q+1:ℚ):ℝ)^2:=by
  rcases of_decide_eq_true (List.mem_filter.mp m).2 with raw|ev
  · exact active_cap W M v (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (Or.inl raw)⟩)
  · obtain ⟨e,mem,rfl⟩:=List.mem_map.mp ev
    rw [walk] at mem;obtain ⟨i,eq⟩:=List.get_of_mem mem
    have q:=sy i;rw [eq] at q
    rw [q,←length_sq,event,reflected_length,Z.onCircle];norm_num [B17Unit22.SecondFrontier.boundary,B17Unit22.DeepCircle.Q,B18.Classification.Eighteen.Chord.q]

theorem shell_cap (W:Drawn C) (Z:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding W.frame C) (_sy:sync W Z) (M:CappedMinimum 29 n r d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (s:Chart) (walk:cyc s=Z.row.walk)
    (v:Node) (m:v∈fullShell s):((q-3:ℚ):ℝ)^2≤sqNorm (W.V v) ∧ sqNorm (W.V v)≤((q-1:ℚ):ℝ)^2:=by
  obtain ⟨e,mem,rfl⟩:=List.mem_map.mp m
  rw [walk] at mem;obtain ⟨i,id⟩:=List.get_of_mem mem
  have atE:=geometry W Z M cap i
  dsimp only at atE;rw [id] at atE
  have distance:length (vsub (W.V (shellNode e.a)) (event W Z i))≤1:=by
    rw [length_vsub_swap]
    exact length_le_radius_of_sqDist_le zero_le_one (by simpa using atE.unit)
  have t:=length_vsub_triangle (W.V (shellNode e.a)) (event W Z i) (0,0)
  rw [length_vsub_zero,length_vsub_zero,atE.circle] at t
  have top:length (W.V (shellNode e.a))≤((q-1:ℚ):ℝ):=by
    norm_num [B17Unit22.SecondFrontier.boundary,B17Unit22.DeepCircle.Q,q] at t ⊢;linarith only [t,distance]
  have lo:((q-3:ℚ):ℝ)≤length (W.V (shellNode e.a)):=by simpa [shellR] using (ar_radii W M coarse cap e.a).2
  rw [←length_sq];exact ⟨pow_le_pow_left₀ (by norm_num [q]) lo 2,pow_le_pow_left₀ (length_nonneg _) top 2⟩
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.CompleteFrontier
