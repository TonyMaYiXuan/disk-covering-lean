module

public import DiskCovering.N29.Lower.B16.K10.SectorCuts
meta import DiskCovering.N29.Lower.B16.K10.SectorCuts

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (two)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes Triangle integral edgeValue)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.Energy.Schur.Exact.HermitianSchur Fin.NatCast
open scoped BigOperators Classical
def bridgeNode (u : GSite) : Node := if h:u.val<10 then shell ⟨u.val,h⟩ else owner ⟨(u.val-13)%16,by omega⟩
set_option maxHeartbeats 2000000 in
theorem ear_charts : ∀(e : Family) (j : Shell),
    edgesOf (linkNodes (word e) j)=
      (edgesOf (earLink (word e) j)).map (Prod.map bridgeNode bridgeNode) ∧
    (∀uv∈edgesOf (earLink (word e) j),(uv.1.val<10 ∨ 13≤uv.1.val) ∧ (uv.2.val<10 ∨ 13≤uv.2.val)) ∧
    earLoss (word e) j≤loss ((word e).getD j.val 0+3) := by native_decide

noncomputable section
variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl} {R : SectorRoute D Q W L}
theorem owner_loss (S : Selected R) (Z : Actual S) (P : ShellPatch (positiveOwners d) Q D.labels.1) (ten : P.size=10)
    (A : Full D Q v o) (M : CappedMinimum 29 n r d) (hn : n=29) (auto : Autonomous d mark r D.labels Q)
    (none : ∀t∈D.labels.1,¬t⊆positiveOwners d) :
    poly (Z.z∘owner) ≤ ((40*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-(S.layout.ears.map (earLoss S.sheet.word)).sum:ℚ):ℝ)*r^2 := by
  let G:=S.layout.ears.toFinset.image (tipLabel R)
  have bank:=grade_general 1 D.labels.1 G M R.orientation R.positive (fun _ h=>h) (by
    intro i m;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp m;exact ⟨tip_no R auto j,fun _ h _=>h⟩)
    (fun _ ht=>single_ear S A auto M ht)
  rw [Finset.sum_image (tip_inj R).injOn] at bank
  have source:=S.sites.1
  have lower (j) (mem : j∈S.layout.ears.toFinset) :
      (earLoss S.sheet.word j:ℝ)≤(loss ((D.labels.1.filter (fun t=>tipLabel R j∈t)).card):ℝ) := by
    rw [tip_degree S P ten A auto none (S.sites.2.1 _ (List.mem_toFinset.mp mem)),source]
    exact_mod_cast (ear_charts S.family j).2.2
  have sum:=Finset.sum_le_sum lower
  have mod : (∑j∈S.layout.ears.toFinset,(earLoss S.sheet.word j:ℝ))=((S.layout.ears.map (earLoss S.sheet.word)).sum:ℚ) := by
    rw [List.sum_toFinset _ S.fees.2.2.1,Rat.cast_list_sum,List.map_map]
    rfl
  rw [mod] at sum
  have forty : D.labels.1.card=40 := by have h:=D.incidences.face_count;omega
  rw [forty,DiskCovering.N29.Lower.Classification.OriginalArea.raw_stokes,←outer_id W Z.toFrame] at bank
  have paid:=mul_le_mul_of_nonneg_right sum (sq_nonneg r)
  rw [Rat.cast_sub,Rat.cast_mul]
  norm_num only [Rat.cast_ofNat,Rat.cast_one,Nat.cast_ofNat,one_mul] at bank ⊢
  linarith only [bank,paid]

theorem link_loss (S : Selected R) (Z : Actual S) (P : ShellPatch (positiveOwners d) Q D.labels.1) (ten : P.size=10)
    (A : Full D Q v o) (M : CappedMinimum 29 n r d) (auto : Autonomous d mark r D.labels Q)
    (none : ∀t∈D.labels.1,¬t⊆positiveOwners d) {j : Shell} (used:j∈S.layout.ears)
    (mode : S.sheet.word.getD j.val 0=1 ∨ S.sheet.word.getD j.val 0=2) :
    polygonAt Z.z (linkNodes S.sheet.word j) ≤ (linkRate S.sheet.word j:ℝ)*r^2 := by
  let w:=word S.family
  let faces:=starLink w j
  let src:=fun t : GFace=>(nodes t).image R.go
  let Fs:=D.labels.1.filter (fun t=>tipLabel R j∈t)
  have wp:=S.sites.1
  have used':=S.sites.2.1 _ used
  have measured:=R.full_set A auto M S.family S.whole
  have hit (t) (ht : t∈faces) : src t∈Fs := by
    have tab:=(annular_books S.family).2.2.2.1 j
    have seen : nodes t∈(body w j).map nodes := tab.1.mem_iff.mpr (List.mem_map_of_mem ht)
    obtain ⟨u,hu,eq⟩:=List.mem_map.mp seen
    have actual : u∈allFaces w R.model := by
      rcases List.mem_cons.mp hu with rfl|ann
      · exact List.mem_append_left _ (List.mem_map_of_mem ((topology R).1 j used'))
      · exact List.mem_append_right _ (List.mem_filter.mp ann).1
    have orig := List.mem_toFinset.mpr (List.mem_map_of_mem (f := src) actual)
    rw [measured] at orig
    have node : gcore (shell13 j)∈nodes t := by
      obtain ⟨e,_,rfl⟩:=List.mem_map.mp ht;simp [nodes]
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · simpa only [src,eq] using orig
    · change R.relabel (shell13 j)∈(nodes t).image R.go
      rw [←R.go_core]
      exact Finset.mem_image_of_mem _ node
  have ds : (faces.map src).Nodup := by
    simpa [faces,src,w,List.map_map,Function.comp_def] using ((outerTopology S.family j).1.map (Finset.image_injective (R.injective auto)))
  have subset : (faces.map src).toFinset⊆Fs := by
    intro f hf;obtain ⟨t,ht,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hf);exact hit t ht
  have free (f) (m:f∈Fs) : 0≤DiskCovering.N29.Lower.Classification.OriginalArea.raw R.orientation d f := by
    rw [DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left (Finset.mem_filter.mp m).1];exact div_nonneg (R.positive _).le (by norm_num)
  have under:=(Finset.sum_le_sum_of_subset_of_nonneg subset (fun f h _=>free f h) :
    ∑ f∈(faces.map src).toFinset,DiskCovering.N29.Lower.Classification.OriginalArea.raw R.orientation d f ≤∑ f∈Fs,DiskCovering.N29.Lower.Classification.OriginalArea.raw R.orientation d f)
  have terms {l : List GFace} (mem : ∀t∈l,t∈faces) :
      (l.map (value R.pt)).sum≤(l.map (fun t=>DiskCovering.N29.Lower.Classification.OriginalArea.raw R.orientation d (src t))).sum := by
    induction l with
    | nil=>simp
    | cons u us ih=>
      have amt:=value_abs R.orientation R.positive R.go (flip R.route R.flip) u (Finset.mem_filter.mp (hit u (mem u (by simp)))).1
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add ((le_abs_self _).trans_eq amt) (ih (fun t ht=>mem _ (List.mem_cons_of_mem _ ht)))
  have ceiling:=terms (l:=faces) (fun _ h=>h)
  rw [List.sum_toFinset _ ds,List.map_map] at under
  have total:=ceiling.trans under
  rw [chain_sum (outerTopology S.family j).2] at total
  have physical (i : GSite) (h:i.val<10 ∨ 13≤ i.val) : Z.z (bridgeNode i)=R.pt i := by
    rcases h with h|h
    · let j : Shell:=⟨i.val,h⟩
      have eq:i=gcore (shell13 j):=Fin.ext rfl
      have site : bridgeNode i = shell j := by
        rw [bridgeNode,dite_eq_left h]
      rw [site,eq,R.pt_shell,R.frame.shellAt]
      exact Z.shellAt j
    · let k : Hand:=⟨i.val-13,by omega⟩
      have eq:i=gowner k:=by ext;dsimp [gowner,k];omega
      have site : bridgeNode i = owner k := by
        rw [bridgeNode,dite_eq_right (by omega)]
        congr 1
        apply Fin.ext
        exact Nat.mod_eq_of_lt k.isLt
      rw [site,eq,R.pt_owner,R.frame.ownerAt]
      exact Z.ownerAt k
  have link : polygonAt Z.z (linkNodes S.sheet.word j)=loopValue R.pt (earLink w j) := by
    rw [wp]
    change ((edgesOf _).map _).sum=_
    rw [(ear_charts S.family j).1,List.map_map]
    apply congrArg List.sum;apply List.map_congr_left
    intro e he;have ends:=(ear_charts S.family j).2.1 e he
    dsimp [edgeValue];rw [physical _ ends.1,physical _ ends.2]
  rw [link]
  apply total.trans
  have sz:=tip_degree S P ten A auto none used'
  have degree:=(original_degree D (tip_no R auto j)).2
  rw [←wp] at sz
  rcases mode with one|two
  · have four : Fs.card=4 := by
      rw [one] at sz
      exact sz
    rw [linkRate,ite_eq_left one]
    simpa only [Rat.cast_ofNat] using DiskCovering.N29.Lower.Classification.FourLink.star D M R.orientation (tip_no R auto j) (degree.symm.trans four)
  · have five : Fs.card=5 := by
      rw [two] at sz
      exact sz
    have notOne : S.sheet.word.getD j.val 0 ≠ 1 := by omega
    rw [linkRate,ite_eq_right notOne]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using five_star (tip_no R auto j) M R.orientation R.positive five
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
