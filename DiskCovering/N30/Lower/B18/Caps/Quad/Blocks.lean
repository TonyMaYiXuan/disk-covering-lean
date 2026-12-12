module

public import DiskCovering.N30.Lower.B18.Caps.Quad.Cut

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadBlocks

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.ShortSeparator
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan Fin.NatCast
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (whole : originalBlock M.root=Q M.diagram)
local notation "W" => Planar.B18Actual.RunGeometry.walked M P whole
local notation "V" => fun j=>Planar.B18Actual.RunGeometry.steps M P whole (shellAt M P j)

theorem next (j : Nat) : W (j+1)=W j+V j:=Finset.sum_range_succ _ _
theorem increasing {i j : Nat} (h : i≤j) : W i≤W j:=by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intros;omega

theorem full (mix : Classification.ShortCaps.MixedSpan D) : W P.size=M.diagram.B:=by
  let : NeZero P.size:=⟨by have:=P.size_ge_three;omega⟩
  have s : (∑ t : Fin P.size,Planar.B18Actual.RunGeometry.steps M P whole t)=M.diagram.B:=by
    simpa only [Planar.B18Actual.RunGeometry.sum_steps] using (Classification.EighteenFan.OuterPairs.runs_of_span M P whole mix).total
  have fold (j : Nat) : shellAt M P j=(↑j:Fin P.size):=by apply Fin.ext;simp [shellAt,Fin.val_natCast]
  unfold Planar.B18Actual.RunGeometry.walked
  simp_rw [fold]
  rw [←Fin.sum_univ_eq_sum_range]
  simpa only [Fin.cast_val_eq_self] using s

theorem period (mix : Classification.ShortCaps.MixedSpan D) (j : Nat) : W (P.size+j)=M.diagram.B+W j:=by
  have link (u : Nat) : shellAt M P (P.size+u)=shellAt M P u:=by
    apply Fin.ext;simp [shellAt]
  simp only [Planar.B18Actual.RunGeometry.walked,Finset.sum_range_add,link]
  rw [show (∑ i∈Finset.range P.size,Planar.B18Actual.RunGeometry.steps M P whole (shellAt M P i))=M.diagram.B from full M P whole mix]

def block (j : Nat) := Classification.ShortCaps.steps D (K10.B18Actual.TenCollar.ownerAt M P (W j)) (V j)
theorem block_period (mix : Classification.ShortCaps.MixedSpan D) (j : Nat) : block M P whole (P.size+j)=block M P whole j := by
  have site : shellAt M P (P.size+j)=shellAt M P j:=by apply Fin.ext;simp [shellAt]
  have shift : K10.B18Actual.TenCollar.ownerAt M P (M.diagram.B+W j)=K10.B18Actual.TenCollar.ownerAt M P (W j):=by
    apply Fin.ext
    simp only [K10.B18Actual.TenCollar.ownerAt,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
    rw [show (Planar.B18Actual.RunGeometry.origin M P).val+(M.diagram.B+W j)=M.diagram.B+((Planar.B18Actual.RunGeometry.origin M P).val+W j) by omega]
    exact Nat.add_mod_left _ _
  simp only [block,site,period M P whole mix,shift]

private theorem separate (mix : Classification.ShortCaps.MixedSpan D) {i j : Nat} (ord : i<j) (sj : j<P.size) :
    Disjoint (block M P whole i) (block M P whole j) := by
  apply Finset.disjoint_left.mpr
  intro x h1 h2
  obtain ⟨a,ha,eq⟩:=Finset.mem_image.mp h1
  obtain ⟨b,hb,eq'⟩:=Finset.mem_image.mp h2
  have lower:=increasing M P whole (i:=i+1) (j:=j) (by omega)
  have upper:=increasing M P whole (i:=j+1) (j:=P.size) (by omega)
  rw [next] at lower upper
  rw [full M P whole mix] at upper
  have ai:=Finset.mem_range.mp ha
  have bj:=Finset.mem_range.mp hb
  have same : path D (Planar.B18Actual.RunGeometry.origin M P) (W i+a)=path D (Planar.B18Actual.RunGeometry.origin M P) (W j+b):=by
    simpa only [K10.B18Actual.TenCollar.ownerAt,path_add] using eq.trans eq'.symm
  have bad:=Classification.ShortCaps.path_injOn D (Planar.B18Actual.RunGeometry.origin M P) le_rfl
    (Finset.mem_range.mpr (by omega : W i+a<M.diagram.B)) (Finset.mem_range.mpr (by omega : W j+b<M.diagram.B)) same
  omega

theorem blocks_disjoint (mix : Classification.ShortCaps.MixedSpan D) {n : Nat} [NeZero n] (hk : P.size=n)
    {p q : Fin n} (diff : p≠q) : Disjoint (block M P whole p.val) (block M P whole q.val) := by
  rcases lt_or_gt_of_ne (show p.val≠q.val from fun h=>diff (Fin.ext h)) with ord|ord
  · exact separate M P whole mix ord (hk.symm ▸ q.isLt)
  · exact (separate M P whole mix ord (hk.symm ▸ p.isLt)).symm

private theorem normalize (mix : Classification.ShortCaps.MixedSpan D) {n : Nat} [NeZero n] (hk : P.size=n)
    (p : Fin n) {k : Nat} (small : k<n) : block M P whole (p.val+k)=block M P whole (p+(↑k:Fin n)).val := by
  have val : (p+(↑k:Fin n)).val=(p.val+k)%n:=by simp [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
  rw [val]
  by_cases hi : p.val+k<n
  · rw [Nat.mod_eq_of_lt hi]
  · have off : p.val+k-n<n:=by have:=p.isLt;omega
    have shift : p.val+k=P.size+(p.val+k-n):=by omega
    have mod : (p.val+k)%n=p.val+k-n:=by
      conv_lhs => rw [shift,hk,Nat.add_mod,Nat.mod_self,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt off]
    exact (congrArg (block M P whole) shift).trans
      ((block_period M P whole mix _).trans (congrArg (block M P whole) mod.symm))

theorem two_blocks (mix : Classification.ShortCaps.MixedSpan D) {n : Nat} [NeZero n] (hk : P.size=n) (p : Fin n) :
    Classification.ShortCaps.steps D (DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.start M P whole p) (DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.span M P whole p)=
      block M P whole (p+1).val ∪ block M P whole (p+2).val := by
  have n3 : 3≤n:=hk ▸ P.size_ge_three
  have fst:=normalize M P whole mix hk p (k:=1) (by omega)
  have snd:=normalize M P whole mix hk p (k:=2) (by omega)
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at fst snd
  rw [←fst,←snd]
  let l:=V (p.val+1)
  let r:=V (p.val+2)
  let a:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.start M P whole p
  have stop : path D a l=K10.B18Actual.TenCollar.ownerAt M P (W (p.val+2)):=by
    change path D (path D (Planar.B18Actual.RunGeometry.origin M P) (W (p.val+1))) l=path D (Planar.B18Actual.RunGeometry.origin M P) (W (p.val+1+1))
    dsimp only [l]
    rw [path_add,←next M P whole]
  change (Finset.range (l+r)).image (path D a)=(Finset.range l).image (path D a) ∪
    (Finset.range r).image (path D (K10.B18Actual.TenCollar.ownerAt M P (W (p.val+2))))
  rw [←stop]
  ext o
  simp only [Finset.mem_image,Finset.mem_range,Finset.mem_union]
  constructor
  · rintro ⟨z,hz,eq⟩
    by_cases c : z<l
    · exact Or.inl ⟨z,c,eq⟩
    · refine Or.inr ⟨z-l,by omega,?_⟩
      rw [path_add,show l+(z-l)=z by omega];exact eq
  · rintro (⟨j,h,e⟩|⟨j,h,e⟩)
    · exact ⟨j,by omega,e⟩
    · exact ⟨l+j,by omega,(path_add M a l j).symm.trans e⟩

end
end DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadBlocks
