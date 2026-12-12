module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Windows

@[expose] public section

/-! Every normalized shoulder is a switch of the original boundary. Reflection
moves the switch back by one owner. A missing interior incidence can remove
at most one of its two owner rods. -/

namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open K9.Exterior.NineExterior hiding out
open K9.Exterior.NineExterior.WindowFrame K9.Exterior.NineExterior.WindowReplay K9.Exterior.NineExterior.SwitchPaths DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout
open K9.Exterior.SupportOrder.NineExterior
open DoubleFan.Balanced (Anchor Shell Site)

def shellCode (i : Shell) : Site := ⟨15+i.val,by have := i.isLt; omega⟩

theorem decode_shell (i : Shell) : decode (shellCode i)=.shell i := by
  have := i.isLt
  simp [decode,shellCode,show ¬15+i.val<15 by omega,show 15+i.val<23 by omega]

theorem decode_out (i : Anchor) : decode (out i)=.outside i := by simp [decode,out,i.isLt]

noncomputable section

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15}
  {p : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Pattern} (D : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Realized C hB p)

def ix (a : Anchor) := original C hB (image (K9.Exterior.NineExterior.NormalizedWindows.switches D.frame) a)
def x (a : Anchor) := C.boundary.switch (ix D a)

theorem rod (a j : Anchor) (hj : j=a ∨ j=a+1) :
    length (vsub (x D a) (C.center (D.sites (out j))))≤ρ := by
  let M := D.frame
  have coord : M.index j.val=(K9.Exterior.NineExterior.NormalizedWindows.switches M).index a.val ∨
      M.index j.val=((K9.Exterior.NineExterior.NormalizedWindows.switches M).index a.val+1)%15 := by
    have := M.shift.isLt
    have := a.isLt
    rcases hj with rfl | rfl <;> cases hr : M.reversed <;>
      simp [K9.Exterior.NineExterior.NormalizedWindows.switches,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hr,Fin.val_add] <;> omega
  have hs := (DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover (ix D a)
  rw [D.owners]
  apply length_le_radius_of_sqDist_le C.cover.1
  rcases coord with t | t
  · have ident : Fin.cast hB.symm (⟨D.frame.index j.val,D.frame.index_lt _⟩ : Anchor)=ix D a :=
      Fin.ext t
    rw [ident]
    exact hs.1
  · have ident : Fin.cast hB.symm (⟨D.frame.index j.val,D.frame.index_lt _⟩ : Anchor)=
        C.boundary.next (ix D a) := by
      apply Fin.ext
      simpa only [ix,original,image,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,
        Fin.val_cast,Fin.val_mk,hB,M] using t
    rw [ident]
    exact hs.2

theorem distance {i j : Site} (h : p.edge i j=true) :
    length (vsub (C.center (D.sites i)) (C.center (D.sites j)))≤2*ρ := by
  rcases D.edges _ _ h with same | e
  · rw [same]
    simpa [length,sqNorm,vsub] using (show (0:ℝ)≤2*ρ by linarith only [C.cover.1])
  · exact DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length C.cover e

theorem shoulder_owner (i : Shell) (a : Anchor) (hw : p.word i≤4) (h : sees p.word i a=true) :
    p.onFan i a=true ∨ p.onFan i (a+1)=true := by
  let u := left p.word i
  have cond : a+1=u ∨ K9.Exterior.SupportOrder.NineExterior.Arc.position u a≤p.word i := of_decide_eq_true h
  have first : p.onFan i u=true := by simp [Layout.Pattern.onFan,u]
  rcases cond with he | he
  · right; rwa [he]
  by_cases yes : p.onFan i a=true
  · exact Or.inl yes
  right
  have notEnd : a≠right p.word i := by
    intro hv; exact yes (by simp [Layout.Pattern.onFan,hv])
  have marked : p.marked=some a := by
    by_contra hm
    exact yes (decide_eq_true (Or.inr (Or.inr ⟨he,hm⟩)))
  have au := a.isLt
  have uu := u.isLt
  have hww : p.word i<15 := by omega
  have step : K9.Exterior.SupportOrder.NineExterior.Arc.position u (a+1)≤p.word i := by
    have neq : a.val≠(u.val+p.word i)%15 := by
      intro eqn; apply notEnd; apply Fin.ext
      simpa only [right,u,Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt hww] using eqn
    simp only [K9.Exterior.SupportOrder.NineExterior.Arc.position,Fin.val_add] at he ⊢
    change (a.val+15-u.val)%15≤p.word i at he
    change ((a.val+1)%15+15-u.val)%15≤p.word i
    omega
  apply decide_eq_true
  exact Or.inr (Or.inr ⟨step,by simp [marked]⟩)

theorem shoulder (i : Shell) (a : Anchor) (hw : p.word i≤4) (h : sees p.word i a=true) :
    length (vsub (x D a) (C.center (D.sites (shellCode i))))≤3*ρ := by
  have pay (j : Anchor) (near : j=a ∨ j=a+1) (adj : p.onFan i j=true) :
      length (vsub (x D a) (C.center (D.sites (shellCode i))))≤3*ρ := by
    have s := distance D (i:=out j) (j:=shellCode i)
      (by simp [Layout.Pattern.edge,decode_out,decode_shell,adj])
    have q := rod D a j near
    have t := length_vsub_triangle (x D a) (C.center (D.sites (out j))) (C.center (D.sites (shellCode i)))
    linarith only [s,q,t]
  rcases shoulder_owner i a hw h with u | v
  · exact pay a (Or.inl rfl) u
  · exact pay (a+1) (Or.inr rfl) v

theorem short_upper (k : Fin 4) (a b : Anchor) (paid : fits a b k=true)
    (near : length (vsub (x D a) (x D b))≤2*((k.val+1 : Nat):ℝ)*ρ) :
    gap (K9.Exterior.NineExterior.NormalizedWindows.angles C hB D.frame) a b≤(ticks k : ℝ) := by
  let M := K9.Exterior.NineExterior.NormalizedWindows.switches D.frame
  let l := original C hB (start M a b)
  let r := original C hB (stop M a b)
  have dist : length (vsub (C.boundary.switch l) (C.boundary.switch r))≤2*((k.val+1 : Nat):ℝ)*ρ := by
    cases h : M.reversed
    · simpa only [l,r,start,stop,h,Bool.false_eq_true,ite_false,x,ix,M] using near
    · simpa only [l,r,start,stop,h,ite_true,x,ix,M] using
        (show length (vsub (x D b) (x D a))≤_ by rw [length_vsub_swap]; exact near)
  have narrow := angular_gap C k l r (turn_cos C l r) dist
  have price : (width a b : ℝ)*(ticks 0 : ℝ)+(ticks k : ℝ)≤(scale : ℝ) := by
    exact_mod_cast (of_decide_eq_true paid : (width a b : Int)*ticks 0+ticks k≤scale)
  rw [ticks_eq,ticks_eq] at price
  have ww : width l r=width a b := by
    simpa only [l,r,width,original,Fin.val_cast,hB] using width_change M a b
  have high := turn_le C l r
  rw [ww] at high
  rw [K9.Exterior.NineExterior.NormalizedWindows.gap_original,ticks_eq]
  apply mul_le_mul_of_nonneg_left _ (show (0:ℝ)≤(scale:ℝ) by norm_num [scale])
  rcases narrow with low | high'
  · exact low.le
  · norm_num [scale] at price
    change turn C l r≤_
    nlinarith only [high,high',price]

include D in
def physical (short : ∀i,p.word i≤4) : Bounds p.word p.marked := by
  refine ⟨K9.Exterior.NineExterior.NormalizedWindows.angles C hB D.frame,K9.Exterior.NineExterior.NormalizedWindows.gap_nonneg C hB D.frame,?_,?_,?_,?_⟩
  · intro a
    let M := K9.Exterior.NineExterior.NormalizedWindows.switches D.frame
    let l := original C hB (start M a (a+1))
    let r := original C hB (stop M a (a+1))
    have unit : width a (a+1)=1 := by
      have := a.isLt
      simp only [width,Fin.val_add]
      split_ifs <;> omega
    have ww : width l r=1 := by
      simpa only [l,r,width,original,Fin.val_cast,hB] using (width_change M a (a+1)).trans unit
    rw [K9.Exterior.NineExterior.NormalizedWindows.gap_original,ticks_eq]
    apply mul_le_mul_of_nonneg_left _ (show (0:ℝ)≤(scale:ℝ) by norm_num [scale])
    simpa only [ww,Nat.cast_one,one_mul] using turn_le C l r
  · intro a b i paid u v
    apply short_upper D 2 a b paid
    have l := shoulder D i a (short i) u
    have r := shoulder D i b (short i) v
    have t := length_vsub_triangle (x D a) (C.center (D.sites (shellCode i))) (x D b)
    rw [length_vsub_swap (C.center (D.sites (shellCode i))) (x D b)] at t
    norm_num
    linarith only [l,r,t]
  · intro a b i j paid adj u v
    apply short_upper D 3 a b paid
    have l := shoulder D i a (short i) u
    have r := shoulder D j b (short j) v
    have mid := distance D (i:=shellCode i) (j:=shellCode j) (by
      simp only [Layout.Pattern.edge,decode_shell]
      apply Bool.or_eq_true_iff.mpr
      exact Or.inr (decide_eq_true (adj.imp Eq.symm Eq.symm)))
    let center := fun k=>C.center (D.sites (shellCode k))
    have t := length_vsub_triangle (x D a) (center i) (x D b)
    have q := length_vsub_triangle (center i) (center j) (x D b)
    rw [length_vsub_swap (center j) (x D b)] at q
    dsimp only [center] at t q
    norm_num
    linarith only [l,r,mid,t,q]
  · intro a b paid mark eqn
    subst b
    apply short_upper D 1 _ _ paid
    let l := a+1
    let r := a+3
    have left := rod D a l (Or.inr rfl)
    have right := rod D r r (Or.inl rfl)
    have middle := distance D (i:=out l) (j:=out r) (by
      simp only [Layout.Pattern.edge,decode_out,Layout.Pattern.ownerEdge]
      apply Bool.or_eq_true_iff.mpr
      right; apply decide_eq_true
      exact Or.inr (Or.inr (Or.inl ⟨by simpa [l,show (a+1)+1=a+2 by abel] using mark,
        by dsimp [r,l]; abel⟩)))
    have t := length_vsub_triangle (x D a) (C.center (D.sites (out l))) (x D r)
    have q := length_vsub_triangle (C.center (D.sites (out l))) (C.center (D.sites (out r))) (x D r)
    rw [length_vsub_swap (C.center (D.sites (out r))) (x D r)] at q
    norm_num
    linarith only [left,right,middle,t,q]

end
end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows
