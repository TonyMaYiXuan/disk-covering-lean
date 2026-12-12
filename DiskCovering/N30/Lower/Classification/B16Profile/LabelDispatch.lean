module

public import DiskCovering.N30.Lower.Classification.B16Profile.LabelLedger
public import DiskCovering.N30.Lower.Classification.B16Profile.LabelPrices
public import DiskCovering.N30.Lower.Classification.B16Profile.EightFive

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelDispatch
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelLedger DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelPrices
open scoped Classical BigOperators
noncomputable section

/-- Assign coefficients to named physical sites; the coefficient anywhere else
is irrelevant because the label sum ranges only over the three deep sites. -/
def pick {α : Type} [DecidableEq α] (x y : α) (a b c : ℝ) (v : α) :=
  if v=x then a else if v=y then b else c

theorem select {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {x y z : Fin D.m}
    {a b c A B C : ℝ} (deep : deepSites D.center={x,y,z}) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (I : PairPaid a A) (J : PairPaid b B) (K : PairPaid c C) :
    Joint D (pick x y a b c) (pick x y A B C) := by
  intro v h
  rw [deep] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · simpa [pick,PairPaid] using I
  · simpa [pick,xy.symm,PairPaid] using J
  · simpa [pick,xz.symm,yz.symm,PairPaid] using K

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem excludes {kx ky kz : ℕ} (T : Row kx ky kz) (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) (free : shellTriangles M.diagram=∅)
    {x y z : Fin M.diagram.m} (deep : deepSites M.diagram.center={x,y,z}) (xz : x≠z)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (no : ¬VoronoiAdjacent M.diagram.center x z)
    (fx : (neighbors M.diagram.center x).card=kx) (fy : (neighbors M.diagram.center y).card=ky)
    (fz : (neighbors M.diagram.center z).card=kz) : False := by
  let D:=M.diagram
  let w:=pick x y T.wx T.wy T.wz
  let A:=pick x y T.ax T.ay T.az
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have dt:=fun v (hv : v∈deepSites D.center)=>DiskCovering.N30.Lower.Classification.FourStar.five_le D hv hn (Or.inl hb) hU
  have k1 : 2≤kx:=by have h:=dt x (by rw [deep]; simp); dsimp only [D] at h; omega
  have k2 : 4≤ky:=by have h:=dt y (by rw [deep]; simp); dsimp only [D] at h; omega
  have k3 : 2≤kz:=by have h:=dt z (by rw [deep]; simp); dsimp only [D] at h; omega
  have pair:=select D deep xy.1 xz yz.1 T.px T.py T.pz
  have charge:=zero_path M P hn hb whole hk free deep xz xy yz no w A T.dxy T.dyz pair
    (by intro f a b; simpa [w,pick,xy.1.symm] using T.xy D hU.le xy.1 f a b)
    (by intro f a b; simpa [w,pick,xy.1.symm,xz.symm,yz.1.symm] using T.yz D hU.le yz.1 f a b)
  apply DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelBalance.contradiction M P hn hb whole charge
  simp only [fx,fy,fz,Nat.cast_sub k1,Nat.cast_sub k2,Nat.cast_sub k3,Nat.cast_ofNat]
  simp [deep,w,A,pick,xy.1,xy.1.symm,xz,xz.symm,yz.1,yz.1.symm]
  linarith only [T.strict]

/-- On a true path the one-ear case and every zero-ear degree triple with a
five-valent site are excluded. All three physical deep degrees therefore equal six. -/
theorem path_six (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10) {x y z : Fin M.diagram.m}
    (deep : deepSites M.diagram.center={x,y,z}) (xz : x≠z)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (no : ¬VoronoiAdjacent M.diagram.center x z) :
    shellTriangles M.diagram=∅ ∧ (neighbors M.diagram.center x).card=6 ∧
      (neighbors M.diagram.center y).card=6 ∧ (neighbors M.diagram.center z).card=6 := by
  let D:=M.diagram
  let k:=fun a=>(neighbors D.center a).card
  have dx : x∈deepSites D.center:=by rw [deep]; simp
  have dy : y∈deepSites D.center:=by rw [deep]; simp
  have dz : z∈deepSites D.center:=by rw [deep]; simp
  have bound (v) (h : v∈deepSites D.center) : 5≤k v ∧ k v≤7:=
    ⟨DiskCovering.N30.Lower.Classification.FourStar.five_le D h hn (Or.inl hb) (D.rho_lt.trans radius_lt_upperRadius),DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.EightFive.seven_max M hn hb h⟩
  have xb:=bound x dx; have yb:=bound y dy; have zb:=bound z dz
  have cap:=at_most_one_shell M hn hb
  have zero : (shellTriangles D).card=0:=by
    by_contra! pos
    exact DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.impossible M P hn hb whole hk (by dsimp only [D] at pos; omega) deep xz xy yz no
  have f0:=Finset.card_eq_zero.mp zero
  have rim:=(DiskCovering.N30.Lower.Classification.OriginalShape.exists_shape M (by omega) (by omega) (by omega))
  obtain ⟨P',S⟩:=rim
  have eq:=P'.size_eq_shell_card.trans P.size_eq_shell_card.symm
  have count:=owner_partition D
  change D.B+(Q M.diagram).card=D.m at count
  rw [←whole] at count
  have cf : (layer D (Q D) 3).card=14:=by
    rw [core_card,←whole]
    have f:=S.faces
    dsimp only [D] at count ⊢
    omega
  have edges : edgeCount D x y z=2:=by dsimp only [D]; simp [edgeCount,xy,yz,no]
  have sum:=triple_census D xy.1 xz yz.1 deep
  rw [zero,cf,edges] at sum
  change 0+k x+k y+k z+(if (2:ℕ)=3 then 1 else 0)=14+2*2 at sum
  have left {a b c : ℕ} (T : Row a b c) (h : k x=a ∧ k y=b ∧ k z=c) : False:=
    excludes M P T hn hb whole hk f0 deep xz xy yz no h.1 h.2.1 h.2.2
  have rev : deepSites D.center={z,y,x}:=by rw [deep]; ext u; simp [or_comm,or_left_comm]
  have right {a b c : ℕ} (T : Row a b c) (h : k z=a ∧ k y=b ∧ k x=c) : False:=
    excludes M P T hn hb whole hk f0 rev xz.symm yz.symm xy.symm (fun h=>no h.symm) h.1 h.2.1 h.2.2
  have L₁:=left row567; have L₂:=left row576; have L₃:=left row657
  have R₁:=right row567; have R₂:=right row576; have R₃:=right row657
  have hsum : k x + k y + k z = 18 := by
    have : (if (2:ℕ)=3 then (1:ℕ) else 0) = 0 := rfl
    rw [this] at sum; omega
  have h6 : k x = 6 ∧ k y = 6 ∧ k z = 6 := by
    have hx : k x = 5 ∨ k x = 6 ∨ k x = 7 := by omega
    have hy : k y = 5 ∨ k y = 6 ∨ k y = 7 := by omega
    rcases hx with h1|h1|h1 <;> rcases hy with h2|h2|h2
    · exfalso; exact absurd (by omega : k z = 8) (by omega)
    · exact False.elim (L₁ ⟨h1, h2, by omega⟩)
    · exact False.elim (L₂ ⟨h1, h2, by omega⟩)
    · exact False.elim (L₃ ⟨h1, h2, by omega⟩)
    · exact ⟨h1, h2, by omega⟩
    · exact False.elim (R₂ ⟨by omega, h2, h1⟩)
    · exact False.elim (R₃ ⟨by omega, h2, h1⟩)
    · exact False.elim (R₁ ⟨by omega, h2, h1⟩)
    · exfalso; exact absurd (by omega : k z = 4) (by omega)
  exact ⟨f0, h6⟩

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelDispatch
