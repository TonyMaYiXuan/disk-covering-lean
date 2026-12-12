module

public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord
public import DiskCovering.N30.Lower.Classification.OwnerRealizations

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord
open DiskCovering.Geometry.Basic (length sqNorm)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.OwnerRealizations Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
open B15.PositiveCells.ShellFan (index width)
open scoped BigOperators Fin.NatCast
noncomputable section
open scoped Classical

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (p : DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.Placement)
variable (full : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

def pinIndex (j : Fin 17) : Fin M.diagram.B :=
  (shift M P hk hb p (if p.back then j+1 else j)).cast hb.symm

theorem owner_legs (j : Fin 17) :
    let x:=M.diagram.boundary.switch (pinIndex M P hk hb p j)
    sqNorm x=1 ∧ sqDist x (M.diagram.center (owner M P hk hb p j))≤M.diagram.rho^2 ∧
      sqDist x (M.diagram.center (owner M P hk hb p (j+1)))≤M.diagram.rho^2:=by
  let a:=pinIndex M P hk hb p j
  have next (i : Fin 17) : N D (i.cast hb.symm)=(i+1).cast hb.symm:=by
    rw [show N D (i.cast hb.symm)=finRotate M.diagram.B (i.cast hb.symm) from DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate M.diagram.boundary _]
    apply Fin.ext;simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,hb,Fin.val_add,Fin.val_one]
  have lo : sqDist (M.diagram.boundary.switch a) (M.diagram.center (M.diagram.boundary.owner a))≤M.diagram.rho^2:=(Incident.before a).bound
  have hi : sqDist (M.diagram.boundary.switch a) (M.diagram.center (M.diagram.boundary.owner (N M.diagram a)))≤M.diagram.rho^2:=(Incident.after a).bound
  have unit:=M.diagram.boundary.switch_unit a
  refine ⟨unit,?_⟩
  cases b:p.back
  · have e : (shift M P hk hb p (j+1)).cast hb.symm=N D a:=by
      dsimp only [a,pinIndex,b,Bool.false_eq_true,ite_false];rw [next];simp [shift,b,add_assoc]
    simpa only [owner,e,a,pinIndex,b,Bool.false_eq_true,ite_false] using And.intro lo hi
  · have e : (shift M P hk hb p j).cast hb.symm=N D a:=by
      dsimp only [a,pinIndex,b,ite_true];rw [next]
      apply congrArg (Fin.cast hb.symm)
      simp only [shift,b,ite_true];abel
    simpa only [owner,e,a,pinIndex,b,ite_true] using And.intro hi lo

def location (w : Code) (j : Rim) (t : ℕ) : Fin 17 :=
  walked w j.val+(edgeOffset w j t:Fin 17)

theorem offset_owner {w : Code} (sync : Synchronized M P hk p full w) (few : ears D≤1) (j : Rim)
    {t : ℕ} (fit : t≤widthAt w j) :
    let s:=receiver hk p j
    let k:=nativeSlot p.back (widthAt w j) t
    let y:=shift M P hk hb p (location w j t)
    ∀ h : k<(B15.PositiveCells.ShellFan.star M P full s).length-2,
      y=(Classification.EighteenFan.OuterPairs.site M P full s ⟨k,h⟩).cast hb:=by
  dsimp only
  intro h
  let s:=receiver hk p j
  let k:=nativeSlot p.back (widthAt w j) t
  have kfit : k≤width M P full s:=by rw [←sync.widths];dsimp [k,nativeSlot];split <;> omega
  change shift M P hk hb p (location w j t)=(Classification.EighteenFan.OuterPairs.site M P full s ⟨k,h⟩).cast hb
  rw [serial_cast M P hb full few s k kfit]
  have pos:=align M P hk hb p full w sync few j.val
  rw [Fin.cast_val_eq_self] at pos
  have payment:=read_offset M P hk p full sync j t fit
  have last:=end_cast M P hb full few s
  rw [←sync.steps] at last
  cases b:p.back
  · simp only [b,Bool.false_eq_true,ite_false] at payment
    have kp : k=nativeSlot false (widthAt w j) t:=by dsimp only [k];rw [b]
    rw [←kp] at payment
    simp only [location,shift,b,Bool.false_eq_true,ite_false,←add_assoc] at pos ⊢
    rw [pos,payment];simp [entry,b,s]
  · simp only [b,ite_true] at payment
    have kp : k=nativeSlot true (widthAt w j) t:=by dsimp only [k];rw [b]
    rw [←kp] at payment
    have price : (advance w j:Fin 17)=(B18.Planar.B18Actual.RunGeometry.offset M P full s k:Fin 17)+(edgeOffset w j t:Fin 17):=by
      rw [←Nat.cast_add,payment]
    simp only [shift,b,ite_true] at pos
    have enter : entry M P hk hb p j=(index M P s).cast hb:=by simp [entry,b,s]
    rw [enter] at pos
    rw [last,price] at pos
    simp only [shift,location,b,ite_true]
    calc _=(entry M P hk hb p 0-walked w j.val)-(edgeOffset w j t:Fin 17):=by abel
         _=_:=by rw [pos];abel

def outerPort {w : Code} (sync : Synchronized M P hk p full w) (j : Rim)
    (t : Fin (widthAt w j)) : Port M P full :=
  ⟨receiver hk p j,⟨if p.back then widthAt w j-(t.val+1) else t.val,by
    rw [←sync.widths]
    have ht:=t.isLt
    split <;> omega⟩⟩

theorem outer_original {w : Code} (sync : Synchronized M P hk p full w) (few : ears D≤1) (j : Rim)
    (t : ℕ) (fit : t<widthAt w j) :
    let u:=outerPort M P hk p full sync j ⟨t,fit⟩
    (atom M P full u.1 u.2).val={P.vertex (receiver hk p j),owner M P hk hb p (location w j t),
      owner M P hk hb p (location w j (t+1))}:=by
  dsimp only
  let s:=receiver hk p j
  let wd:=widthAt w j
  let a:=if p.back then wd-(t+1) else t
  have wide : wd=width M P full s:=sync.widths j
  have an : a<width M P full s:=by rw [←wide];dsimp [a];split <;> omega
  let u : Fin (width M P full s):=⟨a,an⟩
  have ownerAt (n : ℕ) (le : n≤wd) (v : Fin ((B15.PositiveCells.ShellFan.star M P full s).length-2))
      (eq : nativeSlot p.back wd n=v.val) :
      owner M P hk hb p (location w j n)=O D (Classification.EighteenFan.OuterPairs.site M P full s v):=by
    have hv : nativeSlot p.back wd n<(B15.PositiveCells.ShellFan.star M P full s).length-2:=eq.trans_lt v.isLt
    have z:=offset_owner M P hk hb p full sync few j le hv
    have e : (⟨nativeSlot p.back wd n,hv⟩ : Fin _)=v:=Fin.ext eq
    rw [owner,z,e];exact congrArg (O D) (Fin.ext rfl)
  let k0 : Fin ((B15.PositiveCells.ShellFan.star M P full s).length-2):=⟨a,by unfold width at an;omega⟩
  let k1 : Fin ((B15.PositiveCells.ShellFan.star M P full s).length-2):=⟨a+1,by unfold width at an;omega⟩
  obtain ⟨orig,_,_⟩:=atom_incidence M P full s u
  change (atom M P full s u).val={P.vertex s,O D (Classification.EighteenFan.OuterPairs.site M P full s k0),O D (Classification.EighteenFan.OuterPairs.site M P full s k1)} at orig
  change (atom M P full s u).val=_
  cases bit:p.back
  · rw [ownerAt t fit.le k0 (by simp [nativeSlot,k0,a,bit]),ownerAt (t+1) fit k1 (by simp [nativeSlot,k1,a,bit])]
    exact orig
  · rw [ownerAt t fit.le k1 (by simp [nativeSlot,k1,a,bit];omega),ownerAt (t+1) fit k0 (by simp [nativeSlot,k0,a,bit])]
    rw [Finset.pair_comm (O D (Classification.EighteenFan.OuterPairs.site M P full s k1))];exact orig

theorem outer_face {w : Code} (sync : Synchronized M P hk p full w) (few : ears D≤1) (j : Rim)
    (t : ℕ) (fit : t<widthAt w j) :
    ∃f : M.diagram.Face,f.val={P.vertex (receiver hk p j),owner M P hk hb p (location w j t),
      owner M P hk hb p (location w j (t+1))} ∧ f∈layer D (Q D) 1:=by
  let u:=outerPort M P hk p full sync j ⟨t,fit⟩
  exact ⟨atom M P full u.1 u.2,outer_original M P hk hb p full sync few j t fit,
    (atom_incidence M P full u.1 u.2).2.1⟩

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
open scoped Classical BigOperators Fin.NatCast
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (p : DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.Placement)
local notation "D" => M.diagram
local notation "o" => owner M P hk hb p
local notation "sh" => fun j=>P.vertex (receiver hk p j)

theorem distinct_owners : Function.Injective o:=by
  intro a b e
  have eq:=congrArg (Fin.cast hb) (M.diagram.boundary.owner_injective e)
  change Fin.cast hb (Fin.cast hb.symm (shift M P hk hb p a))=
    Fin.cast hb (Fin.cast hb.symm (shift M P hk hb p b)) at eq
  have same : shift M P hk hb p a=shift M P hk hb p b:=by simpa only [Fin.cast_cast,Fin.cast_refl,id_eq] using eq
  let origin:=entry M P hk hb p 0
  cases bit:p.back <;> simp only [shift,bit,Bool.false_eq_true,ite_false,ite_true] at same
  · exact add_left_cancel same
  · calc a=origin-(origin-a):=by abel
         _=origin-(origin-b):=congrArg (origin-·) same
         _=b:=by abel

theorem adjacent_owners (i : Fin 17) : VoronoiAdjacent M.diagram.center (o i) (o (i+1)):=by
  let u (k : Fin 17):=(shift M P hk hb p k).cast hb.symm
  have next (k : Fin 17) : M.diagram.boundary.next (k.cast hb.symm)=(k+1).cast hb.symm:=by
    rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate M.diagram.boundary];apply Fin.ext
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,hb,Fin.val_add,Fin.val_one]
  have edge (v : Fin M.diagram.B) : VoronoiAdjacent M.diagram.center (M.diagram.boundary.owner v) (M.diagram.boundary.owner (M.diagram.boundary.next v)) :=
    ⟨M.diagram.boundary.neighbor_labels_ne (by have hh := M.diagram.boundary.seven_le_count M.diagram.normalizedCover M.diagram.rho_half; omega) v,
      M.diagram.boundary.switch v,(M.diagram.boundary.switch_cells v).1,(M.diagram.boundary.switch_cells v).2⟩
  cases bit:p.back
  · have e : M.diagram.boundary.next (u i)=u (i+1):=by dsimp only [u];rw [next];simp [shift,bit,add_assoc]
    have adj:=edge (u i);rw [e] at adj;exact adj
  · have e : M.diagram.boundary.next (u (i+1))=u i:=by
      dsimp only [u];rw [next];apply congrArg (Fin.cast hb.symm);simp only [shift,bit,ite_true];abel
    have adj:=edge (u (i+1));rw [e] at adj;exact adj.symm

variable (full : originalBlock M.root=Q M.diagram)

theorem ear_triangle {w : Code} (sync : Synchronized M P hk p full w) (few : ears D≤1)
    (j : Rim) (a : Fin 3) (mark : w.ear=some (j,a)) :
    let start:=location w j a.val
    ∃f : M.diagram.Face,f.val={o start,o (start+1),o (start+2)} ∧ f∈layer D (Q D) 0:=by
  let start:=location w j a.val
  have cap:=(sync.location j a mark).1
  have fit : a.val<widthAt w j:=by simp [widthAt,fee,mark];omega
  have endAt : location w j (a.val+1)=start+2:=by
    simp [location,start,edgeOffset,mark,Nat.cast_add,add_assoc]
  obtain ⟨g,eq,_⟩:=outer_face M P hk hb p full sync few j a.val fit
  rw [endAt] at eq
  have ne : start≠start+2:=(by decide +kernel : ∀i : Fin 17,i≠i+2) start
  have ab:=adjacent_owners M P hk hb p start
  have bc:=adjacent_owners M P hk hb p (start+1)
  rw [add_assoc,one_add_one_eq_two] at bc
  have ac:=Classification.ShortCaps.original_pair D (f:=g) ((distinct_owners M P hk hb p).ne ne)
    (show o start∈g.val by rw [eq];simp [start]) (show o (start+2)∈g.val by rw [eq];simp)
  obtain ⟨f,orig⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover M.diagram.prepared.private_points ab bc ac.symm
  exact ⟨f,orig,(pure_iff D f).mp (by
    rw [Classification.ShortCaps.IsOwnerFace,orig]
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨M.diagram.boundary.owner_boundary _,M.diagram.boundary.owner_boundary _,M.diagram.boundary.owner_boundary _⟩)⟩

structure Mesh (w : Code) : Prop where
  pins : ∀j : Fin 17,let x:=M.diagram.boundary.switch (pinIndex M P hk hb p j)
    sqNorm x=1 ∧ sqDist x (M.diagram.center (o j))≤M.diagram.rho^2 ∧ sqDist x (M.diagram.center (o (j+1)))≤M.diagram.rho^2
  support : ∀j : Rim,o (walked w (j.val+1))=P.support ((portEquiv p j).cast hk.symm)
  exterior : ∀j : Rim,∀t : ℕ,t<widthAt w j → ∃f : M.diagram.Face,
    f.val={sh j,o (location w j t),o (location w j (t+1))} ∧ f∈layer D (Q D) 1
  ear : ∀j : Rim,∀a : Fin 3,w.ear=some (j,a) → let u:=location w j a.val
    ∃f : M.diagram.Face,f.val={o u,o (u+1),o (u+2)} ∧ f∈layer D (Q D) 0

theorem mesh {w : Code} (sync : Synchronized M P hk p full w) (few : ears D≤1) : Mesh M P hk hb p w:=
  ⟨owner_legs M P hk hb p,collar_owner M P hk hb p full w sync few,
    outer_face M P hk hb p full sync few,ear_triangle M P hk hb p full sync few⟩

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical

/-- The central triangles, exterior faces, marked ear and all seventeen pins use the
same canonical placement of the original diagram. The width bound and ear bound are
consequences of its original area accounts. -/
theorem original_mesh {ρ : ℝ} (M : StrictModel ρ)
    (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=11)
    (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (S : Classification.OriginalShape.Shape M P) :
    ∃ (two : (deepSites M.diagram.center).card=2) (a : Fin P.size) (p : Placement) (w : Code),
      let C:=rebase P a
      Placed (g M C hk two) p ∧
      (triangles (base p.model)).image (Finset.image (name M C hk two p))=
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q M.diagram) ∧
      Synchronized M C hk p whole w ∧ Mesh M C hk hb p w := by
  obtain ⟨two,a,p,places,central⟩:=DeepGeometry.DeepLimits.eleven_chart M P hk hm hb whole S
  have few:=Ears.Two.DoubleEars.eleven_no_two M P whole hm hb hk S
  obtain ⟨w,sync⟩:=physical M (rebase P a) hk p whole hm hb few
  exact ⟨two,a,p,w,places,central,sync,mesh M (rebase P a) hk hb p whole sync few⟩

end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord
