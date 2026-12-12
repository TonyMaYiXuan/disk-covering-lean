module

public import DiskCovering.N24.Lower.B14.GuardWindows
public import DiskCovering.N24.Lower.B14.Stresses.Catalogue
meta import DiskCovering.N24.Lower.B14.GuardWindows
meta import DiskCovering.N24.Lower.B14.Stresses.Catalogue

@[expose] public section

namespace DiskCovering.N24.Lower.B14.StressTerminal
open DiskCovering.N24.Lower.Minimality (comparisonRadius comparison_lt_quarter)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14.NamedPins DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.StressPacket
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical

theorem tableSize : DiskCovering.N24.Lower.B14.Stresses.checkedRows.val.size=1439 := by native_decide
def row (i : Fin 1439) : DiskCovering.N24.Lower.B14.StressPacket.Row := DiskCovering.N24.Lower.B14.Stresses.checkedRows.val.get (i.cast (Eq.symm tableSize))
theorem ok (i : Fin 1439) : DiskCovering.N24.Lower.B14.StressPacket.check (row i)=true :=
  DiskCovering.N24.Lower.B14.Stresses.checkedRows.property (i.cast (Eq.symm tableSize))

def wheel (first n : ℕ) (h : first+n≤80) : List (Fin 80 × Fin 80) := List.ofFn
  (fun i : Fin n => (⟨first+i.val,by have:=i.isLt; omega⟩,
    ⟨first+(finRotate n i).val,by have:=(finRotate n i).isLt; omega⟩))

theorem anchorWheel : (cycle 24 14).getD []=wheel 24 14 (by decide) := by decide +kernel

def valid (r : DiskCovering.N24.Lower.B14.StressPacket.Row) (k : ℕ) (fs : List ℕ) : Bool :=
  if h : 14+k≤80 then
    (shape r && decide (r.word.length=k ∧ r.rim=wheel 14 k h ∧ r.axes.all (DiskCovering.N24.Lower.B14.GuardWindows.accepts r)=true ∧
      (r.inner=[] ∨ (k=9 ∧ ∀ e∈r.inner,e.1.val=23)))) &&
        (required r).all (fun a=>fs.contains a)
  else false

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)

theorem sound {k : ℕ} (i : Fin 1439) (ks : k=C.rim.size) (hb : D.B=14)
    (hm : D.m=24) (ha : (outerNonowners C).card=0) (hr : D.rho≤comparisonRadius)
    (P : Placement D C) (L : Labels D C P.O P.S) (fs : List ℕ)
    (src : ∀ a∈fs,a∈source D C L) (accept : valid (row i) k fs=true) : False := by
  let r := row i
  change valid r k fs=true at accept
  have lim : 14+k≤80 := by have := C.upper; omega
  simp only [valid,dite_eq_left lim,Bool.and_eq_true,decide_eq_true_eq] at accept
  obtain ⟨⟨form,w,rim,axes,inner⟩,members⟩ := accept
  have original (a) (h : a∈required r) : a∈source D C L := src a (by
    have t := List.all_eq_true.mp members a h
    simpa using t)
  let z := coords P L r
  apply DiskCovering.N24.Lower.B14.PlacedStress.refute D C r.stress (DiskCovering.N24.Lower.B14.StressPacket.checked (ok i)).2 hb hm ha hr P.rev z
    (rods_on_source P L r form original) (units_on_source P L r form)
  · rcases inner with en|⟨nine,tag⟩
    · change ∀ e∈r.inner,_
      rw [en]; simp
    · obtain ⟨v,vd,cv⟩ := deep_origin_rod D (hr.trans_lt comparison_lt_quarter)
      obtain ⟨t,td,et⟩ := L.deep_labels v vd
      have tv : t.val=23 := by have:=t.isLt; omega
      apply origin_on_source P L r form t (by rw [et]; exact cv)
      intro e mem
      exact (tag e mem).trans tv.symm
  · intro a ha
    change a ∈ r.axes.map B16.StressPacket.Axis.span at ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    exact DiskCovering.N24.Lower.B14.GuardWindows.sound P L r hr (rods_on_source P L r form original) t ((DiskCovering.N24.Lower.B14.StressPacket.checked (ok i)).1 t ht)
      (List.all_eq_true.mp axes t ht)
  · change Cycle P.rev z r.rim _ _
    rw [rim]
    subst k
    exact P.rim_cycle z (shell_coords P L r)
  · change 18-r.word.length=18-C.rim.size
    rw [w,ks]
  · change Cycle P.rev z ((cycle 24 14).getD []) _ _
    rw [anchorWheel]
    exact P.anchor_cycle z (anchor_coords P L r)

end
end DiskCovering.N24.Lower.B14.StressTerminal
