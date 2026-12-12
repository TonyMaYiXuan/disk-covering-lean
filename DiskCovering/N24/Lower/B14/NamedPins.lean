module

public import DiskCovering.N24.Lower.B14.RingPlacement

@[expose] public section

namespace DiskCovering.N24.Lower.B14.NamedPins
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N24.Lower.Exact.Kernels.SignedBudget DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.PlacedStress B16.StressPacket
open scoped Classical
noncomputable section

structure Key where
  a : Fin 24
  b : Fin 24
  c : Fin 24
  deriving DecidableEq

def Key.code (x : Key) := tripleCode x.a x.b x.c

def center? (i : V) : Option (Fin 24) :=
  if h : i.val<24 then some ⟨i.val,h⟩ else none

/-- A witness lookup uses one actual key even if another group names the
same witness. The finitary shape check verifies every priced site against
that common key. -/
def keyAt (r : DiskCovering.N24.Lower.B14.StressPacket.Row) (w : V) : Option Key := do
  let g ← r.groups.find? (fun a => a.witness==w)
  let [a,b,c] := g.prices | none
  let x ← center? a.1
  let y ← center? b.1
  let z ← center? c.1
  if x<y ∧ y<z then return ⟨x,y,z⟩ else none

def groupKey (r : DiskCovering.N24.Lower.B14.StressPacket.Row) (g : Group 80) : Option Key :=
  if g.witness.val<38 then none else keyAt r g.witness

def required (r : DiskCovering.N24.Lower.B14.StressPacket.Row) := (r.groups.filterMap (groupKey r)).map Key.code

def groupOK (r : DiskCovering.N24.Lower.B14.StressPacket.Row) (g : Group 80) : Bool :=
  if g.witness.val<38 then
    let i := g.witness.val-24
    decide (24≤g.witness.val ∧ ∀ e∈g.prices,e.1.val=i ∨ e.1.val=(i+1)%14)
  else match keyAt r g.witness with
    | none => false
    | some k => decide (∀ e∈g.prices,e.1.val=k.a.val ∨ e.1.val=k.b.val ∨ e.1.val=k.c.val)

def shape (r : DiskCovering.N24.Lower.B14.StressPacket.Row) : Bool :=
  r.groups.all (groupOK r) && decide ((∀ e∈r.units,24≤e.1.val ∧ e.1.val<38) ∧
    (∀ e∈r.inner,e.1.val<24))

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}
    (P : Placement D C) (L : Labels D C P.O P.S)

def present (k : Key) := ∃ f : VoronoiFace D.center,f.val={L.site k.a,L.site k.b,L.site k.c}

theorem present_of_key (k : Key) (h : k.code∈source D C L) : present P L k := by
  obtain ⟨a,b,c,f,_,_,eq,face⟩ := source_is_original D C L h
  obtain ⟨aa,bb,cc⟩ := tripleCode_inj eq
  exact ⟨f,by rwa [aa,bb,cc]⟩

def witness (k : Key) : Point :=
  if h : present P L k then D.witness (Classical.choose h) else (0,0)

def coords (r : DiskCovering.N24.Lower.B14.StressPacket.Row) (w : V) : Point :=
  if hc : w.val<24 then D.center (L.site ⟨w.val,hc⟩)
  else if hp : w.val<38 then D.boundary.switch (P.anchor ⟨w.val-24,by omega⟩)
  else match keyAt r w with | some k=>witness P L k | none=>(0,0)

private theorem is_center (r : DiskCovering.N24.Lower.B14.StressPacket.Row) (w : V) (v : Fin 24) (eq : w.val=v.val) :
    coords P L r w=D.center (L.site v) := by
  have small : w.val<24 := eq.symm ▸ v.isLt
  rw [coords,dite_eq_left small]
  exact congrArg (fun i=>D.center (L.site i)) (Fin.ext eq)

theorem anchor_coords (r : DiskCovering.N24.Lower.B14.StressPacket.Row) (i : Fin 14) :
    coords P L r (anchorPin i)=D.boundary.switch (P.anchor i) := by
  have h := i.isLt
  have outer : ¬ (anchorPin i).val < 24 := by change ¬ 24 + i.val < 24; omega
  have anchor : (anchorPin i).val < 38 := by change 24 + i.val < 38; omega
  rw [coords, dite_eq_right outer, dite_eq_left anchor]
  congr 2
  apply Fin.ext
  change 24+i.val-24=i.val; omega

theorem shell_coords (r : DiskCovering.N24.Lower.B14.StressPacket.Row) (i : Fin C.rim.size) :
    coords P L r (shellPin (C:=C) i)=D.center (C.rim.vertex (P.S i)) := by
  have hi : (shellPin (C := C) i).val < 24 := by
    change 14 + i.val < 24
    have := i.isLt
    have := C.upper
    omega
  rw [coords, dite_eq_left hi]
  exact congrArg D.center (L.shell_eq i)

theorem rods_on_source (r : DiskCovering.N24.Lower.B14.StressPacket.Row) (form : shape r=true)
    (inc : ∀ k∈required r,k∈source D C L) :
    ∀ g∈r.groups,DiskCovering.N24.Lower.B16.PinsOnCover D (coords P L r) g := by
  intro g gm
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp form).1 g gm
  by_cases anch : g.witness.val<38
  · left
    simp only [groupOK,anch,ite_true,decide_eq_true_eq] at good
    let k : Fin 14 := ⟨g.witness.val-24,by omega⟩
    have eq : g.witness=anchorPin k := Fin.ext (by change _=24+(g.witness.val-24); omega)
    refine ⟨P.anchor k,by rw [eq,anchor_coords],?_⟩
    intro i p ip
    have own (l : Fin 14) (e : i.val=l.val) :
        coords P L r i=D.center (D.boundary.owner (P.O l)) := by
      rw [is_center P L r i (ownerId l) e]
      exact congrArg D.center (L.owner_eq l)
    rcases P.anchor_ends k with ⟨lk,rk⟩|⟨rk,lk⟩
    · rcases good.2 (i,p) ip with ij|ij
      · exact Or.inl ((own k ij).trans (congrArg (fun t=>D.center (D.boundary.owner t)) lk))
      · exact Or.inr ((own (finRotate 14 k) (by rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]; exact ij)).trans
          (congrArg (fun t=>D.center (D.boundary.owner t)) rk))
    · rcases good.2 (i,p) ip with ij|ij
      · exact Or.inr ((own k ij).trans (congrArg (fun t=>D.center (D.boundary.owner t)) lk))
      · exact Or.inl ((own (finRotate 14 k) (by rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]; exact ij)).trans
          (congrArg (fun t=>D.center (D.boundary.owner t)) rk))
  · simp only [groupOK,anch,ite_false] at good
    cases eq : keyAt r g.witness with
    | none => simp [eq] at good
    | some k =>
      simp only [eq,decide_eq_true_eq] at good
      have km : k.code∈required r := List.mem_map.mpr ⟨k,
        List.mem_filterMap.mpr ⟨g,gm,by simp [groupKey,anch,eq]⟩,rfl⟩
      have F := present_of_key P L k (inc k.code km)
      let f := Classical.choose F
      have hf : f.val={L.site k.a,L.site k.b,L.site k.c} := Classical.choose_spec F
      right
      refine ⟨f,?_,?_⟩
      · have no : ¬g.witness.val<24 := by omega
        simp [coords,no,anch,eq,witness,F,f]
      · intro i p hp
        rcases good (i,p) hp with a|b|c
        · exact ⟨L.site k.a,by rw [hf];simp,is_center P L r i k.a a⟩
        · exact ⟨L.site k.b,by rw [hf];simp,is_center P L r i k.b b⟩
        · exact ⟨L.site k.c,by rw [hf];simp,is_center P L r i k.c c⟩

theorem units_on_source (r : DiskCovering.N24.Lower.B14.StressPacket.Row) (form : shape r=true) :
    ∀ e∈r.units,∃ i,coords P L r e.1=D.boundary.switch i := by
  intro e mem
  have range := (of_decide_eq_true (Bool.and_eq_true_iff.mp form).2).1 e mem
  let k : Fin 14 := ⟨e.1.val-24,by omega⟩
  have eq : e.1=anchorPin k := Fin.ext (by change _=24+(_-24); omega)
  exact ⟨P.anchor k,by rw [eq,anchor_coords]⟩

theorem origin_on_source (r : DiskCovering.N24.Lower.B14.StressPacket.Row) (_form : shape r=true) (v : Fin 24)
    (cv : sqNorm (D.center (L.site v))≤D.rho^2) (origin : ∀ e∈r.inner,e.1.val=v.val) :
    ∀ e∈r.inner,∃ i,coords P L r e.1=D.center i ∧ sqNorm (D.center i)≤D.rho^2 := by
  intro e mem
  exact ⟨L.site v,is_center P L r e.1 v (origin e mem),cv⟩

end
end DiskCovering.N24.Lower.B14.NamedPins
