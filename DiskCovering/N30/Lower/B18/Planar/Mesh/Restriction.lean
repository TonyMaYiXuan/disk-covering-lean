module

public import DiskCovering.N30.Lower.B18.Planar.Mesh.Raw

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.Mesh.B18Actual.MeshRestriction
open Root (radius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.OwnerRealizations

noncomputable section
variable {short full : List (List Nat)} (used : ∀r∈short,r∈full)

include used in
theorem retained (i : Fin short.length) : ∃j : Fin full.length,full.get j=short.get i :=
  List.mem_iff_get.mp (used _ (List.get_mem short i))

def joint (i : Fin short.length) := Classical.choose (retained used i)

theorem image (i : Fin short.length) : full.get (joint used i)=short.get i :=
  Classical.choose_spec (retained used i)

def lift (v : Nat) := if v<48 then v else if h : v-48<short.length then 48+(joint used ⟨v-48,h⟩).val else 0

theorem low {v : Nat} (h : v<48) : lift used v=v:=ite_eq_left h
theorem face (j : Fin short.length) : lift used (48+j.val)=48+(joint used j).val:=by
  simp [lift,show ¬48+j.val<48 by omega,j.isLt]

variable (bounded : ∀f∈short,∀v∈f,v<48)

include bounded in
theorem rod (p : Nat×Nat) (mem : p∈K9.Shell.B18Actual.NineSource.wireRows short) :
    (lift used p.1,lift used p.2)∈K9.Shell.B18Actual.NineSource.wireRows full := by
  rcases List.mem_append.mp mem with before|inside
  · obtain ⟨j,on,h⟩:=List.mem_flatMap.mp before
    have hi:=List.mem_range.mp on
    rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using h :
      p=(j,K9.Shell.B18Actual.NineSource.own j) ∨ p=(j,K9.Shell.B18Actual.NineSource.own (j+1))) with rfl|rfl
    all_goals
      simp only [low used (show j<48 by omega),low used (show K9.Shell.B18Actual.NineSource.own j<48 by unfold K9.Shell.B18Actual.NineSource.own;omega),
        low used (show K9.Shell.B18Actual.NineSource.own (j+1)<48 by unfold K9.Shell.B18Actual.NineSource.own;omega)]
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      exact ⟨j,on,by simp⟩
  · obtain ⟨j,on,hit⟩:=List.mem_flatMap.mp inside
    obtain ⟨v,belongs,rfl⟩:=List.mem_map.mp hit
    let i : Fin short.length:=⟨j,List.mem_range.mp on⟩
    have original : (short[j]?).getD []=short.get i:=by simp [i,List.getElem?_eq_getElem i.isLt]
    have member : v∈short.get i:=original ▸ belongs
    have number:=bounded _ (List.get_mem short i) v member
    change (lift used (48+i.val),lift used v)∈_
    rw [face,low used number]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    let k:=joint used i
    refine ⟨k.val,List.mem_range.mpr k.isLt,List.mem_map.mpr ⟨v,?_,rfl⟩⟩
    have back : (full[k.val]?).getD []=short.get i:=by
      simpa only [List.getElem?_eq_getElem k.isLt,Option.getD_some,List.get_eq_getElem] using image used i
    exact back.symm ▸ member

variable {n : Nat} {D : RadialStrictVoronoiCover n radius} {hb : D.B=18}

include used bounded in
theorem frames (T : K9.Shell.B18Actual.NineSource.Table D hb full) :
    ∃F : Lenses.B18Actual.LensWindows.Frame D.rho short,∃N : Fans.Window.B18Actual.FanMount.Network 18 (K9.Shell.B18Actual.NineSource.wireRows short),
    ∀i,N.phase i=Fans.Window.B18Actual.FanMount.lifted F.phase i := by
  obtain ⟨F,N,_,common⟩:=Fans.Window.B18Actual.FanMount.network T
  let φ:=lift used
  have pins (i : Fin 18) : φ i.val=i.val:=low used (by omega)
  let A : Caps.B18Actual.CapRodPrice.Measurements D.rho short:={
    point:=fun j=>F.measure.point (φ j)
    wires:=fun e he=>F.measure.wires _ (rod used bounded e he)
    unit:=fun i=>by rw [pins];exact F.measure.unit i
    area:=by simpa only [pins] using F.measure.area}
  let frame : Lenses.B18Actual.LensWindows.Frame D.rho short:=⟨A,F.phase,fun i=>by
    change F.measure.point (φ i.val)=_;rw [pins,F.pins],F.positive,F.maximum⟩
  let localNet : Fans.Window.B18Actual.FanMount.Network 18 (K9.Shell.B18Actual.NineSource.wireRows short):={
    point:=fun j=>N.point (φ j)
    disk:=fun j=>N.disk (φ j)
    phase:=N.phase
    pin:=fun j=>by
      have nonneg : 0≤j%18:=Int.emod_nonneg _ (by decide)
      have upper : j%18<18:=Int.emod_lt_of_pos _ (by decide)
      dsimp only [φ]
      rw [low used (by omega)]
      exact N.pin j
    gaps:=N.gaps
    rods:=fun a b h=>N.rods _ _ (rod used bounded (a,b) h)
    ties:=fun a b c h k=>N.ties _ _ _ (rod used bounded (a,b) h) (rod used bounded (a,c) k)}
  exact ⟨frame,localNet,common⟩

end
end DiskCovering.N30.Lower.B18.Planar.Mesh.B18Actual.MeshRestriction
