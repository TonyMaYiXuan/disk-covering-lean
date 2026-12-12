module

public import DiskCovering.N25.Lower.B15.K9.Exterior.WindowFrame

@[expose] public section

/-! The full-circle window check uses the canonical outside labels. Reversal
takes an owner step to its other endpoint and reverses its directed pair. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.NormalizedWindows

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowProgram DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowFrame DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths SupportOrder.NineExterior
open scoped BigOperators

def normalized (w : Word) (M : Finset Core.NineCore.Edge) (N : Finset Nat) : Layout where
  first := fanStart w
  steps := w
  linked i j := decide (Core.NineCore.Adj M N (Core.NineCore.shellVertex i) (Core.NineCore.shellVertex j))

def switches (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15 :=
  ⟨⟨(m.shift.val+if m.reversed then 14 else 0)%15,by omega⟩,m.reversed⟩

def owner (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (p : Fin 15) : Fin 15 :=
  ⟨m.index p.val,m.index_lt _⟩

def physicalStart (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (p : Fin 15) (k : Nat) : Fin 15 :=
  if m.reversed then owner m (SupportOrder.NineExterior.Arc.point p k) else owner m p

def Visible (p : Fin 15) (k : Nat) (z : Fin 15) : Prop :=
  (z.val+1)%15=p.val ∨ SupportOrder.NineExterior.Arc.position p z≤k

theorem visible_image (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (p z : Fin 15) {k : Nat} (hk : k≤4)
    (h : Visible p k z) :
    Visible (physicalStart m p k) k (image (switches m) z) := by
  have hp := p.isLt
  have hz := z.isLt
  rcases m with ⟨s, rev⟩
  have hs := s.isLt
  rcases rev with _ | _
  · simp only [Visible,physicalStart,owner,switches,image,Bool.false_eq_true,ite_false,
      DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,SupportOrder.NineExterior.Arc.position,SupportOrder.NineExterior.Arc.point,Fin.val_mk] at h ⊢
    have h1 : (s.val + 0) % 15 = s.val := Nat.mod_eq_of_lt hs
    rw [h1]
    rcases h with h | h
    · left
      rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod s.val (z.val + 1), h]
    · right
      set d := (z.val + 15 - p.val) % 15
      have hd : d ≤ k := h
      have hzb : z.val = (p.val + d) % 15 := by omega
      have hadd : (s.val + z.val) % 15 = ((s.val + p.val) % 15 + d) % 15 := by
        rw [hzb, Nat.add_mod_mod, ← Nat.add_assoc, Nat.mod_add_mod]
      rw [hadd]
      have hlt : (s.val + p.val) % 15 < 15 := Nat.mod_lt _ (by decide)
      omega
  · simp only [Visible,physicalStart,owner,switches,image,ite_true,
      DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,SupportOrder.NineExterior.Arc.position,SupportOrder.NineExterior.Arc.point,Fin.val_mk] at h ⊢
    have him : ((s.val + 14) % 15 + 15 - z.val) % 15 = (s.val + 29 - z.val) % 15 := by
      have hsub1 : (s.val + 14) % 15 + 15 - z.val = (s.val + 14) % 15 + (15 - z.val) := by omega
      have hsub2 : s.val + 29 - z.val = s.val + 14 + (15 - z.val) := by omega
      rw [hsub1, hsub2, Nat.mod_add_mod]
    rw [him]
    set c := (p.val + k) % 15
    have hc : c < 15 := Nat.mod_lt _ (by decide)
    set x := (s.val + 15 - c) % 15
    have hx : x < 15 := Nat.mod_lt _ (by decide)
    have him2 : (s.val + 29 - z.val) % 15 = (x + (29 + c - z.val)) % 15 := by
      calc (s.val + 29 - z.val) % 15
          = ((s.val + 29 - z.val) + 15) % 15 := (Nat.add_mod_right _ _).symm
        _ = ((s.val + 15 - c) + (29 + c - z.val)) % 15 := by congr 1; omega
        _ = (x + (29 + c - z.val)) % 15 := (Nat.mod_add_mod _ _ _).symm
    rw [him2]
    rcases h with h | h
    · right
      have hke : (29 + c - z.val) % 15 = k := by omega
      rw [← Nat.add_mod_mod x (29 + c - z.val), hke]
      omega
    · set d := (z.val + 15 - p.val) % 15
      have hd : d ≤ k := h
      by_cases hdk : d = k
      · left
        have hzc : z.val = c := by omega
        rw [hzc, show 29 + c - c = 29 by omega, Nat.mod_add_mod]
        omega
      · right
        set e := k - d - 1
        have he : (29 + c - z.val) % 15 = e := by omega
        rw [← Nat.add_mod_mod x (29 + c - z.val), he]
        omega

theorem actual_start (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (w : Word)
    (M : Finset Core.NineCore.Edge) (N : Finset Nat) (j : Fin 9)
    (seam : fanEnd w (prevShell j)=fanStart w j) :
    (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.layout w m M N).first j=physicalStart m (fanStart w j) (w j) := by
  cases h : m.reversed <;>
    simp only [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.layout,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.first,physicalStart,Bool.false_eq_true,
      h,ite_true,ite_false,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.endpoint,owner,seam]; rfl

theorem maps_shoulder (w : Word) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (M : Finset Core.NineCore.Edge)
    (N : Finset Nat) (seam : ∀j,fanEnd w (prevShell j)=fanStart w j) (short : ∀j,w j≤4)
    (i : Fin 9) (z : Fin 15) (sees : (normalized w M N).sees i z=true) :
    (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.layout w m M N).sees i (image (switches m) z)=true := by
  have known : Visible (fanStart w i) (w i) z := by
    dsimp only [Visible]
    dsimp only [normalized,WindowProgram.Layout.sees] at sees
    exact of_decide_eq_true sees
  have mapped := visible_image m (fanStart w i) z (short i) known
  dsimp only [WindowProgram.Layout.sees]
  apply decide_eq_true
  change Visible ((DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.layout w m M N).first i) (w i) _
  rwa [actual_start m w M N i (seam i)]

noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

def angles (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) : Fin 15 → ℝ :=
  transport (switches m) (angle C hB)

theorem gap_original (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (a b : Fin 15) :
    gap (angles C hB m) a b =
      (scale : ℝ)*turn C (original C hB (start (switches m) a b))
        (original C hB (stop (switches m) a b)) := by rw [angles,gap_transport,real_gap]

theorem gap_nonneg (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (a b : Fin 15) : 0≤gap (angles C hB m) a b := by
  rw [angles,gap_transport]
  exact original_nonnegative C hB _ _

private theorem low_branch (r : Row) (cost : r.budget=true) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15)
    (h : ShortTurn C r.cap (original C hB (start (switches m) r.a r.b))
      (original C hB (stop (switches m) r.a r.b))) :
    gap (angles C hB m) r.a r.b≤(ticks r.cap : ℝ) := by
  let a := original C hB (start (switches m) r.a r.b)
  let b := original C hB (stop (switches m) r.a r.b)
  have price : (width r.a r.b : ℝ)*(ticks 0 : ℝ)+(ticks r.cap : ℝ)≤(scale : ℝ) := by
    exact_mod_cast (of_decide_eq_true cost : (width r.a r.b : Int)*ticks 0+ticks r.cap≤scale)
  rw [ticks_eq,ticks_eq] at price
  have widthEq : width a b=width r.a r.b := by
    change width (original C hB _) (original C hB _)=_
    simpa only [width,original,Fin.val_cast,hB] using width_change (switches m) r.a r.b
  have htop := turn_le C a b
  rw [widthEq] at htop
  rw [gap_original,ticks_eq]
  apply mul_le_mul_of_nonneg_left _ (show (0:ℝ)≤(scale : ℝ) by norm_num [scale])
  rcases h with minor | forbidden
  · exact minor.le
  · norm_num [scale] at price
    change 1-(Classification.AngularCaps.cap r.cap : ℝ)<turn C a b at forbidden
    nlinarith only [price,htop,forbidden]

include P in
theorem normalized_bound (two : TwoSteps C) {v : Fin 9 → Fin D.size} (w : Word) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15)
    (M : Finset Core.NineCore.Edge) (N : Finset Nat) {s : ∀i : Fin D.size,Sector C D i}
    (actual : AttachedAt C D v s (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.layout w m M N))
    (consistent : ∀j,fanEnd w (prevShell j)=fanStart w j) (short : ∀j,w j≤4)
    (r : Row) (good : (normalized w M N).admits r=true) :
    angles C hB m r.edge.target-angles C hB m r.edge.source≤(r.edge.weight : ℝ) := by
  have full := (C.full_central_of_budget (by rw [hB,P.shell,P.deep])).2
  let X := angles C hB m
  let frame := switches m
  let a := original C hB (start frame r.a r.b)
  let b := original C hB (stop frame r.a r.b)
  have upper (lim : gap X r.a r.b≤(ticks r.cap : ℝ)) :
      X r.b-X r.a≤((ticks r.cap-seam r.a r.b : Int) : ℝ) := by
    rw [Int.cast_sub,seam_eq]
    dsimp only [gap] at lim
    linarith
  have see (i : Fin 9) (z : Fin 15) (h : (normalized w M N).sees i z=true) :
      SwitchPaths.Sector.sees C D (s (v i)) (original C hB (image frame z)) :=
    sees_at C D hB actual i _ (maps_shoulder w m M N consistent short i z h)
  cases typ : r.kind with
  | monotone =>
    have n := gap_nonneg C hB m r.a r.b
    simp only [WindowReplay.Row.edge,typ,seam_eq]
    dsimp only [gap] at n
    linarith
  | rise =>
    simp only [WindowProgram.Layout.admits,typ,decide_eq_true_eq] at good
    simp only [WindowReplay.Row.edge,typ]
    apply upper
    rw [gap_original,ticks_eq]
    apply mul_le_mul_of_nonneg_left _ (show (0:ℝ)≤(scale : ℝ) by norm_num [scale])
    have he : width a b=1 := by
      have hc := (width_change frame r.a r.b).trans good
      simpa only [a,b,original,width,Fin.val_cast,hB] using hc
    simpa only [WindowReplay.Row.cap,typ,he,Nat.cast_one,one_mul] using turn_le C a b
  | same i =>
    simp only [WindowProgram.Layout.admits,typ,Bool.and_eq_true_iff] at good
    simp only [WindowReplay.Row.edge,typ]
    apply upper
    apply low_branch C hB r good.1 m
    apply angular_gap C _ _ _ (turn_cos C _ _)
    have l := see i r.a good.2.1
    have h := see i r.b good.2.2
    cases fm : (switches m).reversed
    · simp only [start,stop,fm,Bool.false_eq_true,ite_false,WindowReplay.Row.cap,typ]
      norm_num
      exact six_rods C D hB full two _ l h
    · simp only [start,stop,fm,ite_true,WindowReplay.Row.cap,typ]
      norm_num
      exact six_rods C D hB full two _ h l
  | linked i j =>
    simp only [WindowProgram.Layout.admits,typ,Bool.and_eq_true_iff] at good
    simp only [WindowReplay.Row.edge,typ]
    apply upper
    apply low_branch C hB r good.1 m
    apply angular_gap C _ _ _ (turn_cos C _ _)
    have origin := actual.link i j good.2.1
    have l := see i r.a good.2.2.1
    have h := see j r.b good.2.2.2
    cases fm : (switches m).reversed
    · simp only [start,stop,fm,Bool.false_eq_true,ite_false,WindowReplay.Row.cap,typ]
      norm_num
      exact eight_rods C D hB full two _ _ origin l h
    · simp only [start,stop,fm,ite_true,WindowReplay.Row.cap,typ]
      norm_num
      exact eight_rods C D hB full two _ _ origin.symm h l

include P hB in
theorem excludes_at (two : TwoSteps C) {v : Fin 9 → Fin D.size} {w : Word} {m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15}
    {M : Finset Core.NineCore.Edge} {N : Finset Nat} {s : ∀i : Fin D.size,Sector C D i}
    (actual : AttachedAt C D v s (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.layout w m M N))
    (consistent : ∀j,fanEnd w (prevShell j)=fanStart w j) (short : ∀j,w j≤4)
    (bad : fails (program (normalized w M N))=true) : False := by
  let rs := program (normalized w M N)
  have all (e : Exact.Root.IntegerDifferenceBounds.Edge 15) (he : e∈rs.map WindowReplay.Row.edge) :
      angles C hB m e.target-angles C hB m e.source≤(e.weight : ℝ) := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact normalized_bound C D P hB two w m M N actual consistent short _ (admitted _ _ hr)
  obtain ⟨next,fin,_⟩ := Exact.Root.IntegerDifferenceBounds.close_preserves (rs.map WindowReplay.Row.edge) base
    (base_of_nonneg _ (gap_nonneg C hB m)) all
  change (Exact.Root.IntegerDifferenceBounds.close (rs.map WindowReplay.Row.edge) base).isNone=true at bad
  rw [fin] at bad
  contradiction

include hB in
theorem excludes (two : TwoSteps C) {w : Word} {m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15}
    {M : Finset Core.NineCore.Edge} {N : Finset Nat} {s : ∀i : Fin D.size,Sector C D i}
    (actual : Attached C D P s (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.layout w m M N))
    (consistent : ∀j,fanEnd w (prevShell j)=fanStart w j) (short : ∀j,w j≤4)
    (bad : fails (program (normalized w M N))=true) : False :=
  excludes_at C D P hB two actual consistent short bad

theorem component (two : TwoSteps C) :
    let s := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
    ∃ rev, (∑j,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev j)=15 ∧ (∀j,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev j≤4) ∧
      fails (program (normalized (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev)
        (Core.NineCore.Actual.chords C D P) (Core.NineCore.Actual.neighbors C D P)))=false := by
  dsimp only
  obtain ⟨rev,total,short,_⟩ := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.ordered_word C D P hB
  let s := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
  cases h : fails (program (normalized (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev)
      (Core.NineCore.Actual.chords C D P) (Core.NineCore.Actual.neighbors C D P)))
  · exact ⟨rev,total,short,h⟩
  · exact (excludes C D P hB two (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.chart C D P hB rev short)
      (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.seam s rev) short h).elim

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.NormalizedWindows
