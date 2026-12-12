module

public import DiskCovering.N25.Lower.B16.Wheel.Energy
public import DiskCovering.N25.Lower.B16.Wheel.Windows

@[expose] public section

/-! Reconstruct each window from the triple list, before paying it as an
affine slack. Every step of a centre walk uses a witnessed common disk. -/

namespace DiskCovering.N25.Lower.B16.Wheel.Energy
open Root (radius radius_lt_upper)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)

open DiskCovering.N25.Lower.Classification B15.K9.Exterior.NineExterior
open DiskCovering.Energy.Graph.BoundaryResponse
open DiskCovering.Geometry.Wheel.PolarChordDistance

def members (f : Triple) : Finset (Fin 25) := {f.1,f.2.1,f.2.2}

def nextOwner (a b : Fin 25) : Prop := a.val<16 ∧ b=first (a.val+1)

instance (a b : Fin 25) : Decidable (nextOwner a b) := by
  dsimp only [nextOwner]
  infer_instance

def link (h : Header) (a b : Fin 25) : Bool :=
  decide (nextOwner a b ∨ nextOwner b a) ||
  Finset.univ.checkAny (fun j : Fin h.faces.size => decide (a∈members h.faces[j] ∧ b∈members h.faces[j]))

def walk (h : Header) : Nat → Exact.Certificate.FiniteTable.FiniteMatrix Bool 25 25
  | 0 => Exact.Certificate.FiniteTable.materialize fun i j => decide (i=j)
  | k+1 =>
    let old := walk h k
    Exact.Certificate.FiniteTable.materialize fun i j => old.get i j || Finset.univ.checkAny
      (fun v : Fin 25 => link h i v && old.get v j)

def shortest (h : Header) : DiskCovering.N25.Lower.B16.Wheel.Paths.K :=
  let t := Vector.ofFn (fun k : Fin 4 => walk h k.val)
  Exact.Certificate.FiniteTable.materialize fun i j => (List.finRange 4).find? (fun k => DiskCovering.N25.Lower.B16.Wheel.Paths.joins (t.get k) i j)

def windows (h : Header) : DiskCovering.N25.Lower.B16.Wheel.Paths.M :=
  let p := shortest h
  DiskCovering.N25.Lower.B16.Wheel.Paths.close (DiskCovering.N25.Lower.B16.Wheel.Paths.insertCuts p (DiskCovering.N25.Lower.B16.Wheel.Paths.close (DiskCovering.N25.Lower.B16.Wheel.Paths.insertCuts p DiskCovering.N25.Lower.B16.Wheel.Paths.base)))

def Model.check (r : Model) : Bool :=
  r.energyCheck && (let W := Energy.windows r.header
    Finset.univ.checkAll (fun i : Fin 16 => Finset.univ.checkAll (fun j : Fin 16 =>
      decide (((W.get i j:Int):ℚ)/10^7≤r.window i j))))

/-- The scale is the original small-disk radius. Both anchor rods and all
three legs of a star share their geometric endpoints. -/
structure Placement (h : Header) (ρ : ℝ) where
  turns : Fin 16 → ℝ
  center : Fin 25 → Point
  witness : Fin h.faces.size → Point
  caps : ∀ i,0≤DiskCovering.N25.Lower.B16.Wheel.Products.trueGap turns i ∧ DiskCovering.N25.Lower.B16.Wheel.Products.trueGap turns i≤(DiskCovering.N25.Lower.B16.Wheel.Products.cap:ℝ)
  base : DiskCovering.N25.Lower.B16.Wheel.Paths.Contains DiskCovering.N25.Lower.B16.Wheel.Paths.base (fun i => (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*turns i)
  switches : ∀ i : Fin 16,
    sqDist (circlePoint (turns i)) (center (first i.val))≤ρ^2 ∧
    sqDist (circlePoint (turns i)) (center (first (i.val+1)))≤ρ^2
  stars : ∀ (j : Fin h.faces.size) v,v∈members h.faces[j] →
    sqDist (witness j) (center v)≤ρ^2

variable {h : Header} {ρ : ℝ} (S : Placement h ρ) (positive : 0≤ρ)

include positive in
private theorem common_distance {p a b : Point} (ha : sqDist p a≤ρ^2) (hb : sqDist p b≤ρ^2) :
    length (vsub a b)≤2*ρ := by
  have hl := length_vsub_triangle a p b
  rw [length_vsub_swap a p] at hl
  linarith only [hl,DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le positive ha,DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le positive hb]

include positive in
private theorem consecutive {a b : Fin 25} (edge : nextOwner a b) :
    length (vsub (S.center a) (S.center b))≤2*ρ := by
  let j : Fin 16 := ⟨a.val,edge.1⟩
  have e : first j.val=a := Fin.ext (Nat.mod_eq_of_lt edge.1)
  have rods := S.switches j
  rw [e] at rods
  rw [edge.2]
  exact common_distance positive rods.1 rods.2

include positive in
theorem link_length (a b : Fin 25) (ok : link h a b=true) :
    length (vsub (S.center a) (S.center b))≤2*ρ := by
  rcases Bool.or_eq_true_iff.mp ok with boundary | central
  · rcases (of_decide_eq_true boundary : nextOwner a b ∨ nextOwner b a) with v|v
    · exact consecutive S positive v
    · rw [length_vsub_swap]
      exact consecutive S positive v
  · obtain ⟨f,_,hy⟩ := (Finset.checkAny_eq_true _ _).mp central
    obtain ⟨a0,b0⟩ := (of_decide_eq_true hy : a∈members h.faces[f] ∧ b∈members h.faces[f])
    exact common_distance positive (S.stars f a a0) (S.stars f b b0)

include positive in
theorem walk_length (n : Nat) (a b : Fin 25) (ok : (walk h n).get a b=true) :
    length (vsub (S.center a) (S.center b))≤2*(n:ℝ)*ρ := by
  induction n generalizing a b with
  | zero =>
    rw [walk,Exact.Certificate.FiniteTable.materialize_get] at ok
    obtain rfl : a=b := of_decide_eq_true ok
    simp [length,vsub,sqNorm]
  | succ k ih =>
    rw [walk,Exact.Certificate.FiniteTable.materialize_get] at ok
    push_cast
    rcases Bool.or_eq_true_iff.mp ok with done | more
    · linarith only [ih a b done,positive]
    · obtain ⟨z,_,hp⟩ := (Finset.checkAny_eq_true _ _).mp more
      obtain ⟨e,p⟩ := Bool.and_eq_true_iff.mp hp
      nlinarith only [length_vsub_triangle (S.center a) (S.center z) (S.center b),
        link_length S positive a z e,ih z b p]

theorem end_rod (a : Fin 16) (k : Bool) :
    sqDist (circlePoint (S.turns a)) (S.center (DiskCovering.N25.Lower.B16.Wheel.Paths.endpoint a k))≤ρ^2 := by
  have lo : DiskCovering.N25.Lower.B16.Wheel.Paths.endpoint a false=first a.val := Fin.ext (Nat.mod_eq_of_lt a.isLt).symm
  have hi : DiskCovering.N25.Lower.B16.Wheel.Paths.endpoint a true=first (a.val+1) := Fin.ext rfl
  cases k
  · rw [lo]; exact (S.switches a).1
  · rw [hi]; exact (S.switches a).2

include positive in
theorem short_length (a b : Fin 16) (k : Fin 4) (ok : (shortest h).get a b=some k) :
    length (vsub (circlePoint (S.turns a)) (circlePoint (S.turns b)))≤2*((k.val+1:Nat):ℝ)*ρ := by
  rw [shortest,Exact.Certificate.FiniteTable.materialize_get] at ok
  have hit := List.find?_some ok
  simp only [Exact.Certificate.FiniteTable.vector_get_ofFn] at hit
  obtain ⟨l,_,hl⟩ := List.any_eq_true.mp hit
  obtain ⟨r,_,path⟩ := List.any_eq_true.mp hl
  let x := circlePoint (S.turns a)
  let y := circlePoint (S.turns b)
  let m := S.center (DiskCovering.N25.Lower.B16.Wheel.Paths.endpoint a l)
  let n := S.center (DiskCovering.N25.Lower.B16.Wheel.Paths.endpoint b r)
  have first : length (vsub x m)≤ρ := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le positive (end_rod S a l)
  have last : length (vsub y n)≤ρ := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le positive (end_rod S b r)
  have inner : length (vsub m n)≤2*(k.val:ℝ)*ρ := walk_length S positive _ _ _ path
  have hxy := length_vsub_triangle x m y
  have hmy := length_vsub_triangle m n y
  rw [length_vsub_swap n y] at hmy
  push_cast
  nlinarith only [first,last,inner,hxy,hmy]

include positive in
theorem angle_of_chord (below : ρ<radius) (a b : Fin 16) (k : Fin 4)
    (lengthBound : length (vsub (circlePoint (S.turns a)) (circlePoint (S.turns b)))≤2*((k.val+1:Nat):ℝ)*ρ) :
    S.turns b-S.turns a<(Classification.AngularCaps.cap k:ℝ) ∨ 1-(Classification.AngularCaps.cap k:ℝ)<S.turns b-S.turns a := by
  by_contra! middle
  let A : ℝ := Classification.AngularCaps.cap k
  let θ : ℝ := 2*Real.pi*A
  let q : ℝ := (k.val+1 : ℕ)*ρ
  have pp : 0<2*Real.pi := by positivity
  have ha : 0<A := Rat.cast_pos.mpr (Classification.AngularCaps.finite_facts k).1
  have hb : A<1/2 := by
    have h := Rat.cast_lt (K := ℝ).mpr (Classification.AngularCaps.finite_facts k).2.1
    simpa [A] using h
  have lh := mul_le_mul_of_nonneg_left middle.1 pp.le
  have rh := mul_le_mul_of_nonneg_left middle.2 pp.le
  have q0 : 0≤q := mul_nonneg (by positivity) positive
  have q1 := mul_le_mul_of_nonneg_left below.le (show 0≤((k.val+1:Nat):ℝ) by positivity)
  have sincap := Classification.AngularCaps.radius_lt_sine_cap k
  have short : 2*q<2*1*Real.sin (θ/2) := by
    rw [show θ/2=Real.pi*A by dsimp only [θ]; ring]
    dsimp only [q,A]
    linarith only [q1,sincap]
  have far := sqDist_gt_of_radial_sum (R:=1) (S:=1) (eta:=2*Real.pi*(S.turns b-S.turns a))
    (angleMin:=θ) (H:=1) (r:=q) (u:=2*Real.pi*S.turns a) (v:=2*Real.pi*S.turns b) (p:=circlePoint (S.turns a)) (q:=circlePoint (S.turns b))
    (by simp [circlePoint,polarPoint]) (by simp [circlePoint,polarPoint])
    (by congr 1; ring) q0 (by norm_num) (by norm_num) (le_of_lt (mul_pos pp ha))
    (by dsimp only [θ]; nlinarith only [mul_lt_mul_of_pos_left hb pp])
    ⟨lh,by dsimp only [θ,A]; nlinarith only [rh]⟩ short
  have near : length (vsub (circlePoint (S.turns a)) (circlePoint (S.turns b)))≤2*q := by
    simpa only [q,mul_assoc] using lengthBound
  have ds : length (vsub (circlePoint (S.turns a)) (circlePoint (S.turns b)))^2=
      sqDist (circlePoint (S.turns a)) (circlePoint (S.turns b)) := length_sq _
  nlinarith only [mul_self_le_mul_self (length_nonneg _) near,ds,far]

include positive in
theorem windows_sound (below : ρ<radius) :
    DiskCovering.N25.Lower.B16.Wheel.Paths.Contains (windows h) (fun i => (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*S.turns i) := by
  let x := fun i => (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*S.turns i
  have alt (a b : Fin 16) (_ : a.val<b.val) (k : Fin 4) (ok : (shortest h).get a b=some k) :
      x b-x a<(DiskCovering.N25.Lower.B16.Wheel.Paths.ticks k:ℝ) ∨ ((DiskCovering.N25.Lower.B16.Wheel.Paths.scale-DiskCovering.N25.Lower.B16.Wheel.Paths.ticks k:Int):ℝ)<x b-x a := by
    have pos : 0<(DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ) := by norm_num [DiskCovering.N25.Lower.B16.Wheel.Paths.scale,B15.K9.Exterior.NineExterior.WindowReplay.scale]
    rw [Int.cast_sub,B15.K9.Exterior.NineExterior.WindowReplay.ticks_eq]
    rcases angle_of_chord S positive below a b k (short_length S positive a b k ok) with left | right
    · left; dsimp only [x]; nlinarith only [mul_lt_mul_of_pos_left left pos]
    · right; dsimp only [x]; nlinarith only [mul_lt_mul_of_pos_left right pos]
  exact DiskCovering.N25.Lower.B16.Wheel.Paths.close_sound _ _ (DiskCovering.N25.Lower.B16.Wheel.Paths.insert_general _ _ alt _ (DiskCovering.N25.Lower.B16.Wheel.Paths.close_sound _ _ (DiskCovering.N25.Lower.B16.Wheel.Paths.insert_general _ _ alt _ S.base)))

noncomputable def Placement.point (v : Fin (16+h.free)) : Point :=
  if ha : v.val<16 then circlePoint (S.turns ⟨v.val,ha⟩)
  else if hs : v.val<41 then S.center ⟨v.val-16,by omega⟩
  else S.witness ⟨v.val-41,by have hi:=v.isLt; dsimp only [Header.free] at hi; omega⟩

private theorem at_anchor (a : Fin 16) : S.point (anchor h a)=circlePoint (S.turns a) := by
  have ha : (anchor h a).val < 16 := by simp [anchor]
  simp only [Placement.point,dite_eq_left ha]
  rfl

private theorem at_site (v : Fin 25) : S.point (site h v)=S.center v := by
  have h0 : ¬16+v.val<16 := by omega
  have h1 : 16+v.val<41 := by have := v.isLt; omega
  simp [Placement.point,site,h0,h1]

private theorem at_star (v : Fin h.faces.size) : S.point (star h v)=S.witness v := by
  have lo : ¬41+v.val<16 := by omega
  have hi : ¬41+v.val<41 := by omega
  simp [Placement.point,star,lo,hi]

theorem placement_rod (e : Fin h.rodCount) : sqDist (S.point (rods h e).1) (S.point (rods h e).2)≤ρ^2 := by
  dsimp only [rods]
  split_ifs with first second
  · simpa only [at_anchor,at_site] using (S.switches ⟨e.val,first⟩).1
  · simpa only [at_anchor,at_site] using (S.switches ⟨e.val-16,by omega⟩).2
  · rw [at_star,at_site]; apply S.stars
    dsimp only [leg]
    split_ifs <;> simp [members]

theorem impossible (r : Model) (checked : r.check=true) (P : Placement r.header ρ) (nonneg : 0≤ρ)
    (below : ρ<radius) : False := by
  obtain ⟨energy,table⟩ := Bool.and_eq_true_iff.mp checked
  have true_bounds := windows_sound P nonneg below
  have dom : DiskCovering.N25.Lower.B16.Wheel.Products.Domain r.window P.turns := by
    refine ⟨P.caps,?_⟩
    intro i j
    have link := (Finset.checkAll_eq_true _ _).mp ((Finset.checkAll_eq_true _ _).mp table i (Finset.mem_univ _)) j (Finset.mem_univ _)
    have bound : ((windows r.header).get i j:ℝ)/10^7≤(r.window i j:ℝ) := by
      have hq : (((windows r.header).get i j:Int):ℚ)/10^7≤r.window i j := of_decide_eq_true link
      have hr := Rat.cast_le (K := ℝ).mpr hq
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using hr
    have real_bound := true_bounds i j
    rw [show (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)=10000000 by norm_num [DiskCovering.N25.Lower.B16.Wheel.Paths.scale,B15.K9.Exterior.NineExterior.WindowReplay.scale]] at real_bound
    linarith only [real_bound,bound]
  have result := lower r energy P.turns P.point (ρ^2) (at_anchor P) dom (fun e _ => placement_rod P e)
  have hu : radius<(23914631173811/10^14:ℝ) := by
    convert radius_lt_upper using 1; norm_num
  have rsmall := mul_self_lt_mul_self nonneg (below.trans hu)
  norm_num [DiskCovering.N25.Lower.B16.Wheel.Products.floorSquared,B15.DoubleFan.PhaseGram.floorSquared] at result
  nlinarith only [result,rsmall]

end DiskCovering.N25.Lower.B16.Wheel.Energy
