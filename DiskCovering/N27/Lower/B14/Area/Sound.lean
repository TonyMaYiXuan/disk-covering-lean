module

public import DiskCovering.N27.Lower.B14.Area.Check
public import DiskCovering.Energy.Graph.PhysicalGramSound

@[expose] public section

namespace DiskCovering.N27.Area.B14

noncomputable section

def Excluded (strip : Bool) (word : List Nat) : Prop :=
  ∀ (z : Nat → Point) (s : ℝ), 0 ≤ s → s ≤ upperRadius →
    (∀ i, i < 14 → sqNorm (z i) = 1) →
    (∀ e ∈ rods strip word, sqDist (z e.1) (z e.2) ≤ s^2) →
    (strip = false → polygon word.length 28 z ≤
      ((24-word.length : Nat) : ℝ)*(triangleQ : ℝ)*s^2) →
    (lowerQ : ℝ) ≤ polygon 14 0 z → False

private theorem area_labels (es : List (Physical.Edge 80)) (z : Nat → Point)
    (count start : Nat) (he : es.map labels = cycleEdges count start) :
    Physical.twiceArea es (fun i => z i.val)/2 = polygon count start z := by
  unfold polygon
  rw [← he]
  simp only [Physical.twiceArea, List.map_map]
  rfl

theorem row_sound (row : Row) (h : row.check = true) : Excluded row.strip row.word := by
  obtain ⟨hb,hg⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hrod, hunit, hanchor, hshell, _, hbudget⟩ := (of_decide_eq_true hb : Bind row)
  intro z s hs hsU hq he hS hl
  let sys := row.system
  let z' := fun i : Fin 80 => z i.val
  have hphys := Physical.budget sys row.scaleSq row.columns hg z' s
    (fun e hmem => he (labels e.1) (hrod e hmem))
    (fun e hmem => hq e.1.val (hunit e hmem))
  rw [area_labels _ z 14 0 hanchor] at hphys
  let k := ((24-row.word.length : Nat) : ℝ)
  let w := (((sys.rods.map Prod.snd).sum : Nat) : ℝ)
  let p := (sys.shellPrice : ℝ)
  let a := (sys.anchorPrice : ℝ)
  let d := (((sys.prices.map Prod.snd).sum : Int) : ℝ)
  let t := (triangleQ : ℝ)
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hw : 0 ≤ w := Nat.cast_nonneg _
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have ht : 0 ≤ t := by norm_num [t,triangleQ]
  have hbalance : p*(Physical.twiceArea sys.shell z'/2) ≤ p*(k*t*s^2) := by
    rcases hshell with hz | ⟨hstrip, hcycle⟩
    · simp [p,sys,hz]
    · rw [area_labels _ z row.word.length 28 hcycle]
      exact mul_le_mul_of_nonneg_left (hS hstrip) hp
  have hcost : (w+p*k*t)*upperRadius^2+d < a*(lowerQ : ℝ) := by
    dsimp [w,p,k,t,d,a,sys,upperRadius]
    have hq' : ((((row.system.rods.map Prod.snd).sum : Nat) : ℚ) +
        (row.system.shellPrice : ℚ) * ((24 - row.word.length : Nat) : ℚ) * triangleQ) *
          upperRadiusQ ^ 2 + (((row.system.prices.map Prod.snd).sum : Int) : ℚ) <
        (row.system.anchorPrice : ℚ) * lowerQ := by
      simpa [budgetQ] using hbudget
    have hr := (Rat.cast_lt (K := ℝ)).mpr hq'
    simpa [Function.comp_def, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_intCast] using hr
  have hscale : s^2 ≤ upperRadius^2 := by nlinarith [mul_self_le_mul_self hs hsU]
  have hbound := mul_le_mul_of_nonneg_left hscale
    (show 0 ≤ w+p*k*t by positivity)
  have hlow := mul_le_mul_of_nonneg_left hl ha
  change a*polygon 14 0 z ≤ w*s^2+d+p*(Physical.twiceArea sys.shell z'/2) at hphys
  nlinarith only [hphys, hbalance, hbound, hlow, hcost]

end

abbrev Block := { keys : List Signature // ∀ t ∈ keys, Excluded t.2.1 t.2.2 }

def checkedBlock (p : CompactData.Payload) (keys : List Signature)
    (h : accepts p keys = true) : Block := by
  refine ⟨keys, ?_⟩
  intro t ht
  cases hp : decode p with
  | none => simp [accepts,hp] at h
  | some rows =>
    rw [accepts,hp] at h
    obtain ⟨he,hc⟩ := Bool.and_eq_true_iff.mp h
    have eqKeys : rows.map Row.signature = keys := of_decide_eq_true he
    rw [← eqKeys] at ht
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp ht
    exact row_sound row (List.all_eq_true.mp hc row hr)

def join (bs : List Block) : Block :=
  ⟨bs.flatMap Subtype.val, by
    intro t ht
    obtain ⟨b, _, h⟩ := List.mem_flatMap.mp ht
    exact b.property t h⟩

end DiskCovering.N27.Area.B14
