module

public import DiskCovering.N29.Lower.B17.K11.UnpaidContract
public import DiskCovering.N29.Lower.B17.K11.JetProbe

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.DualCover
open Exact.Interval DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open scoped Classical BigOperators

abbrev Cube := Vector (ℤ × ℤ) 5
abbrev Ray := Vector Nat 8

/-- Store only the five first derivatives and their constant upper bound.
A nonnegative real sum of these planes must meet the closed unit cube. -/
def plane (f : Form) : Form:=⟨majorant f,f.grad,0⟩
def piece (fs : List Form) (i : Fin 8) := fs[i.val]?.getD (val 0)
def combination (fs : List Form) (weights : Ray) :=
  sumForms (Vector.ofFn (fun i=>times (weights.get i) (plane (piece fs i))))
theorem separation {fs : List Form} {weights : Ray} {x : Fin 5→ℝ} (unit : Unit x)
    (inequalities : ∀ f∈fs,0≤(majorant f:ℝ)+lpart f x) (cheap : upper (combination fs weights)<0) : False := by
  let z (i : Fin 8):=(majorant (piece fs i):ℝ)+lpart (piece fs i) x
  have live (i : Fin 8) : 0≤z i:=by
    cases sel : fs[i.val]? with
    | none=>simp [z,piece,sel,majorant,val,lpart,Vector.get]
    | some f=>simpa only [z,piece,sel,Option.getD_some] using inequalities f (List.mem_of_getElem? sel)
  have same (i : Fin 8) : Holds (plane (piece fs i)) x (z i):=by simp [Holds,z,plane,lpart]
  have expr : Holds (combination fs weights) x (∑ i,(weights.get i:ℝ)*z i):=by
    exact sum_sound (fun i=>by simpa only [get_ofFn, Rat.cast_natCast] using times_sound (weights.get i:ℚ) (same i))
  have high:=(abs_le.mp (reach unit expr)).2
  have nonneg : 0≤∑ i,(weights.get i:ℝ)*z i:=Finset.sum_nonneg (fun i _=>mul_nonneg (Nat.cast_nonneg _) (live i))
  have neg : (((combination fs weights).center:ℝ)+(rad (combination fs weights):ℝ))<0:=by exact_mod_cast cheap
  linarith only [nonneg,high,neg]

def paid (k : Kind) (p q : Bool) (B : Cube) (w : Ray) :=
  let box:=physicalBox B
  let L:=DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.support box.old
  (decide (k≠.shell) && DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.supports L box.old) &&
    decide (upper (combination (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Unpaid.necessaryRows k p q box L) w)<0)

theorem paid_sound {k : Kind} {p q : Bool} {B : Cube} {t : Vars} {l y : ℝ} {w : Ray}
    (h : Inside (physicalBox B) t) (g : Edges t) (ext : Extra k p q t)
    (ok : paid k p q B w=true) : -(tol (tag k):ℝ)≤fee k p q t l y := by
  obtain ⟨valid,price⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨other,line⟩:=Bool.and_eq_true_iff.mp valid
  by_contra! under
  exact separation (normalizes h).1 (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Unpaid.rows_if_unpaid h g ext (of_decide_eq_true other) line under) (of_decide_eq_true price)

inductive Tree where
  | leaf (row : Nat)
  | fork (axis : Fin 5) (left right : Tree)

def verify (bank : Array Ray) (k : Kind) (p q : Bool) (B : Cube) : Tree→Bool
  | .leaf i => (bank[i]?).any (fun r=>paid k p q B r)
  | .fork i left right =>
    verify bank k p q (cut B (2*i.val)) left && verify bank k p q (cut B (2*i.val+1)) right

theorem cut_covers (B : Cube) (i : Fin 5) {t : Vars} (hit : Inside (physicalBox B) t) :
    Inside (physicalBox (cut B (2*i.val))) t ∨ Inside (physicalBox (cut B (2*i.val+1))) t := by
  let pivot : ℚ:=(((B.get i).1+(B.get i).2)/2:ℤ)/(dyadic:ℚ)
  by_cases pos : (coordinates t).get i≤(pivot:ℝ)
  · left
    fin_cases i <;> simp [Inside,physicalBox,cut,coordinates,pivot,Contains] at hit pos ⊢ <;> tauto
  · right
    have next: (pivot:ℝ)≤(coordinates t).get i:=(lt_of_not_ge pos).le
    fin_cases i <;> simp [Inside,physicalBox,cut,coordinates,pivot,Contains] at hit next ⊢ <;> tauto

theorem verify_sound {bank : Array Ray} {k : Kind} {p q : Bool} (T : Tree) {B : Cube} {t : Vars} {l y : ℝ}
    (hit : Inside (physicalBox B) t) (g : Edges t) (ext : Extra k p q t) (pass : verify bank k p q B T=true) :
    -(tol (tag k):ℝ)≤fee k p q t l y := by
  induction T generalizing B with
  | leaf i=>
    cases eq : bank[i]? with
    | none=>simp [verify,eq] at pass
    | some w=>exact paid_sound hit g ext (by simpa [verify,eq] using pass : paid k p q B w=true)
  | fork i left right hl hr=>
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp pass
    rcases cut_covers B i hit with first|second
    · exact hl first a
    · exact hr second b

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.DualCover

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.JumpCover
open DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.DualCover
def bank : Array Ray := #[
  #v[0,0,0,0,0,0,1,0],
  #v[0,0,1,0,0,0,0,0],
  #v[0,0,4553,0,0,0,16000,0],
  #v[0,0,13023,0,0,0,40000,0],
  #v[0,0,17543,0,0,0,50000,0],
  #v[0,0,18117,0,0,0,100000,0],
  #v[0,0,20918,0,0,0,78125,0],
  #v[0,0,25787,0,0,0,80000,0],
  #v[0,0,28024,0,0,0,78125,0],
  #v[0,0,31831,0,0,0,200000,0],
  #v[0,0,46863,0,0,0,250000,0],
  #v[0,0,47661,0,0,0,250000,0],
  #v[0,0,51259,0,0,0,200000,0],
  #v[0,0,51641,0,0,0,156250,0],
  #v[0,0,57467,0,0,0,312500,0],
  #v[0,0,80011,0,0,0,400000,0],
  #v[0,0,96501,0,0,0,312500,0],
  #v[0,0,101421,0,0,0,312500,0],
  #v[0,0,115047,0,0,0,400000,0],
  #v[0,0,117343,0,0,0,400000,0],
  #v[0,0,119319,0,0,0,400000,0],
  #v[0,0,139069,0,0,0,500000,0],
  #v[0,0,139593,0,0,0,625000,0],
  #v[0,0,146701,0,0,0,1000000,0],
  #v[0,0,147201,0,0,0,500000,0],
  #v[0,0,157249,0,0,0,500000,0],
  #v[0,0,174579,0,0,0,1000000,0],
  #v[0,0,174723,0,0,0,625000,0],
  #v[0,0,213683,0,0,0,625000,0],
  #v[0,0,257111,0,0,0,1250000,0],
  #v[0,0,257451,0,0,0,1250000,0],
  #v[0,0,270717,0,0,0,1000000,0],
  #v[0,0,278779,0,0,0,1000000,0],
  #v[0,0,292161,0,0,0,1250000,0],
  #v[0,0,305283,0,0,0,1250000,0],
  #v[0,0,317617,0,0,0,2500000,0],
  #v[0,0,347417,0,0,0,1250000,0],
  #v[0,0,351439,0,0,0,1000000,0],
  #v[0,0,356133,0,0,0,2000000,0],
  #v[0,0,358023,0,0,0,1250000,0],
  #v[0,0,372781,0,0,0,2000000,0],
  #v[0,0,410621,0,0,0,2000000,0],
  #v[0,0,421001,0,0,0,1250000,0],
  #v[0,0,428239,0,0,0,2000000,0],
  #v[0,0,432319,0,0,0,1250000,0],
  #v[0,0,443177,0,0,0,1250000,0],
  #v[0,0,443427,0,0,0,2000000,0],
  #v[0,0,446383,0,0,0,1250000,0],
  #v[0,0,452733,0,0,0,2000000,0],
  #v[0,0,489107,0,0,0,2500000,0],
  #v[0,0,492837,0,0,0,2000000,0],
  #v[0,0,530247,0,0,0,2000000,0],
  #v[0,0,551077,0,0,0,2500000,0],
  #v[0,0,555153,0,0,0,2500000,0],
  #v[0,0,583057,0,0,0,2000000,0],
  #v[0,0,583947,0,0,0,2500000,0],
  #v[0,0,584761,0,0,0,2000000,0],
  #v[0,0,592121,0,0,0,2500000,0],
  #v[0,0,627349,0,0,0,2500000,0],
  #v[0,0,676097,0,0,0,2500000,0],
  #v[0,0,678021,0,0,0,2000000,0],
  #v[0,0,704911,0,0,0,2500000,0],
  #v[0,0,708741,0,0,0,2000000,0],
  #v[0,0,725059,0,0,0,2000000,0],
  #v[0,0,760393,0,0,0,2500000,0],
  #v[0,0,775921,0,0,0,2500000,0],
  #v[0,0,786503,0,0,0,2500000,0],
  #v[0,0,791103,0,0,0,2500000,0],
  #v[0,0,795961,0,0,0,2500000,0],
  #v[0,0,799839,0,0,0,2500000,0],
  #v[0,0,825771,0,0,0,5000000,0],
  #v[0,0,829253,0,0,0,5000000,0],
  #v[0,0,833869,0,0,0,2500000,0],
  #v[0,0,875723,0,0,0,2500000,0],
  #v[0,0,916537,0,0,0,5000000,0],
  #v[0,0,917273,0,0,0,5000000,0],
  #v[0,0,969671,0,0,0,5000000,0],
  #v[0,0,970737,0,0,0,2500000,0],
  #v[0,0,1022879,0,0,0,5000000,0],
  #v[0,0,1044791,0,0,0,5000000,0],
  #v[0,0,1088243,0,0,0,5000000,0],
  #v[0,0,1103193,0,0,0,5000000,0],
  #v[0,0,1137169,0,0,0,5000000,0],
  #v[0,0,1151973,0,0,0,5000000,0],
  #v[0,0,1154753,0,0,0,5000000,0],
  #v[0,0,1179907,0,0,0,5000000,0],
  #v[0,0,1201031,0,0,0,5000000,0],
  #v[0,0,1212273,0,0,0,10000000,0],
  #v[0,0,1288977,0,0,0,5000000,0],
  #v[0,0,1340787,0,0,0,5000000,0],
  #v[0,0,1342129,0,0,0,5000000,0],
  #v[0,0,1343891,0,0,0,5000000,0],
  #v[0,0,1344717,0,0,0,5000000,0],
  #v[0,0,1376169,0,0,0,10000000,0],
  #v[0,0,1382331,0,0,0,5000000,0],
  #v[0,0,1402763,0,0,0,5000000,0],
  #v[0,0,1441687,0,0,0,5000000,0],
  #v[0,0,1462927,0,0,0,5000000,0],
  #v[0,0,1493551,0,0,0,5000000,0],
  #v[0,0,1495821,0,0,0,5000000,0],
  #v[0,0,1551589,0,0,0,10000000,0],
  #v[0,0,1561653,0,0,0,5000000,0],
  #v[0,0,1562889,0,0,0,5000000,0],
  #v[0,0,1579781,0,0,0,10000000,0],
  #v[0,0,1616057,0,0,0,5000000,0],
  #v[0,0,1627663,0,0,0,5000000,0],
  #v[0,0,1698081,0,0,0,5000000,0],
  #v[0,0,1728819,0,0,0,10000000,0],
  #v[0,0,1730887,0,0,0,5000000,0],
  #v[0,0,1749059,0,0,0,10000000,0],
  #v[0,0,1764313,0,0,0,10000000,0],
  #v[0,0,1836821,0,0,0,5000000,0],
  #v[0,0,1861451,0,0,0,10000000,0],
  #v[0,0,1870493,0,0,0,10000000,0],
  #v[0,0,1880211,0,0,0,10000000,0],
  #v[0,0,1981729,0,0,0,10000000,0],
  #v[0,0,1982827,0,0,0,10000000,0],
  #v[0,0,2026989,0,0,0,10000000,0],
  #v[0,0,2040289,0,0,0,10000000,0],
  #v[0,0,2050089,0,0,0,10000000,0],
  #v[0,0,2209001,0,0,0,10000000,0],
  #v[0,0,2215049,0,0,0,10000000,0],
  #v[0,0,2254131,0,0,0,10000000,0],
  #v[0,0,2347629,0,0,0,10000000,0],
  #v[0,0,2408859,0,0,0,10000000,0],
  #v[0,0,2420507,0,0,0,10000000,0],
  #v[0,0,2431631,0,0,0,10000000,0],
  #v[0,0,2444923,0,0,0,10000000,0],
  #v[0,0,2474373,0,0,0,10000000,0],
  #v[0,0,2540001,0,0,0,10000000,0],
  #v[0,0,2543281,0,0,0,10000000,0],
  #v[0,0,2582903,0,0,0,10000000,0],
  #v[0,0,2648569,0,0,0,10000000,0],
  #v[0,0,2661309,0,0,0,10000000,0],
  #v[0,0,2671697,0,0,0,10000000,0],
  #v[0,0,2689493,0,0,0,10000000,0],
  #v[0,0,2724907,0,0,0,10000000,0],
  #v[0,0,2740949,0,0,0,10000000,0],
  #v[0,0,2788917,0,0,0,10000000,0],
  #v[0,0,2807207,0,0,0,10000000,0],
  #v[0,0,2813859,0,0,0,10000000,0],
  #v[0,0,2823263,0,0,0,10000000,0],
  #v[0,0,2832149,0,0,0,10000000,0],
  #v[0,0,2838019,0,0,0,10000000,0],
  #v[0,0,2838487,0,0,0,10000000,0],
  #v[0,0,2840999,0,0,0,10000000,0],
  #v[0,0,2855427,0,0,0,10000000,0],
  #v[0,0,2857331,0,0,0,10000000,0],
  #v[0,0,2862241,0,0,0,10000000,0],
  #v[0,0,2873717,0,0,0,10000000,0],
  #v[0,0,2892007,0,0,0,10000000,0],
  #v[0,0,2892411,0,0,0,10000000,0],
  #v[0,0,2906579,0,0,0,10000000,0],
  #v[0,0,2930047,0,0,0,10000000,0],
  #v[0,0,2955193,0,0,0,10000000,0],
  #v[0,0,3015051,0,0,0,10000000,0],
  #v[0,0,3035009,0,0,0,10000000,0],
  #v[0,0,3064441,0,0,0,10000000,0],
  #v[0,0,3074909,0,0,0,10000000,0],
  #v[0,0,3084063,0,0,0,10000000,0],
  #v[0,0,3084371,0,0,0,10000000,0],
  #v[0,0,3122087,0,0,0,10000000,0],
  #v[0,0,3137913,0,0,0,10000000,0],
  #v[0,0,3139681,0,0,0,10000000,0],
  #v[0,0,3142927,0,0,0,10000000,0],
  #v[0,0,3157083,0,0,0,10000000,0],
  #v[0,0,3234903,0,0,0,10000000,0],
  #v[0,0,3237983,0,0,0,10000000,0],
  #v[0,0,3258217,0,0,0,10000000,0],
  #v[0,0,3278451,0,0,0,10000000,0],
  #v[0,0,3284177,0,0,0,10000000,0],
  #v[0,0,3334103,0,0,0,10000000,0],
  #v[0,0,3345911,0,0,0,10000000,0],
  #v[0,0,3492893,0,0,0,10000000,0],
  #v[0,0,3517283,0,0,0,10000000,0],
  #v[0,0,3523311,0,0,0,10000000,0],
  #v[0,0,3603213,0,0,0,10000000,0],
  #v[0,0,3609859,0,0,0,10000000,0],
  #v[0,0,3697119,0,0,0,10000000,0],
  #v[0,1,0,0,0,0,0,0],
  #v[0,118947,484268,0,0,0,1250000,0],
  #v[0,144381,0,0,0,0,2500000,0],
  #v[0,192902,587871,0,0,0,2000000,0],
  #v[0,247359,0,0,0,0,5000000,0],
  #v[0,254933,0,0,0,0,400000,0],
  #v[0,343601,514763,0,0,0,2500000,0],
  #v[0,414303,1625868,0,0,0,5000000,0],
  #v[0,459323,1601341,0,0,0,5000000,0],
  #v[0,504943,731035,0,0,0,2500000,0],
  #v[0,518933,3106992,0,0,0,10000000,0],
  #v[0,570121,0,0,0,0,10000000,0],
  #v[0,591546,1625121,0,0,0,5000000,0],
  #v[0,594117,1339809,0,0,0,5000000,0],
  #v[0,637285,1603816,0,0,0,5000000,0],
  #v[0,741085,2920312,0,0,0,10000000,0],
  #v[0,842121,2222854,0,0,0,10000000,0],
  #v[0,895322,3898353,0,0,0,10709138,0],
  #v[0,896248,983393,0,0,0,5000000,0],
  #v[0,941617,3595653,0,0,0,10000000,0],
  #v[0,960128,3674151,0,0,0,10000000,0],
  #v[0,1008011,2921619,0,0,0,10000000,0],
  #v[0,1027117,0,0,0,0,1250000,0],
  #v[0,1046381,3486256,0,0,0,10000000,0],
  #v[0,1087515,3612103,0,0,0,10000000,0],
  #v[0,1107328,3454429,0,0,0,10000000,0],
  #v[0,1130937,2372190,0,0,0,10000000,0],
  #v[0,1175179,3590606,0,0,0,10000000,0],
  #v[0,1322076,3265103,0,0,0,10000000,0],
  #v[0,1364200,2908633,0,0,0,10000000,0],
  #v[0,1457409,3472270,0,0,0,10000000,0],
  #v[0,1717533,2548741,0,0,0,10000000,0],
  #v[0,1817471,2051405,0,0,0,10000000,0],
  #v[0,3243137,0,0,0,0,5000000,0],
  #v[0,3608287,0,0,0,0,5000000,0],
  #v[0,3608287,1170468,0,0,0,5000000,0],
  #v[0,5001679,0,0,0,0,5000000,0],
  #v[0,5212769,0,0,0,0,10000000,0],
  #v[0,5918607,0,0,0,0,10000000,0],
  #v[0,8217355,2179511,0,0,0,10000000,0],
  #v[1,0,0,0,0,0,0,0],
  #v[34319,0,0,0,0,0,500000,0],
  #v[49471,0,0,0,0,0,62500,0],
  #v[131333,0,0,0,0,0,156250,0],
  #v[149227,0,0,0,0,0,2000000,0],
  #v[187209,0,555211,0,0,0,2000000,0],
  #v[374033,0,563148,0,0,0,2500000,0],
  #v[391887,0,0,0,0,0,625000,0],
  #v[465062,0,1808879,0,0,0,5000000,0],
  #v[520907,0,3907157,0,0,0,10000000,0],
  #v[574253,0,0,0,0,0,625000,0],
  #v[615366,0,1659241,0,0,0,5000000,0],
  #v[633598,0,951693,0,0,0,5000000,0],
  #v[645129,0,4092805,0,0,0,10126923,0],
  #v[655969,0,3076590,0,0,0,10000000,0],
  #v[799111,0,1378874,0,0,0,6130209,0],
  #v[821994,0,2797061,0,0,0,10000000,0],
  #v[842679,0,3833048,0,0,0,10000000,0],
  #v[975627,0,1077370,0,0,0,5000000,0],
  #v[984829,0,3695648,0,0,0,10000000,0],
  #v[1005849,0,2543873,0,0,0,10000000,0],
  #v[1008047,0,3931366,0,0,0,10000000,0],
  #v[1011353,0,2926924,0,0,0,10000000,0],
  #v[1024634,0,3122087,0,0,0,10000000,0],
  #v[1082205,0,3271357,0,0,0,10000000,0],
  #v[1096507,0,3567520,0,0,0,10000000,0],
  #v[1173893,0,3646792,0,0,0,10000000,0],
  #v[1184923,0,3589625,0,0,0,10000000,0],
  #v[1247261,0,3460296,0,0,0,10000000,0],
  #v[1309261,0,0,0,0,0,2000000,0],
  #v[1321052,0,3571387,0,0,0,10000000,0],
  #v[1793101,0,0,0,0,0,2000000,0],
  #v[1793101,8269026,0,0,0,0,2000000,0],
  #v[2310762,0,10000000,0,0,0,25890849,0],
  #v[3527948,0,1613661,0,0,0,5000000,0],
  #v[4415279,0,1160272,0,0,0,5000000,0],
  #v[4783269,0,0,0,0,0,5000000,0],
  #v[5220107,0,0,0,0,0,5000000,0],
  #v[5779663,0,0,0,0,0,10000000,0],
  #v[5882473,0,0,0,0,0,5000000,0],
  #v[5885699,0,0,0,0,0,10000000,0],
  #v[7036897,0,0,0,0,0,10000000,0],
  #v[11108277,0,0,0,0,0,10000000,0],
  #v[11818047,0,3539794,0,0,0,10000000,0],
  #v[12559239,0,0,0,0,0,10000000,0],
  #v[14290644,0,2799005,0,0,0,10000000,0],
  #v[41764437,4108468,0,0,0,0,5000000,0],
  #v[41944303,0,0,0,0,0,10000000,0]]
def tree : Tree := (.fork 3 (.fork 4 (.fork 3 (.fork 4 (.leaf 0) (.fork 0 (.fork 4 (.leaf 0) (.fork 0 (.fork 3 (.fork 1 (.fork 2 (.fork 0 (.leaf 222) (.fork 4 (.leaf 0) (.fork 3 (.leaf 226) (.leaf 0)))) (.fork 0 (.leaf 222) (.leaf 242))) (.leaf 257)) (.leaf 0)) (.fork 3 (.fork 1 (.fork 2 (.fork 0 (.fork 4 (.leaf 0) (.leaf 87)) (.leaf 0)) (.leaf 151)) (.leaf 0)) (.leaf 0)))) (.fork 4 (.leaf 0) (.leaf 0)))) (.leaf 0)) (.fork 0 (.fork 3 (.fork 4 (.fork 0 (.fork 3 (.fork 4 (.fork 1 (.fork 0 (.fork 2 (.fork 3 (.leaf 219) (.fork 4 (.leaf 250) (.fork 2 (.fork 0 (.leaf 255) (.fork 1 (.fork 3 (.leaf 249) (.leaf 246)) (.leaf 221))) (.leaf 243)))) (.fork 3 (.leaf 219) (.leaf 251))) (.fork 2 (.fork 3 (.fork 4 (.fork 1 (.fork 0 (.leaf 253) (.fork 2 (.leaf 62) (.leaf 72))) (.leaf 259)) (.fork 1 (.fork 0 (.fork 2 (.leaf 1) (.leaf 158)) (.fork 2 (.leaf 1) (.leaf 155))) (.leaf 94))) (.fork 4 (.fork 0 (.fork 1 (.leaf 230) (.leaf 0)) (.leaf 0)) (.fork 2 (.fork 0 (.fork 1 (.fork 3 (.leaf 73) (.leaf 174)) (.leaf 260)) (.leaf 13)) (.leaf 164)))) (.fork 3 (.leaf 234) (.leaf 58)))) (.leaf 257)) (.fork 1 (.fork 2 (.fork 0 (.fork 4 (.fork 3 (.leaf 219) (.fork 2 (.fork 0 (.leaf 219) (.fork 1 (.leaf 1) (.leaf 221))) (.leaf 1))) (.leaf 1)) (.fork 4 (.fork 3 (.leaf 1) (.fork 2 (.fork 0 (.fork 1 (.leaf 1) (.leaf 150)) (.fork 1 (.leaf 68) (.leaf 142))) (.leaf 145))) (.leaf 1))) (.fork 0 (.leaf 179) (.fork 4 (.leaf 1) (.leaf 1)))) (.fork 2 (.fork 0 (.leaf 248) (.leaf 225)) (.leaf 231)))) (.fork 4 (.fork 1 (.fork 2 (.fork 0 (.fork 3 (.fork 4 (.leaf 0) (.fork 2 (.fork 0 (.leaf 261) (.fork 1 (.leaf 240) (.leaf 0))) (.leaf 60))) (.leaf 0)) (.fork 3 (.fork 4 (.leaf 0) (.fork 2 (.leaf 178) (.leaf 17))) (.leaf 0))) (.leaf 189)) (.leaf 220)) (.fork 2 (.fork 1 (.fork 0 (.fork 3 (.fork 4 (.fork 2 (.fork 0 (.fork 1 (.leaf 262) (.leaf 256)) (.fork 1 (.fork 3 (.fork 4 (.leaf 245) (.leaf 247)) (.leaf 244)) (.leaf 229))) (.leaf 186)) (.fork 2 (.fork 0 (.fork 1 (.leaf 219) (.leaf 256)) (.fork 1 (.leaf 1) (.leaf 19))) (.leaf 182))) (.fork 4 (.fork 2 (.fork 1 (.fork 0 (.fork 3 (.leaf 252) (.leaf 0)) (.leaf 228)) (.leaf 258)) (.leaf 42)) (.fork 2 (.fork 1 (.fork 0 (.fork 3 (.fork 4 (.leaf 238) (.leaf 1)) (.leaf 227)) (.fork 3 (.fork 4 (.leaf 63) (.leaf 1)) (.leaf 45))) (.leaf 169)) (.leaf 104)))) (.fork 3 (.fork 4 (.fork 2 (.fork 0 (.fork 1 (.leaf 47) (.leaf 69)) (.leaf 170)) (.leaf 101)) (.fork 2 (.fork 0 (.fork 1 (.leaf 1) (.leaf 149)) (.fork 1 (.leaf 67) (.leaf 140))) (.leaf 141))) (.fork 4 (.fork 2 (.leaf 111) (.leaf 7)) (.fork 2 (.fork 1 (.leaf 37) (.leaf 66)) (.leaf 65))))) (.leaf 224)) (.fork 1 (.leaf 194) (.leaf 48))))) (.fork 3 (.fork 4 (.fork 1 (.fork 0 (.fork 2 (.fork 3 (.fork 4 (.fork 1 (.leaf 171) (.leaf 153)) (.fork 1 (.fork 0 (.fork 2 (.leaf 163) (.leaf 154)) (.leaf 20)) (.leaf 132))) (.fork 4 (.leaf 0) (.leaf 24))) (.leaf 36)) (.fork 2 (.fork 3 (.leaf 6) (.leaf 98)) (.leaf 133))) (.leaf 52)) (.fork 1 (.fork 2 (.fork 0 (.fork 4 (.fork 3 (.leaf 1) (.fork 2 (.fork 0 (.leaf 97) (.leaf 39)) (.leaf 136))) (.leaf 1)) (.fork 4 (.fork 3 (.leaf 1) (.leaf 91)) (.leaf 1))) (.fork 0 (.fork 4 (.leaf 86) (.leaf 46)) (.leaf 81))) (.fork 2 (.fork 0 (.leaf 237) (.leaf 29)) (.leaf 107)))) (.fork 4 (.leaf 0) (.fork 2 (.fork 1 (.fork 0 (.fork 3 (.fork 4 (.leaf 56) (.fork 2 (.leaf 18) (.leaf 31))) (.leaf 160)) (.leaf 21)) (.leaf 129)) (.fork 1 (.leaf 90) (.leaf 41)))))) (.fork 0 (.fork 2 (.fork 4 (.fork 3 (.leaf 1) (.fork 0 (.fork 1 (.fork 2 (.fork 3 (.leaf 1) (.fork 4 (.fork 0 (.fork 1 (.leaf 1) (.leaf 263)) (.fork 1 (.leaf 1) (.leaf 54))) (.leaf 1))) (.fork 3 (.leaf 1) (.fork 4 (.leaf 200) (.leaf 192)))) (.leaf 254)) (.fork 1 (.fork 3 (.leaf 1) (.fork 4 (.fork 2 (.fork 0 (.fork 1 (.leaf 1) (.leaf 146)) (.fork 1 (.leaf 25) (.leaf 27))) (.leaf 95)) (.leaf 1))) (.fork 3 (.leaf 1) (.leaf 1))))) (.fork 3 (.leaf 1) (.leaf 1))) (.fork 4 (.fork 3 (.leaf 1) (.fork 0 (.leaf 218) (.fork 1 (.leaf 205) (.leaf 74)))) (.fork 3 (.leaf 1) (.leaf 1)))) (.fork 2 (.fork 4 (.fork 3 (.leaf 1) (.fork 0 (.fork 1 (.fork 3 (.leaf 1) (.fork 4 (.fork 2 (.leaf 147) (.leaf 92)) (.leaf 1))) (.fork 3 (.leaf 1) (.leaf 121))) (.fork 1 (.fork 3 (.leaf 1) (.fork 4 (.leaf 51) (.leaf 126))) (.leaf 117)))) (.fork 3 (.leaf 1) (.leaf 1))) (.fork 4 (.fork 3 (.leaf 1) (.fork 0 (.fork 1 (.leaf 82) (.leaf 26)) (.fork 1 (.leaf 80) (.leaf 71)))) (.fork 3 (.leaf 1) (.leaf 1)))))) (.fork 4 (.fork 3 (.fork 0 (.fork 4 (.leaf 0) (.fork 2 (.fork 1 (.fork 0 (.fork 3 (.fork 4 (.leaf 0) (.fork 2 (.fork 1 (.fork 0 (.fork 4 (.leaf 0) (.leaf 236)) (.leaf 77)) (.leaf 177)) (.leaf 172))) (.leaf 0)) (.fork 3 (.fork 4 (.leaf 0) (.leaf 28)) (.leaf 0))) (.leaf 233)) (.leaf 190))) (.leaf 0)) (.leaf 0)) (.fork 0 (.fork 2 (.fork 3 (.fork 4 (.fork 0 (.fork 1 (.fork 2 (.fork 3 (.fork 4 (.fork 1 (.fork 0 (.fork 3 (.fork 4 (.leaf 199) (.leaf 202)) (.leaf 198)) (.fork 3 (.leaf 4) (.leaf 175))) (.leaf 168)) (.fork 1 (.leaf 1) (.leaf 241))) (.fork 4 (.fork 1 (.leaf 196) (.leaf 8)) (.fork 1 (.leaf 203) (.leaf 167)))) (.leaf 187)) (.leaf 264)) (.fork 1 (.fork 3 (.fork 4 (.fork 2 (.fork 1 (.leaf 173) (.leaf 102)) (.leaf 159)) (.fork 2 (.fork 1 (.leaf 1) (.leaf 139)) (.leaf 32))) (.fork 4 (.leaf 106) (.fork 2 (.leaf 3) (.leaf 157)))) (.fork 3 (.leaf 239) (.leaf 143)))) (.fork 0 (.fork 2 (.fork 1 (.fork 3 (.leaf 1) (.fork 4 (.fork 1 (.leaf 207) (.leaf 208)) (.leaf 179))) (.leaf 219)) (.leaf 214)) (.fork 2 (.fork 1 (.fork 3 (.leaf 1) (.fork 4 (.fork 1 (.leaf 162) (.leaf 138)) (.leaf 1))) (.fork 3 (.leaf 1) (.leaf 1))) (.fork 1 (.leaf 210) (.leaf 211))))) (.fork 4 (.fork 1 (.fork 0 (.fork 2 (.fork 1 (.fork 3 (.fork 4 (.leaf 0) (.leaf 180)) (.leaf 0)) (.leaf 232)) (.leaf 215)) (.fork 3 (.fork 4 (.leaf 0) (.fork 2 (.leaf 176) (.leaf 165))) (.leaf 0))) (.fork 0 (.leaf 266) (.leaf 161))) (.fork 1 (.fork 0 (.fork 2 (.fork 1 (.fork 3 (.fork 4 (.leaf 206) (.leaf 209)) (.leaf 201)) (.leaf 193)) (.leaf 213)) (.fork 2 (.fork 3 (.fork 4 (.leaf 166) (.leaf 188)) (.fork 1 (.leaf 44) (.leaf 105))) (.leaf 156))) (.fork 0 (.fork 2 (.fork 3 (.leaf 235) (.leaf 265)) (.leaf 213)) (.fork 2 (.fork 3 (.leaf 89) (.leaf 99)) (.leaf 128)))))) (.fork 3 (.fork 4 (.leaf 195) (.fork 0 (.leaf 217) (.leaf 185))) (.fork 4 (.leaf 223) (.leaf 216)))) (.fork 2 (.fork 3 (.fork 4 (.fork 0 (.fork 1 (.fork 3 (.fork 4 (.leaf 96) (.fork 2 (.leaf 144) (.leaf 134))) (.leaf 64)) (.leaf 12)) (.fork 1 (.leaf 137) (.leaf 127))) (.fork 0 (.fork 2 (.fork 1 (.fork 3 (.leaf 1) (.fork 4 (.leaf 61) (.leaf 1))) (.fork 3 (.leaf 1) (.leaf 33))) (.fork 1 (.leaf 34) (.leaf 49))) (.fork 2 (.fork 1 (.fork 3 (.leaf 1) (.leaf 88)) (.leaf 43)) (.fork 1 (.leaf 55) (.leaf 112))))) (.fork 4 (.fork 1 (.fork 0 (.fork 3 (.leaf 108) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.fork 1 (.fork 0 (.fork 2 (.leaf 16) (.leaf 152)) (.leaf 148)) (.fork 0 (.fork 2 (.leaf 59) (.leaf 85)) (.leaf 124))))) (.fork 3 (.fork 4 (.leaf 15) (.fork 0 (.leaf 197) (.leaf 10))) (.leaf 22)))))) (.fork 3 (.fork 4 (.fork 0 (.fork 3 (.fork 4 (.fork 1 (.fork 0 (.fork 2 (.leaf 135) (.leaf 130)) (.leaf 120)) (.leaf 115)) (.fork 1 (.fork 2 (.fork 0 (.fork 4 (.leaf 50) (.leaf 1)) (.leaf 122)) (.leaf 30)) (.leaf 70))) (.fork 4 (.leaf 0) (.fork 2 (.fork 1 (.leaf 131) (.leaf 83)) (.leaf 5)))) (.fork 3 (.fork 4 (.leaf 11) (.fork 1 (.fork 2 (.leaf 79) (.leaf 40)) (.leaf 23))) (.fork 4 (.leaf 0) (.leaf 113)))) (.fork 0 (.fork 2 (.fork 4 (.fork 3 (.leaf 1) (.fork 1 (.fork 0 (.fork 3 (.leaf 1) (.leaf 125)) (.leaf 53)) (.leaf 114))) (.fork 3 (.leaf 1) (.leaf 1))) (.fork 4 (.fork 3 (.leaf 1) (.leaf 110)) (.fork 3 (.leaf 1) (.leaf 1)))) (.fork 4 (.fork 3 (.fork 1 (.leaf 1) (.leaf 35)) (.fork 2 (.leaf 38) (.leaf 103))) (.fork 2 (.fork 3 (.leaf 1) (.leaf 1)) (.fork 3 (.leaf 1) (.leaf 93)))))) (.fork 4 (.leaf 0) (.fork 0 (.fork 2 (.fork 3 (.fork 4 (.leaf 123) (.fork 0 (.fork 2 (.fork 1 (.leaf 57) (.leaf 118)) (.leaf 76)) (.fork 2 (.leaf 119) (.leaf 14)))) (.fork 4 (.leaf 0) (.leaf 84))) (.fork 3 (.leaf 9) (.leaf 116))) (.fork 3 (.fork 4 (.leaf 75) (.fork 2 (.leaf 109) (.leaf 100))) (.leaf 78))))))) (.fork 4 (.leaf 0) (.fork 3 (.fork 4 (.leaf 0) (.fork 0 (.fork 2 (.fork 1 (.fork 4 (.leaf 0) (.fork 0 (.fork 3 (.fork 2 (.fork 1 (.fork 0 (.leaf 201) (.leaf 212)) (.leaf 204)) (.leaf 184)) (.leaf 0)) (.fork 3 (.fork 2 (.fork 1 (.leaf 0) (.leaf 0)) (.leaf 0)) (.leaf 0)))) (.fork 0 (.fork 4 (.leaf 0) (.fork 3 (.fork 2 (.leaf 191) (.leaf 184)) (.leaf 0))) (.fork 4 (.leaf 0) (.fork 3 (.leaf 2) (.leaf 0))))) (.fork 1 (.leaf 183) (.leaf 181))) (.fork 2 (.fork 4 (.leaf 0) (.fork 0 (.fork 1 (.leaf 0) (.leaf 0)) (.leaf 0))) (.leaf 0)))) (.leaf 0))))
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.JumpCover
