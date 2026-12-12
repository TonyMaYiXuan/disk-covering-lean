module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Mesh
open DiskCovering.Geometry.Basic (length)

def Tri.names (t : Tri):Finset ℕ:={t.a,t.b,t.c}
def sets (g : Fin 9→ℕ) (p : Fin 3):Finset (Finset ℕ):=((all g p).map Tri.names).toFinset

def clean (t : Tri):Bool:=decide (t.a<30 ∧ t.b<30 ∧ t.c<30 ∧ t.a≠t.b ∧ t.a≠t.c ∧ t.b≠t.c)

def avoids (t : Tri):Bool:=decide (1∉t.names ∧ 17∉t.names)

def proper (g : Fin 9→ℕ) (p : Fin 3):Bool:=
  let fs:=all g p
  (fs.all clean) && ((fs.all avoids) && decide (fs.length=38 ∧ (sets g p).card=38))

/- Each test page covers 8,192 consecutive mixed-radix words and all
three phases. Every physical word has a recovery proof in WordIndex. -/
set_option maxRecDepth 100000 in
private theorem pages : ∀i : Fin 86,DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex.tests proper i.val=true:=by native_decide

theorem shape {g : Fin 9→ℕ} {p : Fin 3} (legal : valid g p) :
    (∀t∈all g p,t.a<30 ∧ t.b<30 ∧ t.c<30 ∧ t.a≠t.b ∧ t.a≠t.c ∧ t.b≠t.c) ∧
    (all g p).length=38 ∧ (sets g p).card=38:=by
  obtain ⟨a,c⟩:=Bool.and_eq_true_iff.mp (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex.exhaust pages legal)
  exact ⟨fun t h=>of_decide_eq_true (List.all_eq_true.mp a t h),of_decide_eq_true (Bool.and_eq_true_iff.mp c).2⟩

theorem no_tips {g : Fin 9→ℕ} {p : Fin 3} (legal : valid g p) (t : Tri) (h : t∈all g p) :
    1∉t.names ∧ 17∉t.names:=by
  have pass:=((Bool.and_eq_true_iff.mp (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex.exhaust pages legal)).2)
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).1 t h)

end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Mesh
