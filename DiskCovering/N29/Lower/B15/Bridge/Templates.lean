module

public import DiskCovering.N29.Lower.B15.Bridge.Labels

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
def templates : Vector (Vector (Vertex × Vertex × Vertex) 14) 4 := #v[#v[(0,1,2),(0,2,10),(0,9,10),(2,3,10),(3,4,11),(3,10,11),(4,5,11),(5,6,11),(6,7,12),(6,11,12),(7,8,12),(8,9,12),(9,10,12),(10,11,12)],#v[(0,1,2),(0,2,10),(0,9,10),(2,3,11),(2,10,11),(3,4,11),(4,5,11),(5,6,12),(5,11,12),(6,7,12),(7,8,12),(8,9,10),(8,10,12),(10,11,12)],#v[(0,1,10),(0,9,10),(1,2,10),(2,3,10),(3,4,11),(3,10,11),(4,5,11),(5,6,12),(5,11,12),(6,7,12),(7,8,12),(8,9,12),(9,10,11),(9,11,12)],#v[(0,1,10),(0,9,10),(1,2,10),(2,3,10),(3,4,11),(3,10,11),(4,5,12),(4,11,12),(5,6,12),(6,7,12),(7,8,12),(8,9,11),(8,11,12),(9,10,11)]]
def permutations : Vector (Vector Deep 3) 6 := #v[#v[0,1,2],#v[0,2,1],#v[1,0,2],#v[1,2,0],#v[2,0,1],#v[2,1,0]]
def maps : Array (Bool × Nat × Fin 4 × Bool × Shell × Fin 6) := #[
  (false,1016276553,2,false,0,0),
  (false,512910921,3,false,0,0),
  (false,449990217,2,false,4,5),
  (false,261252297,2,false,9,0),
  (false,198331593,3,false,4,5),
  (false,190466505,2,false,3,5),
  (false,166874265,2,false,8,0),
  (false,159009177,3,false,3,5),
  (false,158026041,2,false,2,5),
  (false,882086490,2,false,6,5),
  (false,422037810,2,false,6,0),
  (false,882061899,3,false,1,0),
  (false,378696267,2,false,5,5),
  (false,155077011,2,false,7,0),
  (false,154093875,3,false,2,5),
  (false,958770468,2,false,0,5),
  (false,858045732,3,false,0,5),
  (false,845455140,2,false,4,0),
  (false,656717220,2,false,9,5),
  (false,644126628,3,false,4,0),
  (false,642552804,2,false,3,0),
  (false,618960564,2,false,8,5),
  (false,617386740,3,false,3,0),
  (false,617190012,2,false,2,0),
  (false,614240982,2,false,7,5),
  (false,614044254,3,false,2,0),
  (false,421914918,3,false,1,5),
  (false,321190182,2,false,5,0),
  (false,614019663,2,false,1,0),
  (false,153970983,2,false,1,5),
  (true,748234305,0,false,0,0),
  (true,442124865,0,false,0,1),
  (true,227747009,1,false,0,0),
  (true,189483329,1,false,0,1),
  (true,882153090,0,false,0,2),
  (true,422988930,0,false,0,3),
  (true,378704578,1,false,0,2),
  (true,321309058,1,false,0,3),
  (true,315773507,1,true,2,0),
  (true,162686083,1,true,2,2),
  (true,843881220,0,false,0,4),
  (true,690826500,0,false,0,5),
  (true,642356036,1,false,0,4),
  (true,623224196,1,false,0,5),
  (true,617165381,1,true,2,1),
  (true,157903109,1,true,2,4),
  (true,614773894,1,true,2,3),
  (true,308599046,1,true,2,5)
]
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
