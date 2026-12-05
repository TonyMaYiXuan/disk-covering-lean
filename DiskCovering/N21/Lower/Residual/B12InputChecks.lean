module

public import DiskCovering.N21.Lower.Residual.B12Input
meta import DiskCovering.N21.Lower.Residual.B12Input

@[expose] public section

/-! Pure rejection checks of the production B12 format. These structural
checks do not replace the actual network, shape or coefficient gates. -/
namespace DiskCovering.N21.Residual.B12InputChecks

theorem zero_response_denominator : (B12Input.decode ⟨5, "l c 2 0 7lieexzx4kxs"⟩).isNone = true := by
  native_decide

theorem negative_response_denominator : (B12Input.decode ⟨5, "l c 2 -1 7lieexzx4kxs"⟩).isNone = true := by
  native_decide

theorem zero_taylor_denominator : (B12Input.decode ⟨5, "l c 2 2qgpckvng1s 0"⟩).isNone = true := by
  native_decide

theorem truncated : (B12Input.decode ⟨1111, "l c 2 2qgpckvng1s 7lieexzx4kxs 5 0 17 1 @1,17 @19,18 2 @2i,18 3 @3r,18 4 @50,18 12 0 f 0 1 f 0 2 f 0 3 f 0 4 f 0 5 f 0 6 f 0 7 f 0 8 f 0 9 f 0 a f 0 b f 0 c f 0 d f 0 e f 0 f f 0 g f 0 h f 0 i f 0 j f 0 k f 0 l f 0 m f 0 n f 0 o f 0 p f 0 q f 0 r f 0 s f 0 t f 0 u f 0 v f 0 w f 0 x f 0 y f 0 z f 0 10 f 0 11 f 0 5 0 3c 0 @1,3b 1 @3e,3d 2 @6s,3d 3 @a6,3d 4 @dk,3d b 0 c @e,b 0 1 @e,d 2 @s,d 3 @16,d 4 @1k,d 5 @1y,d 6 @2c,d 7 @2q,d 8 @34,d 9 @34,d a @34,c"⟩).isNone = true := by
  native_decide

theorem trailing_data : (B12Input.decode ⟨1113, "l c 2 2qgpckvng1s 7lieexzx4kxs 5 0 17 1 @1,17 @19,18 2 @2i,18 3 @3r,18 4 @50,18 12 0 f 0 1 f 0 2 f 0 3 f 0 4 f 0 5 f 0 6 f 0 7 f 0 8 f 0 9 f 0 a f 0 b f 0 c f 0 d f 0 e f 0 f f 0 g f 0 h f 0 i f 0 j f 0 k f 0 l f 0 m f 0 n f 0 o f 0 p f 0 q f 0 r f 0 s f 0 t f 0 u f 0 v f 0 w f 0 x f 0 y f 0 z f 0 10 f 0 11 f 0 5 0 3c 0 @1,3b 1 @3e,3d 2 @6s,3d 3 @a6,3d 4 @dk,3d b 0 c @e,b 0 1 @e,d 2 @s,d 3 @16,d 4 @1k,d 5 @1y,d 6 @2c,d 7 @2q,d 8 @34,d 9 @34,d a @34,d 0"⟩).isNone = true := by
  native_decide

theorem weight_row_order : (B12Input.decode ⟨1112, "l c 2 2qgpckvng1s 7lieexzx4kxs 5 1 17 1 @1,17 @19,18 2 @2i,18 3 @3r,18 4 @50,18 12 0 f 0 1 f 0 2 f 0 3 f 0 4 f 0 5 f 0 6 f 0 7 f 0 8 f 0 9 f 0 a f 0 b f 0 c f 0 d f 0 e f 0 f f 0 g f 0 h f 0 i f 0 j f 0 k f 0 l f 0 m f 0 n f 0 o f 0 p f 0 q f 0 r f 0 s f 0 t f 0 u f 0 v f 0 w f 0 x f 0 y f 0 z f 0 10 f 0 11 f 0 5 0 3c 0 @1,3b 1 @3e,3d 2 @6s,3d 3 @a6,3d 4 @dk,3d b 0 c @e,b 0 1 @e,d 2 @s,d 3 @16,d 4 @1k,d 5 @1y,d 6 @2c,d 7 @2q,d 8 @34,d 9 @34,d a @34,d"⟩).isNone = true := by
  native_decide

theorem weight_dimension : (B12Input.decode ⟨1112, "l c 2 2qgpckvng1s 7lieexzx4kxs 5 0 16 1 @1,17 17 @c,b @8,w 2 @19,18 3 @2i,18 4 @3r,18 12 0 f 0 1 f 0 2 f 0 3 f 0 4 f 0 5 f 0 6 f 0 7 f 0 8 f 0 9 f 0 a f 0 b f 0 c f 0 d f 0 e f 0 f f 0 g f 0 h f 0 i f 0 j f 0 k f 0 l f 0 m f 0 n f 0 o f 0 p f 0 q f 0 r f 0 s f 0 t f 0 u f 0 v f 0 w f 0 x f 0 y f 0 z f 0 10 f 0 11 f 0 5 0 3c 0 @1,3b 1 @3e,3d 2 @6s,3d 3 @a6,3d 4 @dk,3d b 0 c @e,b 0 1 @e,d 2 @s,d 3 @16,d 4 @1k,d 5 @1y,d 6 @2c,d 7 @2q,d 8 @34,d 9 @34,d a @34,d"⟩).isNone = true := by
  native_decide

theorem zero_rod_weight : (B12Input.decode ⟨1112, "l c 2 2qgpckvng1s 7lieexzx4kxs 5 0 17 0 1 @1,16 17 @c,b @8,w 2 @19,18 3 @2i,18 4 @3r,18 12 0 f 0 1 f 0 2 f 0 3 f 0 4 f 0 5 f 0 6 f 0 7 f 0 8 f 0 9 f 0 a f 0 b f 0 c f 0 d f 0 e f 0 f f 0 g f 0 h f 0 i f 0 j f 0 k f 0 l f 0 m f 0 n f 0 o f 0 p f 0 q f 0 r f 0 s f 0 t f 0 u f 0 v f 0 w f 0 x f 0 y f 0 z f 0 10 f 0 11 f 0 5 0 3c 0 @1,3b 1 @3e,3d 2 @6s,3d 3 @a6,3d 4 @dk,3d b 0 c @e,b 0 1 @e,d 2 @s,d 3 @16,d 4 @1k,d 5 @1y,d 6 @2c,d 7 @2q,d 8 @34,d 9 @34,d a @34,d"⟩).isNone = true := by
  native_decide

theorem original_key_order : (B12Input.decode ⟨1112, "l c 2 2qgpckvng1s 7lieexzx4kxs 5 0 17 1 @1,17 @19,18 2 @2i,18 3 @3r,18 4 @50,18 12 1 f 0 1 f 0 2 f 0 3 f 0 4 f 0 5 f 0 6 f 0 7 f 0 8 f 0 9 f 0 a f 0 b f 0 c f 0 d f 0 e f 0 f f 0 g f 0 h f 0 i f 0 j f 0 k f 0 l f 0 m f 0 n f 0 o f 0 p f 0 q f 0 r f 0 s f 0 t f 0 u f 0 v f 0 w f 0 x f 0 y f 0 z f 0 10 f 0 11 f 0 5 0 3c 0 @1,3b 1 @3e,3d 2 @6s,3d 3 @a6,3d 4 @dk,3d b 0 c @e,b 0 1 @e,d 2 @s,d 3 @16,d 4 @1k,d 5 @1y,d 6 @2c,d 7 @2q,d 8 @34,d 9 @34,d a @34,d"⟩).isNone = true := by
  native_decide

theorem mask_out_of_range : (B12Input.decode ⟨1112, "l c 2 2qgpckvng1s 7lieexzx4kxs 5 0 17 1 @1,17 @19,18 2 @2i,18 3 @3r,18 4 @50,18 12 0 74 0 1 f 0 2 f 0 3 f 0 4 f 0 5 f 0 6 f 0 7 f 0 8 f 0 9 f 0 a f 0 b f 0 c f 0 d f 0 e f 0 f f 0 g f 0 h f 0 i f 0 j f 0 k f 0 l f 0 m f 0 n f 0 o f 0 p f 0 q f 0 r f 0 s f 0 t f 0 u f 0 v f 0 w f 0 x f 0 y f 0 z f 0 10 f 0 11 f 0 5 0 3c 0 @1,3b 1 @3e,3d 2 @6s,3d 3 @a6,3d 4 @dk,3d b 0 c @e,b 0 1 @e,d 2 @s,d 3 @16,d 4 @1k,d 5 @1y,d 6 @2c,d 7 @2q,d 8 @34,d 9 @34,d a @34,d"⟩).isNone = true := by
  native_decide

theorem template_out_of_range : (B12Input.decode ⟨1112, "l c 2 2qgpckvng1s 7lieexzx4kxs 5 0 17 1 @1,17 @19,18 2 @2i,18 3 @3r,18 4 @50,18 12 0 f 5 1 f 0 2 f 0 3 f 0 4 f 0 5 f 0 6 f 0 7 f 0 8 f 0 9 f 0 a f 0 b f 0 c f 0 d f 0 e f 0 f f 0 g f 0 h f 0 i f 0 j f 0 k f 0 l f 0 m f 0 n f 0 o f 0 p f 0 q f 0 r f 0 s f 0 t f 0 u f 0 v f 0 w f 0 x f 0 y f 0 z f 0 10 f 0 11 f 0 5 0 3c 0 @1,3b 1 @3e,3d 2 @6s,3d 3 @a6,3d 4 @dk,3d b 0 c @e,b 0 1 @e,d 2 @s,d 3 @16,d 4 @1k,d 5 @1y,d 6 @2c,d 7 @2q,d 8 @34,d 9 @34,d a @34,d"⟩).isNone = true := by
  native_decide

theorem response_row_order : (B12Input.decode ⟨1112, "l c 2 2qgpckvng1s 7lieexzx4kxs 5 0 17 1 @1,17 @19,18 2 @2i,18 3 @3r,18 4 @50,18 12 0 f 0 1 f 0 2 f 0 3 f 0 4 f 0 5 f 0 6 f 0 7 f 0 8 f 0 9 f 0 a f 0 b f 0 c f 0 d f 0 e f 0 f f 0 g f 0 h f 0 i f 0 j f 0 k f 0 l f 0 m f 0 n f 0 o f 0 p f 0 q f 0 r f 0 s f 0 t f 0 u f 0 v f 0 w f 0 x f 0 y f 0 z f 0 10 f 0 11 f 0 5 1 3c 0 @1,3b @3e,3e 2 @6s,3d 3 @a6,3d 4 @dk,3d b 0 c @e,b 0 1 @e,d 2 @s,d 3 @16,d 4 @1k,d 5 @1y,d 6 @2c,d 7 @2q,d 8 @34,d 9 @34,d a @34,d"⟩).isNone = true := by
  native_decide

theorem response_dimension : (B12Input.decode ⟨1112, "l c 2 2qgpckvng1s 7lieexzx4kxs 5 0 17 1 @1,17 @19,18 2 @2i,18 3 @3r,18 4 @50,18 12 0 f 0 1 f 0 2 f 0 3 f 0 4 f 0 5 f 0 6 f 0 7 f 0 8 f 0 9 f 0 a f 0 b f 0 c f 0 d f 0 e f 0 f f 0 g f 0 h f 0 i f 0 j f 0 k f 0 l f 0 m f 0 n f 0 o f 0 p f 0 q f 0 r f 0 s f 0 t f 0 u f 0 v f 0 w f 0 x f 0 y f 0 z f 0 10 f 0 11 f 0 5 0 3b 0 @1,3b 1 3c @d,b @8,31 2 @3e,3d 3 @6s,3d 4 @a6,3d b 0 c @e,b 0 1 @e,d 2 @s,d 3 @16,d 4 @1k,d 5 @1y,d 6 @2c,d 7 @2q,d 8 @34,d 9 @34,d a @34,d"⟩).isNone = true := by
  native_decide

theorem taylor_row_order : (B12Input.decode ⟨1112, "l c 2 2qgpckvng1s 7lieexzx4kxs 5 0 17 1 @1,17 @19,18 2 @2i,18 3 @3r,18 4 @50,18 12 0 f 0 1 f 0 2 f 0 3 f 0 4 f 0 5 f 0 6 f 0 7 f 0 8 f 0 9 f 0 a f 0 b f 0 c f 0 d f 0 e f 0 f f 0 g f 0 h f 0 i f 0 j f 0 k f 0 l f 0 m f 0 n f 0 o f 0 p f 0 q f 0 r f 0 s f 0 t f 0 u f 0 v f 0 w f 0 x f 0 y f 0 z f 0 10 f 0 11 f 0 5 0 3c 0 @1,3b 1 @3e,3d 2 @6s,3d 3 @a6,3d 4 @dk,3d b 1 c @e,b 0 @e,e 2 @s,d 3 @16,d 4 @1k,d 5 @1y,d 6 @2c,d 7 @2q,d 8 @34,d 9 @34,d a @34,d"⟩).isNone = true := by
  native_decide

end DiskCovering.N21.Residual.B12InputChecks
