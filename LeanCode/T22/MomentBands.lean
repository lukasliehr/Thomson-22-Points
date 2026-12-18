import T22.MomentDomain

/-! Distinct pair intervals and their downward square-root hints.
Every interval has positive width and its upper endpoint is below one. -/
noncomputable section
namespace T22.Moment.Interval
set_option maxRecDepth 4096

def entry0 : Entry :=
  ⟨⟨0, 0, 115, 5887448094094637439⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry1 : Entry :=
  ⟨⟨1, 669956, 435, 6536395216250497458⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry2 : Entry :=
  ⟨⟨1, 809978, 115, 6253704683218265742⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry3 : Entry :=
  ⟨⟨1, 809978, 435, 6686057877721308586⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry4 : Entry :=
  ⟨⟨1, 950000, 435, 6878174499609088721⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry5 : Entry :=
  ⟨⟨1, 950000, 475, 6944193284588146304⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry6 : Entry :=
  ⟨⟨1, 990000, 435, 6942184986293066605⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry7 : Entry :=
  ⟨⟨1, 1025000, 435, 7001936740981935758⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry8 : Entry :=
  ⟨⟨1, 1027000, 435, 7005461502573770619⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry9 : Entry :=
  ⟨⟨1, 1035000, 435, 7019683147252855901⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry10 : Entry :=
  ⟨⟨1, 1056000, 435, 7057966270580383500⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry11 : Entry :=
  ⟨⟨1, 1120000, 435, 7183655948588948729⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry12 : Entry :=
  ⟨⟨1, 1120000, 475, 7258966277759259335⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry13 : Entry :=
  ⟨⟨1, 1133000, 475, 7287136564609793300⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry14 : Entry :=
  ⟨⟨2, 1699956, 475, 6863959800881193850⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry15 : Entry :=
  ⟨⟨2, 1900000, 475, 7032121917444239586⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry16 : Entry :=
  ⟨⟨2, 1940000, 475, 7069615637464831223⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry17 : Entry :=
  ⟨⟨2, 1975000, 475, 7103574508076045077⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry18 : Entry :=
  ⟨⟨2, 1977000, 475, 7105548313293606749⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry19 : Entry :=
  ⟨⟨2, 1985000, 475, 7113480072560291182⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry20 : Entry :=
  ⟨⟨2, 2006000, 475, 7134581998072430446⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry21 : Entry :=
  ⟨⟨2, 2060000, 475, 7190766814033872152⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry22 : Entry :=
  ⟨⟨3, 334978, 475, 9166900234621157613⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry23 : Entry :=
  ⟨⟨3, 334978, 795, 10720989796490326805⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry24 : Entry :=
  ⟨⟨3, 475000, 550, 10127393670836666162⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry25 : Entry :=
  ⟨⟨3, 475000, 552, 10137796748742194569⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry26 : Entry :=
  ⟨⟨3, 475000, 560, 10179731971185751565⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry27 : Entry :=
  ⟨⟨3, 475000, 581, 10292337119907728152⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry28 : Entry :=
  ⟨⟨3, 475000, 795, 11704114719613056394⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry29 : Entry :=
  ⟨⟨3, 515000, 795, 12038585308576920076⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry30 : Entry :=
  ⟨⟨3, 550000, 795, 12356041264304309521⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry31 : Entry :=
  ⟨⟨3, 552000, 795, 12374948760083872696⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry32 : Entry :=
  ⟨⟨3, 560000, 795, 12451456127293806620⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry33 : Entry :=
  ⟨⟨3, 581000, 795, 12659242088545832703⟩, by constructor <;> norm_num [Band.lo, Band.hi, Band.c, Price.pathMin]⟩

def entry : ℕ → Entry
  | 0 => entry0
  | 1 => entry1
  | 2 => entry2
  | 3 => entry3
  | 4 => entry4
  | 5 => entry5
  | 6 => entry6
  | 7 => entry7
  | 8 => entry8
  | 9 => entry9
  | 10 => entry10
  | 11 => entry11
  | 12 => entry12
  | 13 => entry13
  | 14 => entry14
  | 15 => entry15
  | 16 => entry16
  | 17 => entry17
  | 18 => entry18
  | 19 => entry19
  | 20 => entry20
  | 21 => entry21
  | 22 => entry22
  | 23 => entry23
  | 24 => entry24
  | 25 => entry25
  | 26 => entry26
  | 27 => entry27
  | 28 => entry28
  | 29 => entry29
  | 30 => entry30
  | 31 => entry31
  | 32 => entry32
  | 33 => entry33
  | _ => entry0

end T22.Moment.Interval
