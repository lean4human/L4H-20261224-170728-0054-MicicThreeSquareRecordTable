import FastRange
namespace Micic.Center
theorem ok247879680p0 : check 247879680 464 928 14336 27102 211 5 2305024 = true := by decide +kernel
theorem ok247879680p1 : check 247879681 464 928 14336 27101 211 8 2305024 = true := by decide +kernel
theorem win247879680 : region 247879680 252489728 :=
  spanOK (base:=243269632) (k:=247879680) (len:=2305024)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok247879680p0 ok247879680p1
end Micic.Center
