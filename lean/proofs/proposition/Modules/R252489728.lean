import FastRange
namespace Micic.Center
theorem ok252489728p0 : check 252489728 464 928 14336 27356 209 5 2305024 = true := by decide +kernel
theorem ok252489728p1 : check 252489729 464 928 14336 27355 209 8 2305024 = true := by decide +kernel
theorem win252489728 : region 252489728 257099776 :=
  spanOK (base:=243269632) (k:=252489728) (len:=2305024)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok252489728p0 ok252489728p1
end Micic.Center
