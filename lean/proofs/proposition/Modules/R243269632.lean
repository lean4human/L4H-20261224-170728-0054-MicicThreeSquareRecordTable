import FastRange
namespace Micic.Center
theorem ok243269632p0 : check 243269632 464 928 14336 26844 213 5 2305024 = true := by decide +kernel
theorem ok243269632p1 : check 243269633 464 928 14336 26845 213 8 2305024 = true := by decide +kernel
theorem win243269632 : region 243269632 247879680 :=
  spanOK (base:=243269632) (k:=243269632) (len:=2305024)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok243269632p0 ok243269632p1
end Micic.Center
