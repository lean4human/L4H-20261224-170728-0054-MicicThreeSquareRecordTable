import FastRange
namespace Micic.Center
theorem ok261709824p0 : check 261709824 464 928 14336 27856 205 5 2305024 = true := by decide +kernel
theorem ok261709824p1 : check 261709825 464 928 14336 27857 205 8 2305024 = true := by decide +kernel
theorem win261709824 : region 261709824 266319872 :=
  spanOK (base:=243269632) (k:=261709824) (len:=2305024)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok261709824p0 ok261709824p1
end Micic.Center
