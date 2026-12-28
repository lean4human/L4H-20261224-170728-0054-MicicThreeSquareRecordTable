import FastRange
namespace Micic.Center
theorem ok203059200p0 : check 203059200 448 896 12288 24508 199 5 1841152 = true := by decide +kernel
theorem ok203059200p1 : check 203059201 448 896 12288 24509 198 8 1841152 = true := by decide +kernel
theorem win203059200 : region 203059200 206741504 :=
  spanOK (base:=155189248) (k:=203059200) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok203059200p0 ok203059200p1
end Micic.Center
