import FastRange
namespace Micic.Center
theorem ok188329984p0 : check 188329984 448 896 12288 23590 206 5 1841152 = true := by decide +kernel
theorem ok188329984p1 : check 188329985 448 896 12288 23589 206 8 1841152 = true := by decide +kernel
theorem win188329984 : region 188329984 192012288 :=
  spanOK (base:=155189248) (k:=188329984) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok188329984p0 ok188329984p1
end Micic.Center
