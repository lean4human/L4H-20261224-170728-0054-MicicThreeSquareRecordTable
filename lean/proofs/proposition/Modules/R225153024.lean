import FastRange
namespace Micic.Center
theorem ok225153024p0 : check 225153024 448 896 12288 25824 189 5 1841152 = true := by decide +kernel
theorem ok225153024p1 : check 225153025 448 896 12288 25825 189 8 1841152 = true := by decide +kernel
theorem win225153024 : region 225153024 228835328 :=
  spanOK (base:=155189248) (k:=225153024) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok225153024p0 ok225153024p1
end Micic.Center
