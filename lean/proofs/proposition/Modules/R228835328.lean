import FastRange
namespace Micic.Center
theorem ok228835328p0 : check 228835328 448 896 12288 26038 187 5 1841152 = true := by decide +kernel
theorem ok228835328p1 : check 228835329 448 896 12288 26037 188 8 1841152 = true := by decide +kernel
theorem win228835328 : region 228835328 232517632 :=
  spanOK (base:=155189248) (k:=228835328) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok228835328p0 ok228835328p1
end Micic.Center
