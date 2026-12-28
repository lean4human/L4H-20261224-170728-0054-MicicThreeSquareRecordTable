import FastRange
namespace Micic.Center
theorem ok221470720p0 : check 221470720 448 896 12288 25610 190 5 1841152 = true := by decide +kernel
theorem ok221470720p1 : check 221470721 448 896 12288 25611 190 8 1841152 = true := by decide +kernel
theorem win221470720 : region 221470720 225153024 :=
  spanOK (base:=155189248) (k:=221470720) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok221470720p0 ok221470720p1
end Micic.Center
