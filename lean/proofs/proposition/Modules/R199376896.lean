import FastRange
namespace Micic.Center
theorem ok199376896p0 : check 199376896 448 896 12288 24282 200 5 1841152 = true := by decide +kernel
theorem ok199376896p1 : check 199376897 448 896 12288 24281 201 8 1841152 = true := by decide +kernel
theorem win199376896 : region 199376896 203059200 :=
  spanOK (base:=155189248) (k:=199376896) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok199376896p0 ok199376896p1
end Micic.Center
