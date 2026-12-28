import FastRange
namespace Micic.Center
theorem ok236199936p0 : check 236199936 448 896 12288 26458 185 5 1841152 = true := by decide +kernel
theorem ok236199936p1 : check 236199937 448 896 12288 26459 184 8 1841152 = true := by decide +kernel
theorem win236199936 : region 236199936 239882240 :=
  spanOK (base:=155189248) (k:=236199936) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok236199936p0 ok236199936p1
end Micic.Center
