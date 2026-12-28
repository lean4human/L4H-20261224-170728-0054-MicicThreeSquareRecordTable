import FastRange
namespace Micic.Center
theorem ok232517632p0 : check 232517632 448 896 12288 26250 185 5 1841152 = true := by decide +kernel
theorem ok232517632p1 : check 232517633 448 896 12288 26249 186 8 1841152 = true := by decide +kernel
theorem win232517632 : region 232517632 236199936 :=
  spanOK (base:=155189248) (k:=232517632) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok232517632p0 ok232517632p1
end Micic.Center
