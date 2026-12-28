import FastRange
namespace Micic.Center
theorem ok162553856p0 : check 162553856 448 896 12288 21890 221 5 1841152 = true := by decide +kernel
theorem ok162553856p1 : check 162553857 448 896 12288 21889 222 8 1841152 = true := by decide +kernel
theorem win162553856 : region 162553856 166236160 :=
  spanOK (base:=155189248) (k:=162553856) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok162553856p0 ok162553856p1
end Micic.Center
