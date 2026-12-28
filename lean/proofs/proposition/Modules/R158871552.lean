import FastRange
namespace Micic.Center
theorem ok158871552p0 : check 158871552 448 896 12288 21636 224 5 1841152 = true := by decide +kernel
theorem ok158871552p1 : check 158871553 448 896 12288 21635 225 8 1841152 = true := by decide +kernel
theorem win158871552 : region 158871552 162553856 :=
  spanOK (base:=155189248) (k:=158871552) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok158871552p0 ok158871552p1
end Micic.Center
