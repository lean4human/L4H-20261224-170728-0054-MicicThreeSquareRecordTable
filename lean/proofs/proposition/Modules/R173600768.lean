import FastRange
namespace Micic.Center
theorem ok173600768p0 : check 173600768 448 896 12288 22634 214 5 1841152 = true := by decide +kernel
theorem ok173600768p1 : check 173600769 448 896 12288 22633 215 8 1841152 = true := by decide +kernel
theorem win173600768 : region 173600768 177283072 :=
  spanOK (base:=155189248) (k:=173600768) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok173600768p0 ok173600768p1
end Micic.Center
