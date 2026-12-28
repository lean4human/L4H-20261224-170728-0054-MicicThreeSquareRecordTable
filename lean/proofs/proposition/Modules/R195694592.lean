import FastRange
namespace Micic.Center
theorem ok195694592p0 : check 195694592 448 896 12288 24054 202 5 1841152 = true := by decide +kernel
theorem ok195694592p1 : check 195694593 448 896 12288 24053 202 8 1841152 = true := by decide +kernel
theorem win195694592 : region 195694592 199376896 :=
  spanOK (base:=155189248) (k:=195694592) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok195694592p0 ok195694592p1
end Micic.Center
