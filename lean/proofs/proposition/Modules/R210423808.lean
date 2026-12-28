import FastRange
namespace Micic.Center
theorem ok210423808p0 : check 210423808 448 896 12288 24954 196 5 1841152 = true := by decide +kernel
theorem ok210423808p1 : check 210423809 448 896 12288 24955 195 8 1841152 = true := by decide +kernel
theorem win210423808 : region 210423808 214106112 :=
  spanOK (base:=155189248) (k:=210423808) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok210423808p0 ok210423808p1
end Micic.Center
