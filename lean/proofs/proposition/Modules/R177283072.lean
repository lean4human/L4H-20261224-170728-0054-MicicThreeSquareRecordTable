import FastRange
namespace Micic.Center
theorem ok177283072p0 : check 177283072 448 896 12288 22876 213 5 1841152 = true := by decide +kernel
theorem ok177283072p1 : check 177283073 448 896 12288 22877 212 8 1841152 = true := by decide +kernel
theorem win177283072 : region 177283072 180965376 :=
  spanOK (base:=155189248) (k:=177283072) (len:=1841152)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok177283072p0 ok177283072p1
end Micic.Center
