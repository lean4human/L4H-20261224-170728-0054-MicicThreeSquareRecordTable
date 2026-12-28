import FastRange
namespace Micic.Center
theorem ok59049984p0 : check 59049984 320 640 6144 13146 181 5 883712 = true := by decide +kernel
theorem ok59049984p1 : check 59049985 320 640 6144 13145 182 8 883712 = true := by decide +kernel
theorem win59049984 : region 59049984 60817408 :=
  spanOK (base:=38797312) (k:=59049984) (len:=883712)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok59049984p0 ok59049984p1
end Micic.Center
