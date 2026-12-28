import FastRange
namespace Micic.Center
theorem ok123038720p0 : check 123038720 400 800 8704 19034 214 5 1596160 = true := by decide +kernel
theorem ok123038720p1 : check 123038721 400 800 8704 19035 213 8 1596160 = true := by decide +kernel
theorem win123038720 : region 123038720 126231040 :=
  spanOK (base:=116654080) (k:=123038720) (len:=1596160)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok123038720p0 ok123038720p1
end Micic.Center
