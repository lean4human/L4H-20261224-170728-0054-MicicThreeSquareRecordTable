import FastRange
namespace Micic.Center
theorem ok126231040p0 : check 126231040 400 800 8704 19284 211 5 1596160 = true := by decide +kernel
theorem ok126231040p1 : check 126231041 400 800 8704 19285 210 8 1596160 = true := by decide +kernel
theorem win126231040 : region 126231040 129423360 :=
  spanOK (base:=116654080) (k:=126231040) (len:=1596160)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok126231040p0 ok126231040p1
end Micic.Center
