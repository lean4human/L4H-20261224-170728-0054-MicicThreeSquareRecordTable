import FastRange
namespace Micic.Center
theorem ok129423360p0 : check 129423360 400 800 8704 19532 208 5 1596160 = true := by decide +kernel
theorem ok129423360p1 : check 129423361 400 800 8704 19531 208 8 1596160 = true := by decide +kernel
theorem win129423360 : region 129423360 132615680 :=
  spanOK (base:=116654080) (k:=129423360) (len:=1596160)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok129423360p0 ok129423360p1
end Micic.Center
