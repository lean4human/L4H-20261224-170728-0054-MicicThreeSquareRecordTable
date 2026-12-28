import FastRange
namespace Micic.Center
theorem ok55367680p0 : check 55367680 320 640 6144 12718 192 5 920576 = true := by decide +kernel
theorem ok55367680p1 : check 55367681 320 640 6144 12719 191 8 920576 = true := by decide +kernel
theorem win55367680 : region 55367680 57208832 :=
  spanOK (base:=38797312) (k:=55367680) (len:=920576)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ok55367680p0 ok55367680p1
end Micic.Center
