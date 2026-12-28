import Block37
namespace Micic
theorem win455680 : region 455680 532480 := window (d:=544) (l:=[149]) (by decide) (by decide +kernel) (by decide +kernel)
theorem win532480 : region 532480 606208 := window (d:=576) (l:=[161]) (by decide) (by decide +kernel) (by decide +kernel)
theorem win606208 : region 606208 950272 := window (d:=768) (l:=[178]) (by decide) (by decide +kernel) (by decide +kernel)
theorem block40 : region 445 950272 := (concat (concat (concat block37 win455680) win532480) win606208)
end Micic
