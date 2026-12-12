import Barratt.Steenrod.Certificates.Batch
import Barratt.Steenrod.Certificates.Book
import Barratt.Steenrod.Certificates.Pivot1

/-! Finite certificate, split into independent kernel computations. -/
namespace Barratt.Steen.Cert
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem good1Pre16 : every 16 (p1.verify book) = true := by decide +kernel
theorem good1Case16 : p1.verify book 16 = true := by decide +kernel
theorem good1Pre17 : every 17 (p1.verify book) = true := more good1Pre16 good1Case16
theorem good1Case17 : p1.verify book 17 = true := by decide +kernel
theorem good1Pre18 : every 18 (p1.verify book) = true := more good1Pre17 good1Case17
theorem good1Case18 : p1.verify book 18 = true := by decide +kernel
theorem good1Pre19 : every 19 (p1.verify book) = true := more good1Pre18 good1Case18
theorem good1Case19 : p1.verify book 19 = true := by decide +kernel
theorem good1Pre20 : every 20 (p1.verify book) = true := more good1Pre19 good1Case19
theorem good1Case20 : p1.verify book 20 = true := by decide +kernel
theorem good1Pre21 : every 21 (p1.verify book) = true := more good1Pre20 good1Case20
theorem good1Case21 : p1.verify book 21 = true := by decide +kernel
theorem good1Pre22 : every 22 (p1.verify book) = true := more good1Pre21 good1Case21
theorem good1Case22 : p1.verify book 22 = true := by decide +kernel
theorem good1Pre23 : every 23 (p1.verify book) = true := more good1Pre22 good1Case22
theorem good1Case23 : p1.verify book 23 = true := by decide +kernel
theorem good1Pre24 : every 24 (p1.verify book) = true := more good1Pre23 good1Case23
theorem good1Case24 : p1.verify book 24 = true := by decide +kernel
theorem good1Pre25 : every 25 (p1.verify book) = true := more good1Pre24 good1Case24
theorem good1Case25 : p1.verify book 25 = true := by decide +kernel
theorem good1Pre26 : every 26 (p1.verify book) = true := more good1Pre25 good1Case25
theorem good1Case26 : p1.verify book 26 = true := by decide +kernel
theorem good1Pre27 : every 27 (p1.verify book) = true := more good1Pre26 good1Case26
theorem good1Case27 : p1.verify book 27 = true := by decide +kernel
theorem good1Pre28 : every 28 (p1.verify book) = true := more good1Pre27 good1Case27
theorem good1Case28 : p1.verify book 28 = true := by decide +kernel
theorem good1Pre29 : every 29 (p1.verify book) = true := more good1Pre28 good1Case28
theorem good1Case29 : p1.verify book 29 = true := by decide +kernel
theorem good1Pre30 : every 30 (p1.verify book) = true := more good1Pre29 good1Case29
theorem good1Case30 : p1.verify book 30 = true := by decide +kernel
theorem good1Pre31 : every 31 (p1.verify book) = true := more good1Pre30 good1Case30
theorem good1Case31 : p1.verify book 31 = true := by decide +kernel
theorem good1Pre32 : every 32 (p1.verify book) = true := more good1Pre31 good1Case31
theorem good1Case32 : p1.verify book 32 = true := by decide +kernel
theorem good1Pre33 : every 33 (p1.verify book) = true := more good1Pre32 good1Case32
theorem good1Case33 : p1.verify book 33 = true := by decide +kernel
theorem good1Pre34 : every 34 (p1.verify book) = true := more good1Pre33 good1Case33
theorem good1Case34 : p1.verify book 34 = true := by decide +kernel
theorem good1Pre35 : every 35 (p1.verify book) = true := more good1Pre34 good1Case34
theorem good1Case35 : p1.verify book 35 = true := by decide +kernel
theorem good1Pre36 : every 36 (p1.verify book) = true := more good1Pre35 good1Case35
theorem good1Case36 : p1.verify book 36 = true := by decide +kernel
theorem good1Pre37 : every 37 (p1.verify book) = true := more good1Pre36 good1Case36
theorem good1Part37_144 : every 144 (p1.check book 37) = true := by decide +kernel
theorem good1Part37_231b : every 87 (fun x => p1.check book 37 (144+x)) = true := by decide +kernel
theorem good1Case37 : p1.verify book 37 = true := join good1Part37_144 good1Part37_231b (by decide +kernel)
theorem good1Pre38 : every 38 (p1.verify book) = true := more good1Pre37 good1Case37
theorem good1Part38_144 : every 144 (p1.check book 38) = true := by decide +kernel
theorem good1Part38_252b : every 108 (fun x => p1.check book 38 (144+x)) = true := by decide +kernel
theorem good1Case38 : p1.verify book 38 = true := join good1Part38_144 good1Part38_252b (by decide +kernel)
theorem good1Pre39 : every 39 (p1.verify book) = true := more good1Pre38 good1Case38
theorem good1Part39_144 : every 144 (p1.check book 39) = true := by decide +kernel
theorem good1Part39_270b : every 126 (fun x => p1.check book 39 (144+x)) = true := by decide +kernel
theorem good1Case39 : p1.verify book 39 = true := join good1Part39_144 good1Part39_270b (by decide +kernel)
theorem good1Pre40 : every 40 (p1.verify book) = true := more good1Pre39 good1Case39
theorem good1Part40_144 : every 144 (p1.check book 40) = true := by decide +kernel
theorem good1Part40_288b : every 144 (fun x => p1.check book 40 (144+x)) = true := by decide +kernel
theorem good1Part40_288 : every 288 (p1.check book 40) = true := join good1Part40_144 good1Part40_288b (by decide +kernel)
theorem good1Part40_289b : every 1 (fun x => p1.check book 40 (288+x)) = true := by decide +kernel
theorem good1Case40 : p1.verify book 40 = true := join good1Part40_288 good1Part40_289b (by decide +kernel)
theorem good1Pre41 : every 41 (p1.verify book) = true := more good1Pre40 good1Case40
theorem good1Part41_144 : every 144 (p1.check book 41) = true := by decide +kernel
theorem good1Part41_288b : every 144 (fun x => p1.check book 41 (144+x)) = true := by decide +kernel
theorem good1Part41_288 : every 288 (p1.check book 41) = true := join good1Part41_144 good1Part41_288b (by decide +kernel)
theorem good1Part41_311b : every 23 (fun x => p1.check book 41 (288+x)) = true := by decide +kernel
theorem good1Case41 : p1.verify book 41 = true := join good1Part41_288 good1Part41_311b (by decide +kernel)
theorem good1Pre42 : every 42 (p1.verify book) = true := more good1Pre41 good1Case41
theorem good1Part42_144 : every 144 (p1.check book 42) = true := by decide +kernel
theorem good1Part42_288b : every 144 (fun x => p1.check book 42 (144+x)) = true := by decide +kernel
theorem good1Part42_288 : every 288 (p1.check book 42) = true := join good1Part42_144 good1Part42_288b (by decide +kernel)
theorem good1Part42_330b : every 42 (fun x => p1.check book 42 (288+x)) = true := by decide +kernel
theorem good1Case42 : p1.verify book 42 = true := join good1Part42_288 good1Part42_330b (by decide +kernel)
theorem good1Pre43 : every 43 (p1.verify book) = true := more good1Pre42 good1Case42
theorem good1Part43_144 : every 144 (p1.check book 43) = true := by decide +kernel
theorem good1Part43_288b : every 144 (fun x => p1.check book 43 (144+x)) = true := by decide +kernel
theorem good1Part43_288 : every 288 (p1.check book 43) = true := join good1Part43_144 good1Part43_288b (by decide +kernel)
theorem good1Part43_351b : every 63 (fun x => p1.check book 43 (288+x)) = true := by decide +kernel
theorem good1Case43 : p1.verify book 43 = true := join good1Part43_288 good1Part43_351b (by decide +kernel)
theorem good1Pre44 : every 44 (p1.verify book) = true := more good1Pre43 good1Case43
theorem good1Part44_144 : every 144 (p1.check book 44) = true := by decide +kernel
theorem good1Part44_288b : every 144 (fun x => p1.check book 44 (144+x)) = true := by decide +kernel
theorem good1Part44_288 : every 288 (p1.check book 44) = true := join good1Part44_144 good1Part44_288b (by decide +kernel)
theorem good1Part44_377b : every 89 (fun x => p1.check book 44 (288+x)) = true := by decide +kernel
theorem good1Case44 : p1.verify book 44 = true := join good1Part44_288 good1Part44_377b (by decide +kernel)
theorem good1Pre45 : every 45 (p1.verify book) = true := more good1Pre44 good1Case44
theorem good1Part45_144 : every 144 (p1.check book 45) = true := by decide +kernel
theorem good1Part45_288b : every 144 (fun x => p1.check book 45 (144+x)) = true := by decide +kernel
theorem good1Part45_288 : every 288 (p1.check book 45) = true := join good1Part45_144 good1Part45_288b (by decide +kernel)
theorem good1Part45_400b : every 112 (fun x => p1.check book 45 (288+x)) = true := by decide +kernel
theorem good1Case45 : p1.verify book 45 = true := join good1Part45_288 good1Part45_400b (by decide +kernel)
theorem good1Pre46 : every 46 (p1.verify book) = true := more good1Pre45 good1Case45
theorem good1Part46_144 : every 144 (p1.check book 46) = true := by decide +kernel
theorem good1Part46_288b : every 144 (fun x => p1.check book 46 (144+x)) = true := by decide +kernel
theorem good1Part46_288 : every 288 (p1.check book 46) = true := join good1Part46_144 good1Part46_288b (by decide +kernel)
theorem good1Part46_428b : every 140 (fun x => p1.check book 46 (288+x)) = true := by decide +kernel
theorem good1Case46 : p1.verify book 46 = true := join good1Part46_288 good1Part46_428b (by decide +kernel)
theorem good1Pre47 : every 47 (p1.verify book) = true := more good1Pre46 good1Case46
theorem good1Part47_144 : every 144 (p1.check book 47) = true := by decide +kernel
theorem good1Part47_288b : every 144 (fun x => p1.check book 47 (144+x)) = true := by decide +kernel
theorem good1Part47_288 : every 288 (p1.check book 47) = true := join good1Part47_144 good1Part47_288b (by decide +kernel)
theorem good1Part47_432b : every 144 (fun x => p1.check book 47 (288+x)) = true := by decide +kernel
theorem good1Part47_432 : every 432 (p1.check book 47) = true := join good1Part47_288 good1Part47_432b (by decide +kernel)
theorem good1Part47_460b : every 28 (fun x => p1.check book 47 (432+x)) = true := by decide +kernel
theorem good1Case47 : p1.verify book 47 = true := join good1Part47_432 good1Part47_460b (by decide +kernel)
theorem good1Pre48 : every 48 (p1.verify book) = true := more good1Pre47 good1Case47
theorem good1Part48_144 : every 144 (p1.check book 48) = true := by decide +kernel
theorem good1Part48_288b : every 144 (fun x => p1.check book 48 (144+x)) = true := by decide +kernel
theorem good1Part48_288 : every 288 (p1.check book 48) = true := join good1Part48_144 good1Part48_288b (by decide +kernel)
theorem good1Part48_432b : every 144 (fun x => p1.check book 48 (288+x)) = true := by decide +kernel
theorem good1Part48_432 : every 432 (p1.check book 48) = true := join good1Part48_288 good1Part48_432b (by decide +kernel)
theorem good1Part48_485b : every 53 (fun x => p1.check book 48 (432+x)) = true := by decide +kernel
theorem good1Case48 : p1.verify book 48 = true := join good1Part48_432 good1Part48_485b (by decide +kernel)
theorem good1Pre49 : every 49 (p1.verify book) = true := more good1Pre48 good1Case48
theorem good1Part49_144 : every 144 (p1.check book 49) = true := by decide +kernel
theorem good1Part49_288b : every 144 (fun x => p1.check book 49 (144+x)) = true := by decide +kernel
theorem good1Part49_288 : every 288 (p1.check book 49) = true := join good1Part49_144 good1Part49_288b (by decide +kernel)
theorem good1Part49_432b : every 144 (fun x => p1.check book 49 (288+x)) = true := by decide +kernel
theorem good1Part49_432 : every 432 (p1.check book 49) = true := join good1Part49_288 good1Part49_432b (by decide +kernel)
theorem good1Part49_515b : every 83 (fun x => p1.check book 49 (432+x)) = true := by decide +kernel
theorem good1Case49 : p1.verify book 49 = true := join good1Part49_432 good1Part49_515b (by decide +kernel)
theorem good1Pre50 : every 50 (p1.verify book) = true := more good1Pre49 good1Case49
theorem good1Part50_144 : every 144 (p1.check book 50) = true := by decide +kernel
theorem good1Part50_288b : every 144 (fun x => p1.check book 50 (144+x)) = true := by decide +kernel
theorem good1Part50_288 : every 288 (p1.check book 50) = true := join good1Part50_144 good1Part50_288b (by decide +kernel)
theorem good1Part50_432b : every 144 (fun x => p1.check book 50 (288+x)) = true := by decide +kernel
theorem good1Part50_432 : every 432 (p1.check book 50) = true := join good1Part50_288 good1Part50_432b (by decide +kernel)
theorem good1Part50_550b : every 118 (fun x => p1.check book 50 (432+x)) = true := by decide +kernel
theorem good1Case50 : p1.verify book 50 = true := join good1Part50_432 good1Part50_550b (by decide +kernel)
theorem good1Pre51 : every 51 (p1.verify book) = true := more good1Pre50 good1Case50
theorem good1Part51_144 : every 144 (p1.check book 51) = true := by decide +kernel
theorem good1Part51_288b : every 144 (fun x => p1.check book 51 (144+x)) = true := by decide +kernel
theorem good1Part51_288 : every 288 (p1.check book 51) = true := join good1Part51_144 good1Part51_288b (by decide +kernel)
theorem good1Part51_432b : every 144 (fun x => p1.check book 51 (288+x)) = true := by decide +kernel
theorem good1Part51_432 : every 432 (p1.check book 51) = true := join good1Part51_288 good1Part51_432b (by decide +kernel)
theorem good1Part51_576b : every 144 (fun x => p1.check book 51 (432+x)) = true := by decide +kernel
theorem good1Part51_576 : every 576 (p1.check book 51) = true := join good1Part51_432 good1Part51_576b (by decide +kernel)
theorem good1Part51_579b : every 3 (fun x => p1.check book 51 (576+x)) = true := by decide +kernel
theorem good1Case51 : p1.verify book 51 = true := join good1Part51_576 good1Part51_579b (by decide +kernel)
theorem good1Pre52 : every 52 (p1.verify book) = true := more good1Pre51 good1Case51
theorem good1Part52_144 : every 144 (p1.check book 52) = true := by decide +kernel
theorem good1Part52_288b : every 144 (fun x => p1.check book 52 (144+x)) = true := by decide +kernel
theorem good1Part52_288 : every 288 (p1.check book 52) = true := join good1Part52_144 good1Part52_288b (by decide +kernel)
theorem good1Part52_432b : every 144 (fun x => p1.check book 52 (288+x)) = true := by decide +kernel
theorem good1Part52_432 : every 432 (p1.check book 52) = true := join good1Part52_288 good1Part52_432b (by decide +kernel)
theorem good1Part52_576b : every 144 (fun x => p1.check book 52 (432+x)) = true := by decide +kernel
theorem good1Part52_576 : every 576 (p1.check book 52) = true := join good1Part52_432 good1Part52_576b (by decide +kernel)
theorem good1Part52_613b : every 37 (fun x => p1.check book 52 (576+x)) = true := by decide +kernel
theorem good1Case52 : p1.verify book 52 = true := join good1Part52_576 good1Part52_613b (by decide +kernel)
theorem good1Pre53 : every 53 (p1.verify book) = true := more good1Pre52 good1Case52
theorem good1Part53_144 : every 144 (p1.check book 53) = true := by decide +kernel
theorem good1Part53_288b : every 144 (fun x => p1.check book 53 (144+x)) = true := by decide +kernel
theorem good1Part53_288 : every 288 (p1.check book 53) = true := join good1Part53_144 good1Part53_288b (by decide +kernel)
theorem good1Part53_432b : every 144 (fun x => p1.check book 53 (288+x)) = true := by decide +kernel
theorem good1Part53_432 : every 432 (p1.check book 53) = true := join good1Part53_288 good1Part53_432b (by decide +kernel)
theorem good1Part53_576b : every 144 (fun x => p1.check book 53 (432+x)) = true := by decide +kernel
theorem good1Part53_576 : every 576 (p1.check book 53) = true := join good1Part53_432 good1Part53_576b (by decide +kernel)
theorem good1Part53_656b : every 80 (fun x => p1.check book 53 (576+x)) = true := by decide +kernel
theorem good1Case53 : p1.verify book 53 = true := join good1Part53_576 good1Part53_656b (by decide +kernel)
theorem good1Pre54 : every 54 (p1.verify book) = true := more good1Pre53 good1Case53
theorem good1Part54_144 : every 144 (p1.check book 54) = true := by decide +kernel
theorem good1Part54_288b : every 144 (fun x => p1.check book 54 (144+x)) = true := by decide +kernel
theorem good1Part54_288 : every 288 (p1.check book 54) = true := join good1Part54_144 good1Part54_288b (by decide +kernel)
theorem good1Part54_432b : every 144 (fun x => p1.check book 54 (288+x)) = true := by decide +kernel
theorem good1Part54_432 : every 432 (p1.check book 54) = true := join good1Part54_288 good1Part54_432b (by decide +kernel)
theorem good1Part54_576b : every 144 (fun x => p1.check book 54 (432+x)) = true := by decide +kernel
theorem good1Part54_576 : every 576 (p1.check book 54) = true := join good1Part54_432 good1Part54_576b (by decide +kernel)
theorem good1Part54_692b : every 116 (fun x => p1.check book 54 (576+x)) = true := by decide +kernel
theorem good1Case54 : p1.verify book 54 = true := join good1Part54_576 good1Part54_692b (by decide +kernel)
theorem good1Pre55 : every 55 (p1.verify book) = true := more good1Pre54 good1Case54
theorem good1Part55_144 : every 144 (p1.check book 55) = true := by decide +kernel
theorem good1Part55_288b : every 144 (fun x => p1.check book 55 (144+x)) = true := by decide +kernel
theorem good1Part55_288 : every 288 (p1.check book 55) = true := join good1Part55_144 good1Part55_288b (by decide +kernel)
theorem good1Part55_432b : every 144 (fun x => p1.check book 55 (288+x)) = true := by decide +kernel
theorem good1Part55_432 : every 432 (p1.check book 55) = true := join good1Part55_288 good1Part55_432b (by decide +kernel)
theorem good1Part55_576b : every 144 (fun x => p1.check book 55 (432+x)) = true := by decide +kernel
theorem good1Part55_576 : every 576 (p1.check book 55) = true := join good1Part55_432 good1Part55_576b (by decide +kernel)
theorem good1Part55_720b : every 144 (fun x => p1.check book 55 (576+x)) = true := by decide +kernel
theorem good1Part55_720 : every 720 (p1.check book 55) = true := join good1Part55_576 good1Part55_720b (by decide +kernel)
theorem good1Part55_728b : every 8 (fun x => p1.check book 55 (720+x)) = true := by decide +kernel
theorem good1Case55 : p1.verify book 55 = true := join good1Part55_720 good1Part55_728b (by decide +kernel)
theorem good1Pre56 : every 56 (p1.verify book) = true := more good1Pre55 good1Case55
theorem good1Part56_144 : every 144 (p1.check book 56) = true := by decide +kernel
theorem good1Part56_288b : every 144 (fun x => p1.check book 56 (144+x)) = true := by decide +kernel
theorem good1Part56_288 : every 288 (p1.check book 56) = true := join good1Part56_144 good1Part56_288b (by decide +kernel)
theorem good1Part56_432b : every 144 (fun x => p1.check book 56 (288+x)) = true := by decide +kernel
theorem good1Part56_432 : every 432 (p1.check book 56) = true := join good1Part56_288 good1Part56_432b (by decide +kernel)
theorem good1Part56_576b : every 144 (fun x => p1.check book 56 (432+x)) = true := by decide +kernel
theorem good1Part56_576 : every 576 (p1.check book 56) = true := join good1Part56_432 good1Part56_576b (by decide +kernel)
theorem good1Part56_720b : every 144 (fun x => p1.check book 56 (576+x)) = true := by decide +kernel
theorem good1Part56_720 : every 720 (p1.check book 56) = true := join good1Part56_576 good1Part56_720b (by decide +kernel)
theorem good1Part56_773b : every 53 (fun x => p1.check book 56 (720+x)) = true := by decide +kernel
theorem good1Case56 : p1.verify book 56 = true := join good1Part56_720 good1Part56_773b (by decide +kernel)
theorem good1Pre57 : every 57 (p1.verify book) = true := more good1Pre56 good1Case56
theorem good1Part57_144 : every 144 (p1.check book 57) = true := by decide +kernel
theorem good1Part57_288b : every 144 (fun x => p1.check book 57 (144+x)) = true := by decide +kernel
theorem good1Part57_288 : every 288 (p1.check book 57) = true := join good1Part57_144 good1Part57_288b (by decide +kernel)
theorem good1Part57_432b : every 144 (fun x => p1.check book 57 (288+x)) = true := by decide +kernel
theorem good1Part57_432 : every 432 (p1.check book 57) = true := join good1Part57_288 good1Part57_432b (by decide +kernel)
theorem good1Part57_576b : every 144 (fun x => p1.check book 57 (432+x)) = true := by decide +kernel
theorem good1Part57_576 : every 576 (p1.check book 57) = true := join good1Part57_432 good1Part57_576b (by decide +kernel)
theorem good1Part57_720b : every 144 (fun x => p1.check book 57 (576+x)) = true := by decide +kernel
theorem good1Part57_720 : every 720 (p1.check book 57) = true := join good1Part57_576 good1Part57_720b (by decide +kernel)
theorem good1Part57_812b : every 92 (fun x => p1.check book 57 (720+x)) = true := by decide +kernel
theorem good1Case57 : p1.verify book 57 = true := join good1Part57_720 good1Part57_812b (by decide +kernel)
theorem good1Pre58 : every 58 (p1.verify book) = true := more good1Pre57 good1Case57
theorem good1Part58_144 : every 144 (p1.check book 58) = true := by decide +kernel
theorem good1Part58_288b : every 144 (fun x => p1.check book 58 (144+x)) = true := by decide +kernel
theorem good1Part58_288 : every 288 (p1.check book 58) = true := join good1Part58_144 good1Part58_288b (by decide +kernel)
theorem good1Part58_432b : every 144 (fun x => p1.check book 58 (288+x)) = true := by decide +kernel
theorem good1Part58_432 : every 432 (p1.check book 58) = true := join good1Part58_288 good1Part58_432b (by decide +kernel)
theorem good1Part58_576b : every 144 (fun x => p1.check book 58 (432+x)) = true := by decide +kernel
theorem good1Part58_576 : every 576 (p1.check book 58) = true := join good1Part58_432 good1Part58_576b (by decide +kernel)
theorem good1Part58_720b : every 144 (fun x => p1.check book 58 (576+x)) = true := by decide +kernel
theorem good1Part58_720 : every 720 (p1.check book 58) = true := join good1Part58_576 good1Part58_720b (by decide +kernel)
theorem good1Part58_852b : every 132 (fun x => p1.check book 58 (720+x)) = true := by decide +kernel
theorem good1Case58 : p1.verify book 58 = true := join good1Part58_720 good1Part58_852b (by decide +kernel)
theorem good1Pre59 : every 59 (p1.verify book) = true := more good1Pre58 good1Case58

end Barratt.Steen.Cert
