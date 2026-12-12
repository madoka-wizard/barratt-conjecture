import Barratt.Steenrod.Certificates.Batch
import Barratt.Steenrod.Certificates.Book
import Barratt.Steenrod.Certificates.Pivot2

/-! Finite certificate, split into independent kernel computations. -/
namespace Barratt.Steen.Cert
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem good2Pre16 : every 16 (p2.verify book) = true := by decide +kernel
theorem good2Case16 : p2.verify book 16 = true := by decide +kernel
theorem good2Pre17 : every 17 (p2.verify book) = true := more good2Pre16 good2Case16
theorem good2Case17 : p2.verify book 17 = true := by decide +kernel
theorem good2Pre18 : every 18 (p2.verify book) = true := more good2Pre17 good2Case17
theorem good2Case18 : p2.verify book 18 = true := by decide +kernel
theorem good2Pre19 : every 19 (p2.verify book) = true := more good2Pre18 good2Case18
theorem good2Case19 : p2.verify book 19 = true := by decide +kernel
theorem good2Pre20 : every 20 (p2.verify book) = true := more good2Pre19 good2Case19
theorem good2Case20 : p2.verify book 20 = true := by decide +kernel
theorem good2Pre21 : every 21 (p2.verify book) = true := more good2Pre20 good2Case20
theorem good2Case21 : p2.verify book 21 = true := by decide +kernel
theorem good2Pre22 : every 22 (p2.verify book) = true := more good2Pre21 good2Case21
theorem good2Case22 : p2.verify book 22 = true := by decide +kernel
theorem good2Pre23 : every 23 (p2.verify book) = true := more good2Pre22 good2Case22
theorem good2Case23 : p2.verify book 23 = true := by decide +kernel
theorem good2Pre24 : every 24 (p2.verify book) = true := more good2Pre23 good2Case23
theorem good2Case24 : p2.verify book 24 = true := by decide +kernel
theorem good2Pre25 : every 25 (p2.verify book) = true := more good2Pre24 good2Case24
theorem good2Case25 : p2.verify book 25 = true := by decide +kernel
theorem good2Pre26 : every 26 (p2.verify book) = true := more good2Pre25 good2Case25
theorem good2Case26 : p2.verify book 26 = true := by decide +kernel
theorem good2Pre27 : every 27 (p2.verify book) = true := more good2Pre26 good2Case26
theorem good2Case27 : p2.verify book 27 = true := by decide +kernel
theorem good2Pre28 : every 28 (p2.verify book) = true := more good2Pre27 good2Case27
theorem good2Case28 : p2.verify book 28 = true := by decide +kernel
theorem good2Pre29 : every 29 (p2.verify book) = true := more good2Pre28 good2Case28
theorem good2Case29 : p2.verify book 29 = true := by decide +kernel
theorem good2Pre30 : every 30 (p2.verify book) = true := more good2Pre29 good2Case29
theorem good2Case30 : p2.verify book 30 = true := by decide +kernel
theorem good2Pre31 : every 31 (p2.verify book) = true := more good2Pre30 good2Case30
theorem good2Case31 : p2.verify book 31 = true := by decide +kernel
theorem good2Pre32 : every 32 (p2.verify book) = true := more good2Pre31 good2Case31
theorem good2Case32 : p2.verify book 32 = true := by decide +kernel
theorem good2Pre33 : every 33 (p2.verify book) = true := more good2Pre32 good2Case32
theorem good2Part33_144 : every 144 (p2.check book 33) = true := by decide +kernel
theorem good2Part33_240b : every 96 (fun x => p2.check book 33 (144+x)) = true := by decide +kernel
theorem good2Case33 : p2.verify book 33 = true := join good2Part33_144 good2Part33_240b (by decide +kernel)
theorem good2Pre34 : every 34 (p2.verify book) = true := more good2Pre33 good2Case33
theorem good2Part34_144 : every 144 (p2.check book 34) = true := by decide +kernel
theorem good2Part34_260b : every 116 (fun x => p2.check book 34 (144+x)) = true := by decide +kernel
theorem good2Case34 : p2.verify book 34 = true := join good2Part34_144 good2Part34_260b (by decide +kernel)
theorem good2Pre35 : every 35 (p2.verify book) = true := more good2Pre34 good2Case34
theorem good2Part35_144 : every 144 (p2.check book 35) = true := by decide +kernel
theorem good2Part35_285b : every 141 (fun x => p2.check book 35 (144+x)) = true := by decide +kernel
theorem good2Case35 : p2.verify book 35 = true := join good2Part35_144 good2Part35_285b (by decide +kernel)
theorem good2Pre36 : every 36 (p2.verify book) = true := more good2Pre35 good2Case35
theorem good2Part36_144 : every 144 (p2.check book 36) = true := by decide +kernel
theorem good2Part36_288b : every 144 (fun x => p2.check book 36 (144+x)) = true := by decide +kernel
theorem good2Part36_288 : every 288 (p2.check book 36) = true := join good2Part36_144 good2Part36_288b (by decide +kernel)
theorem good2Part36_309b : every 21 (fun x => p2.check book 36 (288+x)) = true := by decide +kernel
theorem good2Case36 : p2.verify book 36 = true := join good2Part36_288 good2Part36_309b (by decide +kernel)
theorem good2Pre37 : every 37 (p2.verify book) = true := more good2Pre36 good2Case36
theorem good2Part37_144 : every 144 (p2.check book 37) = true := by decide +kernel
theorem good2Part37_288b : every 144 (fun x => p2.check book 37 (144+x)) = true := by decide +kernel
theorem good2Part37_288 : every 288 (p2.check book 37) = true := join good2Part37_144 good2Part37_288b (by decide +kernel)
theorem good2Part37_333b : every 45 (fun x => p2.check book 37 (288+x)) = true := by decide +kernel
theorem good2Case37 : p2.verify book 37 = true := join good2Part37_288 good2Part37_333b (by decide +kernel)
theorem good2Pre38 : every 38 (p2.verify book) = true := more good2Pre37 good2Case37
theorem good2Part38_144 : every 144 (p2.check book 38) = true := by decide +kernel
theorem good2Part38_288b : every 144 (fun x => p2.check book 38 (144+x)) = true := by decide +kernel
theorem good2Part38_288 : every 288 (p2.check book 38) = true := join good2Part38_144 good2Part38_288b (by decide +kernel)
theorem good2Part38_364b : every 76 (fun x => p2.check book 38 (288+x)) = true := by decide +kernel
theorem good2Case38 : p2.verify book 38 = true := join good2Part38_288 good2Part38_364b (by decide +kernel)
theorem good2Pre39 : every 39 (p2.verify book) = true := more good2Pre38 good2Case38
theorem good2Part39_144 : every 144 (p2.check book 39) = true := by decide +kernel
theorem good2Part39_288b : every 144 (fun x => p2.check book 39 (144+x)) = true := by decide +kernel
theorem good2Part39_288 : every 288 (p2.check book 39) = true := join good2Part39_144 good2Part39_288b (by decide +kernel)
theorem good2Part39_396b : every 108 (fun x => p2.check book 39 (288+x)) = true := by decide +kernel
theorem good2Case39 : p2.verify book 39 = true := join good2Part39_288 good2Part39_396b (by decide +kernel)
theorem good2Pre40 : every 40 (p2.verify book) = true := more good2Pre39 good2Case39
theorem good2Part40_144 : every 144 (p2.check book 40) = true := by decide +kernel
theorem good2Part40_288b : every 144 (fun x => p2.check book 40 (144+x)) = true := by decide +kernel
theorem good2Part40_288 : every 288 (p2.check book 40) = true := join good2Part40_144 good2Part40_288b (by decide +kernel)
theorem good2Part40_428b : every 140 (fun x => p2.check book 40 (288+x)) = true := by decide +kernel
theorem good2Case40 : p2.verify book 40 = true := join good2Part40_288 good2Part40_428b (by decide +kernel)
theorem good2Pre41 : every 41 (p2.verify book) = true := more good2Pre40 good2Case40
theorem good2Part41_144 : every 144 (p2.check book 41) = true := by decide +kernel
theorem good2Part41_288b : every 144 (fun x => p2.check book 41 (144+x)) = true := by decide +kernel
theorem good2Part41_288 : every 288 (p2.check book 41) = true := join good2Part41_144 good2Part41_288b (by decide +kernel)
theorem good2Part41_432b : every 144 (fun x => p2.check book 41 (288+x)) = true := by decide +kernel
theorem good2Part41_432 : every 432 (p2.check book 41) = true := join good2Part41_288 good2Part41_432b (by decide +kernel)
theorem good2Part41_464b : every 32 (fun x => p2.check book 41 (432+x)) = true := by decide +kernel
theorem good2Case41 : p2.verify book 41 = true := join good2Part41_432 good2Part41_464b (by decide +kernel)
theorem good2Pre42 : every 42 (p2.verify book) = true := more good2Pre41 good2Case41
theorem good2Part42_144 : every 144 (p2.check book 42) = true := by decide +kernel
theorem good2Part42_288b : every 144 (fun x => p2.check book 42 (144+x)) = true := by decide +kernel
theorem good2Part42_288 : every 288 (p2.check book 42) = true := join good2Part42_144 good2Part42_288b (by decide +kernel)
theorem good2Part42_432b : every 144 (fun x => p2.check book 42 (288+x)) = true := by decide +kernel
theorem good2Part42_432 : every 432 (p2.check book 42) = true := join good2Part42_288 good2Part42_432b (by decide +kernel)
theorem good2Part42_499b : every 67 (fun x => p2.check book 42 (432+x)) = true := by decide +kernel
theorem good2Case42 : p2.verify book 42 = true := join good2Part42_432 good2Part42_499b (by decide +kernel)
theorem good2Pre43 : every 43 (p2.verify book) = true := more good2Pre42 good2Case42
theorem good2Part43_144 : every 144 (p2.check book 43) = true := by decide +kernel
theorem good2Part43_288b : every 144 (fun x => p2.check book 43 (144+x)) = true := by decide +kernel
theorem good2Part43_288 : every 288 (p2.check book 43) = true := join good2Part43_144 good2Part43_288b (by decide +kernel)
theorem good2Part43_432b : every 144 (fun x => p2.check book 43 (288+x)) = true := by decide +kernel
theorem good2Part43_432 : every 432 (p2.check book 43) = true := join good2Part43_288 good2Part43_432b (by decide +kernel)
theorem good2Part43_534b : every 102 (fun x => p2.check book 43 (432+x)) = true := by decide +kernel
theorem good2Case43 : p2.verify book 43 = true := join good2Part43_432 good2Part43_534b (by decide +kernel)
theorem good2Pre44 : every 44 (p2.verify book) = true := more good2Pre43 good2Case43
theorem good2Part44_144 : every 144 (p2.check book 44) = true := by decide +kernel
theorem good2Part44_288b : every 144 (fun x => p2.check book 44 (144+x)) = true := by decide +kernel
theorem good2Part44_288 : every 288 (p2.check book 44) = true := join good2Part44_144 good2Part44_288b (by decide +kernel)
theorem good2Part44_432b : every 144 (fun x => p2.check book 44 (288+x)) = true := by decide +kernel
theorem good2Part44_432 : every 432 (p2.check book 44) = true := join good2Part44_288 good2Part44_432b (by decide +kernel)
theorem good2Part44_574b : every 142 (fun x => p2.check book 44 (432+x)) = true := by decide +kernel
theorem good2Case44 : p2.verify book 44 = true := join good2Part44_432 good2Part44_574b (by decide +kernel)
theorem good2Pre45 : every 45 (p2.verify book) = true := more good2Pre44 good2Case44
theorem good2Part45_144 : every 144 (p2.check book 45) = true := by decide +kernel
theorem good2Part45_288b : every 144 (fun x => p2.check book 45 (144+x)) = true := by decide +kernel
theorem good2Part45_288 : every 288 (p2.check book 45) = true := join good2Part45_144 good2Part45_288b (by decide +kernel)
theorem good2Part45_432b : every 144 (fun x => p2.check book 45 (288+x)) = true := by decide +kernel
theorem good2Part45_432 : every 432 (p2.check book 45) = true := join good2Part45_288 good2Part45_432b (by decide +kernel)
theorem good2Part45_576b : every 144 (fun x => p2.check book 45 (432+x)) = true := by decide +kernel
theorem good2Part45_576 : every 576 (p2.check book 45) = true := join good2Part45_432 good2Part45_576b (by decide +kernel)
theorem good2Part45_615b : every 39 (fun x => p2.check book 45 (576+x)) = true := by decide +kernel
theorem good2Case45 : p2.verify book 45 = true := join good2Part45_576 good2Part45_615b (by decide +kernel)
theorem good2Pre46 : every 46 (p2.verify book) = true := more good2Pre45 good2Case45
theorem good2Part46_144 : every 144 (p2.check book 46) = true := by decide +kernel
theorem good2Part46_288b : every 144 (fun x => p2.check book 46 (144+x)) = true := by decide +kernel
theorem good2Part46_288 : every 288 (p2.check book 46) = true := join good2Part46_144 good2Part46_288b (by decide +kernel)
theorem good2Part46_432b : every 144 (fun x => p2.check book 46 (288+x)) = true := by decide +kernel
theorem good2Part46_432 : every 432 (p2.check book 46) = true := join good2Part46_288 good2Part46_432b (by decide +kernel)
theorem good2Part46_576b : every 144 (fun x => p2.check book 46 (432+x)) = true := by decide +kernel
theorem good2Part46_576 : every 576 (p2.check book 46) = true := join good2Part46_432 good2Part46_576b (by decide +kernel)
theorem good2Part46_659b : every 83 (fun x => p2.check book 46 (576+x)) = true := by decide +kernel
theorem good2Case46 : p2.verify book 46 = true := join good2Part46_576 good2Part46_659b (by decide +kernel)
theorem good2Pre47 : every 47 (p2.verify book) = true := more good2Pre46 good2Case46
theorem good2Part47_144 : every 144 (p2.check book 47) = true := by decide +kernel
theorem good2Part47_288b : every 144 (fun x => p2.check book 47 (144+x)) = true := by decide +kernel
theorem good2Part47_288 : every 288 (p2.check book 47) = true := join good2Part47_144 good2Part47_288b (by decide +kernel)
theorem good2Part47_432b : every 144 (fun x => p2.check book 47 (288+x)) = true := by decide +kernel
theorem good2Part47_432 : every 432 (p2.check book 47) = true := join good2Part47_288 good2Part47_432b (by decide +kernel)
theorem good2Part47_576b : every 144 (fun x => p2.check book 47 (432+x)) = true := by decide +kernel
theorem good2Part47_576 : every 576 (p2.check book 47) = true := join good2Part47_432 good2Part47_576b (by decide +kernel)
theorem good2Part47_711b : every 135 (fun x => p2.check book 47 (576+x)) = true := by decide +kernel
theorem good2Case47 : p2.verify book 47 = true := join good2Part47_576 good2Part47_711b (by decide +kernel)
theorem good2Pre48 : every 48 (p2.verify book) = true := more good2Pre47 good2Case47
theorem good2Part48_144 : every 144 (p2.check book 48) = true := by decide +kernel
theorem good2Part48_288b : every 144 (fun x => p2.check book 48 (144+x)) = true := by decide +kernel
theorem good2Part48_288 : every 288 (p2.check book 48) = true := join good2Part48_144 good2Part48_288b (by decide +kernel)
theorem good2Part48_432b : every 144 (fun x => p2.check book 48 (288+x)) = true := by decide +kernel
theorem good2Part48_432 : every 432 (p2.check book 48) = true := join good2Part48_288 good2Part48_432b (by decide +kernel)
theorem good2Part48_576b : every 144 (fun x => p2.check book 48 (432+x)) = true := by decide +kernel
theorem good2Part48_576 : every 576 (p2.check book 48) = true := join good2Part48_432 good2Part48_576b (by decide +kernel)
theorem good2Part48_720b : every 144 (fun x => p2.check book 48 (576+x)) = true := by decide +kernel
theorem good2Part48_720 : every 720 (p2.check book 48) = true := join good2Part48_576 good2Part48_720b (by decide +kernel)
theorem good2Part48_761b : every 41 (fun x => p2.check book 48 (720+x)) = true := by decide +kernel
theorem good2Case48 : p2.verify book 48 = true := join good2Part48_720 good2Part48_761b (by decide +kernel)
theorem good2Pre49 : every 49 (p2.verify book) = true := more good2Pre48 good2Case48
theorem good2Part49_144 : every 144 (p2.check book 49) = true := by decide +kernel
theorem good2Part49_288b : every 144 (fun x => p2.check book 49 (144+x)) = true := by decide +kernel
theorem good2Part49_288 : every 288 (p2.check book 49) = true := join good2Part49_144 good2Part49_288b (by decide +kernel)
theorem good2Part49_432b : every 144 (fun x => p2.check book 49 (288+x)) = true := by decide +kernel
theorem good2Part49_432 : every 432 (p2.check book 49) = true := join good2Part49_288 good2Part49_432b (by decide +kernel)
theorem good2Part49_576b : every 144 (fun x => p2.check book 49 (432+x)) = true := by decide +kernel
theorem good2Part49_576 : every 576 (p2.check book 49) = true := join good2Part49_432 good2Part49_576b (by decide +kernel)
theorem good2Part49_720b : every 144 (fun x => p2.check book 49 (576+x)) = true := by decide +kernel
theorem good2Part49_720 : every 720 (p2.check book 49) = true := join good2Part49_576 good2Part49_720b (by decide +kernel)
theorem good2Part49_811b : every 91 (fun x => p2.check book 49 (720+x)) = true := by decide +kernel
theorem good2Case49 : p2.verify book 49 = true := join good2Part49_720 good2Part49_811b (by decide +kernel)
theorem good2Pre50 : every 50 (p2.verify book) = true := more good2Pre49 good2Case49
theorem good2Part50_144 : every 144 (p2.check book 50) = true := by decide +kernel
theorem good2Part50_288b : every 144 (fun x => p2.check book 50 (144+x)) = true := by decide +kernel
theorem good2Part50_288 : every 288 (p2.check book 50) = true := join good2Part50_144 good2Part50_288b (by decide +kernel)
theorem good2Part50_432b : every 144 (fun x => p2.check book 50 (288+x)) = true := by decide +kernel
theorem good2Part50_432 : every 432 (p2.check book 50) = true := join good2Part50_288 good2Part50_432b (by decide +kernel)
theorem good2Part50_576b : every 144 (fun x => p2.check book 50 (432+x)) = true := by decide +kernel
theorem good2Part50_576 : every 576 (p2.check book 50) = true := join good2Part50_432 good2Part50_576b (by decide +kernel)
theorem good2Part50_720b : every 144 (fun x => p2.check book 50 (576+x)) = true := by decide +kernel
theorem good2Part50_720 : every 720 (p2.check book 50) = true := join good2Part50_576 good2Part50_720b (by decide +kernel)
theorem good2Part50_864b : every 144 (fun x => p2.check book 50 (720+x)) = true := by decide +kernel
theorem good2Part50_864 : every 864 (p2.check book 50) = true := join good2Part50_720 good2Part50_864b (by decide +kernel)
theorem good2Part50_869b : every 5 (fun x => p2.check book 50 (864+x)) = true := by decide +kernel
theorem good2Case50 : p2.verify book 50 = true := join good2Part50_864 good2Part50_869b (by decide +kernel)
theorem good2Pre51 : every 51 (p2.verify book) = true := more good2Pre50 good2Case50
theorem good2Part51_144 : every 144 (p2.check book 51) = true := by decide +kernel
theorem good2Part51_288b : every 144 (fun x => p2.check book 51 (144+x)) = true := by decide +kernel
theorem good2Part51_288 : every 288 (p2.check book 51) = true := join good2Part51_144 good2Part51_288b (by decide +kernel)
theorem good2Part51_432b : every 144 (fun x => p2.check book 51 (288+x)) = true := by decide +kernel
theorem good2Part51_432 : every 432 (p2.check book 51) = true := join good2Part51_288 good2Part51_432b (by decide +kernel)
theorem good2Part51_576b : every 144 (fun x => p2.check book 51 (432+x)) = true := by decide +kernel
theorem good2Part51_576 : every 576 (p2.check book 51) = true := join good2Part51_432 good2Part51_576b (by decide +kernel)
theorem good2Part51_720b : every 144 (fun x => p2.check book 51 (576+x)) = true := by decide +kernel
theorem good2Part51_720 : every 720 (p2.check book 51) = true := join good2Part51_576 good2Part51_720b (by decide +kernel)
theorem good2Part51_864b : every 144 (fun x => p2.check book 51 (720+x)) = true := by decide +kernel
theorem good2Part51_864 : every 864 (p2.check book 51) = true := join good2Part51_720 good2Part51_864b (by decide +kernel)
theorem good2Part51_926b : every 62 (fun x => p2.check book 51 (864+x)) = true := by decide +kernel
theorem good2Case51 : p2.verify book 51 = true := join good2Part51_864 good2Part51_926b (by decide +kernel)
theorem good2Pre52 : every 52 (p2.verify book) = true := more good2Pre51 good2Case51
theorem good2Part52_144 : every 144 (p2.check book 52) = true := by decide +kernel
theorem good2Part52_288b : every 144 (fun x => p2.check book 52 (144+x)) = true := by decide +kernel
theorem good2Part52_288 : every 288 (p2.check book 52) = true := join good2Part52_144 good2Part52_288b (by decide +kernel)
theorem good2Part52_432b : every 144 (fun x => p2.check book 52 (288+x)) = true := by decide +kernel
theorem good2Part52_432 : every 432 (p2.check book 52) = true := join good2Part52_288 good2Part52_432b (by decide +kernel)
theorem good2Part52_576b : every 144 (fun x => p2.check book 52 (432+x)) = true := by decide +kernel
theorem good2Part52_576 : every 576 (p2.check book 52) = true := join good2Part52_432 good2Part52_576b (by decide +kernel)
theorem good2Part52_720b : every 144 (fun x => p2.check book 52 (576+x)) = true := by decide +kernel
theorem good2Part52_720 : every 720 (p2.check book 52) = true := join good2Part52_576 good2Part52_720b (by decide +kernel)
theorem good2Part52_864b : every 144 (fun x => p2.check book 52 (720+x)) = true := by decide +kernel
theorem good2Part52_864 : every 864 (p2.check book 52) = true := join good2Part52_720 good2Part52_864b (by decide +kernel)
theorem good2Part52_982b : every 118 (fun x => p2.check book 52 (864+x)) = true := by decide +kernel
theorem good2Case52 : p2.verify book 52 = true := join good2Part52_864 good2Part52_982b (by decide +kernel)
theorem good2Pre53 : every 53 (p2.verify book) = true := more good2Pre52 good2Case52
theorem good2Part53_144 : every 144 (p2.check book 53) = true := by decide +kernel
theorem good2Part53_288b : every 144 (fun x => p2.check book 53 (144+x)) = true := by decide +kernel
theorem good2Part53_288 : every 288 (p2.check book 53) = true := join good2Part53_144 good2Part53_288b (by decide +kernel)
theorem good2Part53_432b : every 144 (fun x => p2.check book 53 (288+x)) = true := by decide +kernel
theorem good2Part53_432 : every 432 (p2.check book 53) = true := join good2Part53_288 good2Part53_432b (by decide +kernel)
theorem good2Part53_576b : every 144 (fun x => p2.check book 53 (432+x)) = true := by decide +kernel
theorem good2Part53_576 : every 576 (p2.check book 53) = true := join good2Part53_432 good2Part53_576b (by decide +kernel)
theorem good2Part53_720b : every 144 (fun x => p2.check book 53 (576+x)) = true := by decide +kernel
theorem good2Part53_720 : every 720 (p2.check book 53) = true := join good2Part53_576 good2Part53_720b (by decide +kernel)
theorem good2Part53_864b : every 144 (fun x => p2.check book 53 (720+x)) = true := by decide +kernel
theorem good2Part53_864 : every 864 (p2.check book 53) = true := join good2Part53_720 good2Part53_864b (by decide +kernel)
theorem good2Part53_1008b : every 144 (fun x => p2.check book 53 (864+x)) = true := by decide +kernel
theorem good2Part53_1008 : every 1008 (p2.check book 53) = true := join good2Part53_864 good2Part53_1008b (by decide +kernel)
theorem good2Part53_1050b : every 42 (fun x => p2.check book 53 (1008+x)) = true := by decide +kernel
theorem good2Case53 : p2.verify book 53 = true := join good2Part53_1008 good2Part53_1050b (by decide +kernel)
theorem good2Pre54 : every 54 (p2.verify book) = true := more good2Pre53 good2Case53
theorem good2Part54_144 : every 144 (p2.check book 54) = true := by decide +kernel
theorem good2Part54_288b : every 144 (fun x => p2.check book 54 (144+x)) = true := by decide +kernel
theorem good2Part54_288 : every 288 (p2.check book 54) = true := join good2Part54_144 good2Part54_288b (by decide +kernel)
theorem good2Part54_432b : every 144 (fun x => p2.check book 54 (288+x)) = true := by decide +kernel
theorem good2Part54_432 : every 432 (p2.check book 54) = true := join good2Part54_288 good2Part54_432b (by decide +kernel)
theorem good2Part54_576b : every 144 (fun x => p2.check book 54 (432+x)) = true := by decide +kernel
theorem good2Part54_576 : every 576 (p2.check book 54) = true := join good2Part54_432 good2Part54_576b (by decide +kernel)
theorem good2Part54_720b : every 144 (fun x => p2.check book 54 (576+x)) = true := by decide +kernel
theorem good2Part54_720 : every 720 (p2.check book 54) = true := join good2Part54_576 good2Part54_720b (by decide +kernel)
theorem good2Part54_864b : every 144 (fun x => p2.check book 54 (720+x)) = true := by decide +kernel
theorem good2Part54_864 : every 864 (p2.check book 54) = true := join good2Part54_720 good2Part54_864b (by decide +kernel)
theorem good2Part54_1008b : every 144 (fun x => p2.check book 54 (864+x)) = true := by decide +kernel
theorem good2Part54_1008 : every 1008 (p2.check book 54) = true := join good2Part54_864 good2Part54_1008b (by decide +kernel)
theorem good2Part54_1121b : every 113 (fun x => p2.check book 54 (1008+x)) = true := by decide +kernel
theorem good2Case54 : p2.verify book 54 = true := join good2Part54_1008 good2Part54_1121b (by decide +kernel)
theorem good2Pre55 : every 55 (p2.verify book) = true := more good2Pre54 good2Case54
theorem good2Part55_144 : every 144 (p2.check book 55) = true := by decide +kernel
theorem good2Part55_288b : every 144 (fun x => p2.check book 55 (144+x)) = true := by decide +kernel
theorem good2Part55_288 : every 288 (p2.check book 55) = true := join good2Part55_144 good2Part55_288b (by decide +kernel)
theorem good2Part55_432b : every 144 (fun x => p2.check book 55 (288+x)) = true := by decide +kernel
theorem good2Part55_432 : every 432 (p2.check book 55) = true := join good2Part55_288 good2Part55_432b (by decide +kernel)
theorem good2Part55_576b : every 144 (fun x => p2.check book 55 (432+x)) = true := by decide +kernel
theorem good2Part55_576 : every 576 (p2.check book 55) = true := join good2Part55_432 good2Part55_576b (by decide +kernel)
theorem good2Part55_720b : every 144 (fun x => p2.check book 55 (576+x)) = true := by decide +kernel
theorem good2Part55_720 : every 720 (p2.check book 55) = true := join good2Part55_576 good2Part55_720b (by decide +kernel)
theorem good2Part55_864b : every 144 (fun x => p2.check book 55 (720+x)) = true := by decide +kernel
theorem good2Part55_864 : every 864 (p2.check book 55) = true := join good2Part55_720 good2Part55_864b (by decide +kernel)
theorem good2Part55_1008b : every 144 (fun x => p2.check book 55 (864+x)) = true := by decide +kernel
theorem good2Part55_1008 : every 1008 (p2.check book 55) = true := join good2Part55_864 good2Part55_1008b (by decide +kernel)
theorem good2Part55_1152b : every 144 (fun x => p2.check book 55 (1008+x)) = true := by decide +kernel
theorem good2Part55_1152 : every 1152 (p2.check book 55) = true := join good2Part55_1008 good2Part55_1152b (by decide +kernel)
theorem good2Part55_1189b : every 37 (fun x => p2.check book 55 (1152+x)) = true := by decide +kernel
theorem good2Case55 : p2.verify book 55 = true := join good2Part55_1152 good2Part55_1189b (by decide +kernel)
theorem good2Pre56 : every 56 (p2.verify book) = true := more good2Pre55 good2Case55
theorem good2Part56_144 : every 144 (p2.check book 56) = true := by decide +kernel
theorem good2Part56_288b : every 144 (fun x => p2.check book 56 (144+x)) = true := by decide +kernel
theorem good2Part56_288 : every 288 (p2.check book 56) = true := join good2Part56_144 good2Part56_288b (by decide +kernel)
theorem good2Part56_432b : every 144 (fun x => p2.check book 56 (288+x)) = true := by decide +kernel
theorem good2Part56_432 : every 432 (p2.check book 56) = true := join good2Part56_288 good2Part56_432b (by decide +kernel)
theorem good2Part56_576b : every 144 (fun x => p2.check book 56 (432+x)) = true := by decide +kernel
theorem good2Part56_576 : every 576 (p2.check book 56) = true := join good2Part56_432 good2Part56_576b (by decide +kernel)
theorem good2Part56_720b : every 144 (fun x => p2.check book 56 (576+x)) = true := by decide +kernel
theorem good2Part56_720 : every 720 (p2.check book 56) = true := join good2Part56_576 good2Part56_720b (by decide +kernel)
theorem good2Part56_864b : every 144 (fun x => p2.check book 56 (720+x)) = true := by decide +kernel
theorem good2Part56_864 : every 864 (p2.check book 56) = true := join good2Part56_720 good2Part56_864b (by decide +kernel)
theorem good2Part56_1008b : every 144 (fun x => p2.check book 56 (864+x)) = true := by decide +kernel
theorem good2Part56_1008 : every 1008 (p2.check book 56) = true := join good2Part56_864 good2Part56_1008b (by decide +kernel)
theorem good2Part56_1152b : every 144 (fun x => p2.check book 56 (1008+x)) = true := by decide +kernel
theorem good2Part56_1152 : every 1152 (p2.check book 56) = true := join good2Part56_1008 good2Part56_1152b (by decide +kernel)
theorem good2Part56_1264b : every 112 (fun x => p2.check book 56 (1152+x)) = true := by decide +kernel
theorem good2Case56 : p2.verify book 56 = true := join good2Part56_1152 good2Part56_1264b (by decide +kernel)
theorem good2Pre57 : every 57 (p2.verify book) = true := more good2Pre56 good2Case56
theorem good2Part57_144 : every 144 (p2.check book 57) = true := by decide +kernel
theorem good2Part57_288b : every 144 (fun x => p2.check book 57 (144+x)) = true := by decide +kernel
theorem good2Part57_288 : every 288 (p2.check book 57) = true := join good2Part57_144 good2Part57_288b (by decide +kernel)
theorem good2Part57_432b : every 144 (fun x => p2.check book 57 (288+x)) = true := by decide +kernel
theorem good2Part57_432 : every 432 (p2.check book 57) = true := join good2Part57_288 good2Part57_432b (by decide +kernel)
theorem good2Part57_576b : every 144 (fun x => p2.check book 57 (432+x)) = true := by decide +kernel
theorem good2Part57_576 : every 576 (p2.check book 57) = true := join good2Part57_432 good2Part57_576b (by decide +kernel)
theorem good2Part57_720b : every 144 (fun x => p2.check book 57 (576+x)) = true := by decide +kernel
theorem good2Part57_720 : every 720 (p2.check book 57) = true := join good2Part57_576 good2Part57_720b (by decide +kernel)
theorem good2Part57_864b : every 144 (fun x => p2.check book 57 (720+x)) = true := by decide +kernel
theorem good2Part57_864 : every 864 (p2.check book 57) = true := join good2Part57_720 good2Part57_864b (by decide +kernel)
theorem good2Part57_1008b : every 144 (fun x => p2.check book 57 (864+x)) = true := by decide +kernel
theorem good2Part57_1008 : every 1008 (p2.check book 57) = true := join good2Part57_864 good2Part57_1008b (by decide +kernel)
theorem good2Part57_1152b : every 144 (fun x => p2.check book 57 (1008+x)) = true := by decide +kernel
theorem good2Part57_1152 : every 1152 (p2.check book 57) = true := join good2Part57_1008 good2Part57_1152b (by decide +kernel)
theorem good2Part57_1296b : every 144 (fun x => p2.check book 57 (1152+x)) = true := by decide +kernel
theorem good2Part57_1296 : every 1296 (p2.check book 57) = true := join good2Part57_1152 good2Part57_1296b (by decide +kernel)
theorem good2Part57_1341b : every 45 (fun x => p2.check book 57 (1296+x)) = true := by decide +kernel
theorem good2Case57 : p2.verify book 57 = true := join good2Part57_1296 good2Part57_1341b (by decide +kernel)
theorem good2Pre58 : every 58 (p2.verify book) = true := more good2Pre57 good2Case57
theorem good2Part58_144 : every 144 (p2.check book 58) = true := by decide +kernel
theorem good2Part58_288b : every 144 (fun x => p2.check book 58 (144+x)) = true := by decide +kernel
theorem good2Part58_288 : every 288 (p2.check book 58) = true := join good2Part58_144 good2Part58_288b (by decide +kernel)
theorem good2Part58_432b : every 144 (fun x => p2.check book 58 (288+x)) = true := by decide +kernel
theorem good2Part58_432 : every 432 (p2.check book 58) = true := join good2Part58_288 good2Part58_432b (by decide +kernel)
theorem good2Part58_576b : every 144 (fun x => p2.check book 58 (432+x)) = true := by decide +kernel
theorem good2Part58_576 : every 576 (p2.check book 58) = true := join good2Part58_432 good2Part58_576b (by decide +kernel)
theorem good2Part58_720b : every 144 (fun x => p2.check book 58 (576+x)) = true := by decide +kernel
theorem good2Part58_720 : every 720 (p2.check book 58) = true := join good2Part58_576 good2Part58_720b (by decide +kernel)
theorem good2Part58_864b : every 144 (fun x => p2.check book 58 (720+x)) = true := by decide +kernel
theorem good2Part58_864 : every 864 (p2.check book 58) = true := join good2Part58_720 good2Part58_864b (by decide +kernel)
theorem good2Part58_1008b : every 144 (fun x => p2.check book 58 (864+x)) = true := by decide +kernel
theorem good2Part58_1008 : every 1008 (p2.check book 58) = true := join good2Part58_864 good2Part58_1008b (by decide +kernel)
theorem good2Part58_1152b : every 144 (fun x => p2.check book 58 (1008+x)) = true := by decide +kernel
theorem good2Part58_1152 : every 1152 (p2.check book 58) = true := join good2Part58_1008 good2Part58_1152b (by decide +kernel)
theorem good2Part58_1296b : every 144 (fun x => p2.check book 58 (1152+x)) = true := by decide +kernel
theorem good2Part58_1296 : every 1296 (p2.check book 58) = true := join good2Part58_1152 good2Part58_1296b (by decide +kernel)
theorem good2Part58_1416b : every 120 (fun x => p2.check book 58 (1296+x)) = true := by decide +kernel
theorem good2Case58 : p2.verify book 58 = true := join good2Part58_1296 good2Part58_1416b (by decide +kernel)
theorem good2Pre59 : every 59 (p2.verify book) = true := more good2Pre58 good2Case58

end Barratt.Steen.Cert
