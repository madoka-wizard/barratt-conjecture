import Barratt.Steenrod.Certificates.Batch
import Barratt.Steenrod.Certificates.Book
import Barratt.Steenrod.Certificates.Pivot0

/-! Finite certificate, split into independent kernel computations. -/
namespace Barratt.Steen.Cert
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem good0Pre16 : every 16 (p0.verify book) = true := by decide +kernel
theorem good0Case16 : p0.verify book 16 = true := by decide +kernel
theorem good0Pre17 : every 17 (p0.verify book) = true := more good0Pre16 good0Case16
theorem good0Case17 : p0.verify book 17 = true := by decide +kernel
theorem good0Pre18 : every 18 (p0.verify book) = true := more good0Pre17 good0Case17
theorem good0Case18 : p0.verify book 18 = true := by decide +kernel
theorem good0Pre19 : every 19 (p0.verify book) = true := more good0Pre18 good0Case18
theorem good0Case19 : p0.verify book 19 = true := by decide +kernel
theorem good0Pre20 : every 20 (p0.verify book) = true := more good0Pre19 good0Case19
theorem good0Case20 : p0.verify book 20 = true := by decide +kernel
theorem good0Pre21 : every 21 (p0.verify book) = true := more good0Pre20 good0Case20
theorem good0Case21 : p0.verify book 21 = true := by decide +kernel
theorem good0Pre22 : every 22 (p0.verify book) = true := more good0Pre21 good0Case21
theorem good0Case22 : p0.verify book 22 = true := by decide +kernel
theorem good0Pre23 : every 23 (p0.verify book) = true := more good0Pre22 good0Case22
theorem good0Case23 : p0.verify book 23 = true := by decide +kernel
theorem good0Pre24 : every 24 (p0.verify book) = true := more good0Pre23 good0Case23
theorem good0Case24 : p0.verify book 24 = true := by decide +kernel
theorem good0Pre25 : every 25 (p0.verify book) = true := more good0Pre24 good0Case24
theorem good0Case25 : p0.verify book 25 = true := by decide +kernel
theorem good0Pre26 : every 26 (p0.verify book) = true := more good0Pre25 good0Case25
theorem good0Case26 : p0.verify book 26 = true := by decide +kernel
theorem good0Pre27 : every 27 (p0.verify book) = true := more good0Pre26 good0Case26
theorem good0Case27 : p0.verify book 27 = true := by decide +kernel
theorem good0Pre28 : every 28 (p0.verify book) = true := more good0Pre27 good0Case27
theorem good0Case28 : p0.verify book 28 = true := by decide +kernel
theorem good0Pre29 : every 29 (p0.verify book) = true := more good0Pre28 good0Case28
theorem good0Case29 : p0.verify book 29 = true := by decide +kernel
theorem good0Pre30 : every 30 (p0.verify book) = true := more good0Pre29 good0Case29
theorem good0Case30 : p0.verify book 30 = true := by decide +kernel
theorem good0Pre31 : every 31 (p0.verify book) = true := more good0Pre30 good0Case30
theorem good0Case31 : p0.verify book 31 = true := by decide +kernel
theorem good0Pre32 : every 32 (p0.verify book) = true := more good0Pre31 good0Case31
theorem good0Case32 : p0.verify book 32 = true := by decide +kernel
theorem good0Pre33 : every 33 (p0.verify book) = true := more good0Pre32 good0Case32
theorem good0Case33 : p0.verify book 33 = true := by decide +kernel
theorem good0Pre34 : every 34 (p0.verify book) = true := more good0Pre33 good0Case33
theorem good0Case34 : p0.verify book 34 = true := by decide +kernel
theorem good0Pre35 : every 35 (p0.verify book) = true := more good0Pre34 good0Case34
theorem good0Case35 : p0.verify book 35 = true := by decide +kernel
theorem good0Pre36 : every 36 (p0.verify book) = true := more good0Pre35 good0Case35
theorem good0Case36 : p0.verify book 36 = true := by decide +kernel
theorem good0Pre37 : every 37 (p0.verify book) = true := more good0Pre36 good0Case36
theorem good0Case37 : p0.verify book 37 = true := by decide +kernel
theorem good0Pre38 : every 38 (p0.verify book) = true := more good0Pre37 good0Case37
theorem good0Case38 : p0.verify book 38 = true := by decide +kernel
theorem good0Pre39 : every 39 (p0.verify book) = true := more good0Pre38 good0Case38
theorem good0Case39 : p0.verify book 39 = true := by decide +kernel
theorem good0Pre40 : every 40 (p0.verify book) = true := more good0Pre39 good0Case39
theorem good0Case40 : p0.verify book 40 = true := by decide +kernel
theorem good0Pre41 : every 41 (p0.verify book) = true := more good0Pre40 good0Case40
theorem good0Case41 : p0.verify book 41 = true := by decide +kernel
theorem good0Pre42 : every 42 (p0.verify book) = true := more good0Pre41 good0Case41
theorem good0Case42 : p0.verify book 42 = true := by decide +kernel
theorem good0Pre43 : every 43 (p0.verify book) = true := more good0Pre42 good0Case42
theorem good0Case43 : p0.verify book 43 = true := by decide +kernel
theorem good0Pre44 : every 44 (p0.verify book) = true := more good0Pre43 good0Case43
theorem good0Case44 : p0.verify book 44 = true := by decide +kernel
theorem good0Pre45 : every 45 (p0.verify book) = true := more good0Pre44 good0Case44
theorem good0Case45 : p0.verify book 45 = true := by decide +kernel
theorem good0Pre46 : every 46 (p0.verify book) = true := more good0Pre45 good0Case45
theorem good0Case46 : p0.verify book 46 = true := by decide +kernel
theorem good0Pre47 : every 47 (p0.verify book) = true := more good0Pre46 good0Case46
theorem good0Case47 : p0.verify book 47 = true := by decide +kernel
theorem good0Pre48 : every 48 (p0.verify book) = true := more good0Pre47 good0Case47
theorem good0Case48 : p0.verify book 48 = true := by decide +kernel
theorem good0Pre49 : every 49 (p0.verify book) = true := more good0Pre48 good0Case48
theorem good0Case49 : p0.verify book 49 = true := by decide +kernel
theorem good0Pre50 : every 50 (p0.verify book) = true := more good0Pre49 good0Case49
theorem good0Case50 : p0.verify book 50 = true := by decide +kernel
theorem good0Pre51 : every 51 (p0.verify book) = true := more good0Pre50 good0Case50
theorem good0Case51 : p0.verify book 51 = true := by decide +kernel
theorem good0Pre52 : every 52 (p0.verify book) = true := more good0Pre51 good0Case51
theorem good0Case52 : p0.verify book 52 = true := by decide +kernel
theorem good0Pre53 : every 53 (p0.verify book) = true := more good0Pre52 good0Case52
theorem good0Case53 : p0.verify book 53 = true := by decide +kernel
theorem good0Pre54 : every 54 (p0.verify book) = true := more good0Pre53 good0Case53
theorem good0Case54 : p0.verify book 54 = true := by decide +kernel
theorem good0Pre55 : every 55 (p0.verify book) = true := more good0Pre54 good0Case54
theorem good0Case55 : p0.verify book 55 = true := by decide +kernel
theorem good0Pre56 : every 56 (p0.verify book) = true := more good0Pre55 good0Case55
theorem good0Case56 : p0.verify book 56 = true := by decide +kernel
theorem good0Pre57 : every 57 (p0.verify book) = true := more good0Pre56 good0Case56
theorem good0Case57 : p0.verify book 57 = true := by decide +kernel
theorem good0Pre58 : every 58 (p0.verify book) = true := more good0Pre57 good0Case57
theorem good0Case58 : p0.verify book 58 = true := by decide +kernel
theorem good0Pre59 : every 59 (p0.verify book) = true := more good0Pre58 good0Case58

end Barratt.Steen.Cert
