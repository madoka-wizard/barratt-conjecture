import Barratt.Steenrod.Certificates.Batch
import Barratt.Steenrod.Certificates.Book

/-! Finite certificate, split into independent kernel computations. -/
namespace Barratt.Steen.Cert
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem dims : every 59 book.verifyDim = true := by decide +kernel
theorem headInfo : every 59 book.verifyHeads = true := by decide +kernel
theorem opPre18 : every 18 (book.verifyOp) = true := by decide +kernel
theorem opCase18 : book.verifyOp 18 = true := by decide +kernel
theorem opPre19 : every 19 (book.verifyOp) = true := more opPre18 opCase18
theorem opCase19 : book.verifyOp 19 = true := by decide +kernel
theorem opPre20 : every 20 (book.verifyOp) = true := more opPre19 opCase19
theorem opCase20 : book.verifyOp 20 = true := by decide +kernel
theorem opPre21 : every 21 (book.verifyOp) = true := more opPre20 opCase20
theorem opCase21 : book.verifyOp 21 = true := by decide +kernel
theorem opPre22 : every 22 (book.verifyOp) = true := more opPre21 opCase21
theorem opCase22 : book.verifyOp 22 = true := by decide +kernel
theorem opPre23 : every 23 (book.verifyOp) = true := more opPre22 opCase22
theorem opCase23 : book.verifyOp 23 = true := by decide +kernel
theorem opPre24 : every 24 (book.verifyOp) = true := more opPre23 opCase23
theorem opCase24 : book.verifyOp 24 = true := by decide +kernel
theorem opPre25 : every 25 (book.verifyOp) = true := more opPre24 opCase24
theorem opCase25 : book.verifyOp 25 = true := by decide +kernel
theorem opPre26 : every 26 (book.verifyOp) = true := more opPre25 opCase25
theorem opCase26 : book.verifyOp 26 = true := by decide +kernel
theorem opPre27 : every 27 (book.verifyOp) = true := more opPre26 opCase26
theorem opCase27 : book.verifyOp 27 = true := by decide +kernel
theorem opPre28 : every 28 (book.verifyOp) = true := more opPre27 opCase27
theorem opCase28 : book.verifyOp 28 = true := by decide +kernel
theorem opPre29 : every 29 (book.verifyOp) = true := more opPre28 opCase28
theorem opCase29 : book.verifyOp 29 = true := by decide +kernel
theorem opPre30 : every 30 (book.verifyOp) = true := more opPre29 opCase29
theorem opCase30 : book.verifyOp 30 = true := by decide +kernel
theorem opPre31 : every 31 (book.verifyOp) = true := more opPre30 opCase30
theorem opCase31 : book.verifyOp 31 = true := by decide +kernel
theorem opPre32 : every 32 (book.verifyOp) = true := more opPre31 opCase31
theorem opCase32 : book.verifyOp 32 = true := by decide +kernel
theorem opPre33 : every 33 (book.verifyOp) = true := more opPre32 opCase32
theorem opCase33 : book.verifyOp 33 = true := by decide +kernel
theorem opPre34 : every 34 (book.verifyOp) = true := more opPre33 opCase33
theorem opCase34 : book.verifyOp 34 = true := by decide +kernel
theorem opPre35 : every 35 (book.verifyOp) = true := more opPre34 opCase34
theorem opCase35 : book.verifyOp 35 = true := by decide +kernel
theorem opPre36 : every 36 (book.verifyOp) = true := more opPre35 opCase35
theorem opCase36 : book.verifyOp 36 = true := by decide +kernel
theorem opPre37 : every 37 (book.verifyOp) = true := more opPre36 opCase36
theorem opCase37 : book.verifyOp 37 = true := by decide +kernel
theorem opPre38 : every 38 (book.verifyOp) = true := more opPre37 opCase37
theorem opCase38 : book.verifyOp 38 = true := by decide +kernel
theorem opPre39 : every 39 (book.verifyOp) = true := more opPre38 opCase38
theorem opCase39 : book.verifyOp 39 = true := by decide +kernel
theorem opPre40 : every 40 (book.verifyOp) = true := more opPre39 opCase39
theorem opCase40 : book.verifyOp 40 = true := by decide +kernel
theorem opPre41 : every 41 (book.verifyOp) = true := more opPre40 opCase40
theorem opCase41 : book.verifyOp 41 = true := by decide +kernel
theorem opPre42 : every 42 (book.verifyOp) = true := more opPre41 opCase41
theorem opCase42 : book.verifyOp 42 = true := by decide +kernel
theorem opPre43 : every 43 (book.verifyOp) = true := more opPre42 opCase42
theorem opCase43 : book.verifyOp 43 = true := by decide +kernel
theorem opPre44 : every 44 (book.verifyOp) = true := more opPre43 opCase43
theorem opCase44 : book.verifyOp 44 = true := by decide +kernel
theorem opPre45 : every 45 (book.verifyOp) = true := more opPre44 opCase44
theorem opCase45 : book.verifyOp 45 = true := by decide +kernel
theorem opPre46 : every 46 (book.verifyOp) = true := more opPre45 opCase45
theorem opCase46 : book.verifyOp 46 = true := by decide +kernel
theorem opPre47 : every 47 (book.verifyOp) = true := more opPre46 opCase46
theorem opCase47 : book.verifyOp 47 = true := by decide +kernel
theorem opPre48 : every 48 (book.verifyOp) = true := more opPre47 opCase47
theorem opCase48 : book.verifyOp 48 = true := by decide +kernel
theorem opPre49 : every 49 (book.verifyOp) = true := more opPre48 opCase48
theorem opCase49 : book.verifyOp 49 = true := by decide +kernel
theorem opPre50 : every 50 (book.verifyOp) = true := more opPre49 opCase49
theorem opCase50 : book.verifyOp 50 = true := by decide +kernel
theorem opPre51 : every 51 (book.verifyOp) = true := more opPre50 opCase50
theorem opCase51 : book.verifyOp 51 = true := by decide +kernel
theorem opPre52 : every 52 (book.verifyOp) = true := more opPre51 opCase51
theorem opCase52 : book.verifyOp 52 = true := by decide +kernel
theorem opPre53 : every 53 (book.verifyOp) = true := more opPre52 opCase52
theorem opCase53 : book.verifyOp 53 = true := by decide +kernel
theorem opPre54 : every 54 (book.verifyOp) = true := more opPre53 opCase53
theorem opCase54 : book.verifyOp 54 = true := by decide +kernel
theorem opPre55 : every 55 (book.verifyOp) = true := more opPre54 opCase54
theorem opCase55 : book.verifyOp 55 = true := by decide +kernel
theorem opPre56 : every 56 (book.verifyOp) = true := more opPre55 opCase55
theorem opCase56 : book.verifyOp 56 = true := by decide +kernel
theorem opPre57 : every 57 (book.verifyOp) = true := more opPre56 opCase56
theorem opCase57 : book.verifyOp 57 = true := by decide +kernel
theorem opPre58 : every 58 (book.verifyOp) = true := more opPre57 opCase57
theorem opCase58 : book.verifyOp 58 = true := by decide +kernel
theorem opPre59 : every 59 (book.verifyOp) = true := more opPre58 opCase58

end Barratt.Steen.Cert
