import Barratt.Steenrod.Certificates.Batch
import Barratt.Steenrod.Certificates.Book
import Barratt.Steenrod.Certificates.Pivot0
import Barratt.Steenrod.Certificates.Pivot1
import Barratt.Steenrod.Certificates.Pivot2

/-! Finite certificate, split into independent kernel computations. -/
namespace Barratt.Steen.Cert
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem fit1 : f1.all (goodFrame book f0 32) = true := by decide +kernel
theorem fit2 : f2.all (goodFrame book f1 40) = true := by decide +kernel
theorem fit3 : f3.all (goodFrame book f2 48) = true := by decide +kernel
theorem comp1 : f2.all (chain book f0 f1) = true := by decide +kernel
theorem comp2 : f3.all (chain book f1 f2) = true := by decide +kernel
def aligned (t : Nat) :=
  (t == 0 || p0.rank book t == size book t f0) &&
  p0.rank book t + p1.rank book t == size book t f1 &&
  p1.rank book t + p2.rank book t == size book t f2

theorem alignPre15 : every 15 (aligned) = true := by decide +kernel
theorem alignCase15 : aligned 15 = true := by decide +kernel
theorem alignPre16 : every 16 (aligned) = true := more alignPre15 alignCase15
theorem alignCase16 : aligned 16 = true := by decide +kernel
theorem alignPre17 : every 17 (aligned) = true := more alignPre16 alignCase16
theorem alignCase17 : aligned 17 = true := by decide +kernel
theorem alignPre18 : every 18 (aligned) = true := more alignPre17 alignCase17
theorem alignCase18 : aligned 18 = true := by decide +kernel
theorem alignPre19 : every 19 (aligned) = true := more alignPre18 alignCase18
theorem alignCase19 : aligned 19 = true := by decide +kernel
theorem alignPre20 : every 20 (aligned) = true := more alignPre19 alignCase19
theorem alignCase20 : aligned 20 = true := by decide +kernel
theorem alignPre21 : every 21 (aligned) = true := more alignPre20 alignCase20
theorem alignCase21 : aligned 21 = true := by decide +kernel
theorem alignPre22 : every 22 (aligned) = true := more alignPre21 alignCase21
theorem alignCase22 : aligned 22 = true := by decide +kernel
theorem alignPre23 : every 23 (aligned) = true := more alignPre22 alignCase22
theorem alignCase23 : aligned 23 = true := by decide +kernel
theorem alignPre24 : every 24 (aligned) = true := more alignPre23 alignCase23
theorem alignCase24 : aligned 24 = true := by decide +kernel
theorem alignPre25 : every 25 (aligned) = true := more alignPre24 alignCase24
theorem alignCase25 : aligned 25 = true := by decide +kernel
theorem alignPre26 : every 26 (aligned) = true := more alignPre25 alignCase25
theorem alignCase26 : aligned 26 = true := by decide +kernel
theorem alignPre27 : every 27 (aligned) = true := more alignPre26 alignCase26
theorem alignCase27 : aligned 27 = true := by decide +kernel
theorem alignPre28 : every 28 (aligned) = true := more alignPre27 alignCase27
theorem alignCase28 : aligned 28 = true := by decide +kernel
theorem alignPre29 : every 29 (aligned) = true := more alignPre28 alignCase28
theorem alignCase29 : aligned 29 = true := by decide +kernel
theorem alignPre30 : every 30 (aligned) = true := more alignPre29 alignCase29
theorem alignCase30 : aligned 30 = true := by decide +kernel
theorem alignPre31 : every 31 (aligned) = true := more alignPre30 alignCase30
theorem alignCase31 : aligned 31 = true := by decide +kernel
theorem alignPre32 : every 32 (aligned) = true := more alignPre31 alignCase31
theorem alignCase32 : aligned 32 = true := by decide +kernel
theorem alignPre33 : every 33 (aligned) = true := more alignPre32 alignCase32
theorem alignCase33 : aligned 33 = true := by decide +kernel
theorem alignPre34 : every 34 (aligned) = true := more alignPre33 alignCase33
theorem alignCase34 : aligned 34 = true := by decide +kernel
theorem alignPre35 : every 35 (aligned) = true := more alignPre34 alignCase34
theorem alignCase35 : aligned 35 = true := by decide +kernel
theorem alignPre36 : every 36 (aligned) = true := more alignPre35 alignCase35
theorem alignCase36 : aligned 36 = true := by decide +kernel
theorem alignPre37 : every 37 (aligned) = true := more alignPre36 alignCase36
theorem alignCase37 : aligned 37 = true := by decide +kernel
theorem alignPre38 : every 38 (aligned) = true := more alignPre37 alignCase37
theorem alignCase38 : aligned 38 = true := by decide +kernel
theorem alignPre39 : every 39 (aligned) = true := more alignPre38 alignCase38
theorem alignCase39 : aligned 39 = true := by decide +kernel
theorem alignPre40 : every 40 (aligned) = true := more alignPre39 alignCase39
theorem alignCase40 : aligned 40 = true := by decide +kernel
theorem alignPre41 : every 41 (aligned) = true := more alignPre40 alignCase40
theorem alignCase41 : aligned 41 = true := by decide +kernel
theorem alignPre42 : every 42 (aligned) = true := more alignPre41 alignCase41
theorem alignCase42 : aligned 42 = true := by decide +kernel
theorem alignPre43 : every 43 (aligned) = true := more alignPre42 alignCase42
theorem alignCase43 : aligned 43 = true := by decide +kernel
theorem alignPre44 : every 44 (aligned) = true := more alignPre43 alignCase43
theorem alignCase44 : aligned 44 = true := by decide +kernel
theorem alignPre45 : every 45 (aligned) = true := more alignPre44 alignCase44
theorem alignCase45 : aligned 45 = true := by decide +kernel
theorem alignPre46 : every 46 (aligned) = true := more alignPre45 alignCase45
theorem alignCase46 : aligned 46 = true := by decide +kernel
theorem alignPre47 : every 47 (aligned) = true := more alignPre46 alignCase46
theorem alignCase47 : aligned 47 = true := by decide +kernel
theorem alignPre48 : every 48 (aligned) = true := more alignPre47 alignCase47
theorem alignCase48 : aligned 48 = true := by decide +kernel
theorem alignPre49 : every 49 (aligned) = true := more alignPre48 alignCase48
theorem alignCase49 : aligned 49 = true := by decide +kernel
theorem alignPre50 : every 50 (aligned) = true := more alignPre49 alignCase49
theorem alignCase50 : aligned 50 = true := by decide +kernel
theorem alignPre51 : every 51 (aligned) = true := more alignPre50 alignCase50
theorem alignCase51 : aligned 51 = true := by decide +kernel
theorem alignPre52 : every 52 (aligned) = true := more alignPre51 alignCase51
theorem alignCase52 : aligned 52 = true := by decide +kernel
theorem alignPre53 : every 53 (aligned) = true := more alignPre52 alignCase52
theorem alignCase53 : aligned 53 = true := by decide +kernel
theorem alignPre54 : every 54 (aligned) = true := more alignPre53 alignCase53
theorem alignCase54 : aligned 54 = true := by decide +kernel
theorem alignPre55 : every 55 (aligned) = true := more alignPre54 alignCase54
theorem alignCase55 : aligned 55 = true := by decide +kernel
theorem alignPre56 : every 56 (aligned) = true := more alignPre55 alignCase55
theorem alignCase56 : aligned 56 = true := by decide +kernel
theorem alignPre57 : every 57 (aligned) = true := more alignPre56 alignCase56
theorem alignCase57 : aligned 57 = true := by decide +kernel
theorem alignPre58 : every 58 (aligned) = true := more alignPre57 alignCase57
theorem alignCase58 : aligned 58 = true := by decide +kernel
theorem alignPre59 : every 59 (aligned) = true := more alignPre58 alignCase58

end Barratt.Steen.Cert
