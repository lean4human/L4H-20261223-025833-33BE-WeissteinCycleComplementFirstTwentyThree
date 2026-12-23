import Target
import CycleSeven
import TenLowerScratch
import TenBridge
import Cycle8
import Cycle9
import Cycle10
import Cycle11
import Cycle12
import Cycle13
import Cycle14
import Cycle15
import Cycle16
import Cycle17
import Cycle18
import Cycle19
import Cycle20
import Cycle21
import Cycle22
import Cycle23
import Cycle24
import Cycle25

theorem cycleCoMinimum3 : cycleCoMinimum 3 0 :=
  ⟨cycleCoRealizes3,fun _ _ => Nat.zero_le _⟩

theorem cycleCoMinimum10 : cycleCoMinimum 10 3 := by
  refine ⟨Cycle10.realizes,?_⟩
  intro g hg
  exact OMA.OeisA394083SmallCases.genus10_lower g (cycle_realizes_to_oma (by decide) hg)

def genusTable : Fin 23 → ℕ := ![0,0,0,0,1,1,1,3,3,4,6,7,9,11,13,15,17,20,22,25,28,31,35]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨genusTable,by decide +kernel,?_⟩
  intro k
  fin_cases k
  · exact cycleCoMinimum3
  · exact cycleCoMinimum4
  · exact cycleCoMinimum5
  · exact cycleCoMinimum6
  · exact cycleCoMinimum7
  · exact Cycle8.minimum
  · exact Cycle9.minimum
  · exact cycleCoMinimum10
  · exact Cycle11.minimum
  · exact Cycle12.minimum
  · exact Cycle13.minimum
  · exact Cycle14.minimum
  · exact Cycle15.minimum
  · exact Cycle16.minimum
  · exact Cycle17.minimum
  · exact Cycle18.minimum
  · exact Cycle19.minimum
  · exact Cycle20.minimum
  · exact Cycle21.minimum
  · exact Cycle22.minimum
  · exact Cycle23.minimum
  · exact Cycle24.minimum
  · exact Cycle25.minimum
