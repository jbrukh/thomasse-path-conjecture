import Thomasse.AllDegrees.Sharpness
import Thomasse.AllDegrees.GraphStatement

/-! Public statements and axiom dependencies for the all-degrees proof.
The finite adjacency-matrix version uses only standard Lean types. -/
open Thomasse.AllDegrees

#check @thomasse
#check @thomasseExact
#check @finitePath
#check sharpness
#check @GraphStatement.statement
#print axioms thomasse
#print axioms thomasseExact
#print axioms finitePath
#print axioms sharpness
#print axioms GraphStatement.statement
#print axioms GraphStatement.concrete
#print axioms cyclicOriented
#print axioms cyclicTournament
#print axioms cyclicRow
#print axioms cyclicSpanningPath
#print axioms EndFamily.pairing
#print axioms EndFamily.imageInvariant
#print axioms EndFamily.pairSize
#print axioms fixedStartBound
#print axioms largePacking
#print axioms criticalThreshold
#print axioms reserveCycles
#print axioms ReservedSupport.cycleCap
#print axioms ReservedSupport.pathLower
#print axioms cutCycle
#print axioms openSpare
#print axioms detachSuffix
#print axioms pathMarks
#print axioms degreeBound
#print axioms onePathBound
#print axioms buildReturn
#print axioms ReturnData.existsOutside
#print axioms ReturnData.firstEntry
#print axioms ReturnData.nonemptyU
#print axioms ReturnData.entrySize
#print axioms ReturnData.exitSize
#print axioms ReturnData.commonHeads
#print axioms ReturnData.predecessorDegree
#print axioms ReturnData.entriesMissExits
#print axioms Pinned.twoPathBound
#print axioms Pinned.impossible
#print axioms ReturnData.headsOnCycle
#print axioms ReturnData.intervalRestrictions
#print axioms ReturnData.lastEligible
#print axioms marking
#print axioms ReturnData.markingContradiction
