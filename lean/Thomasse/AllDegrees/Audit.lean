import Thomasse.AllDegrees.Sharpness
import Thomasse.AllDegrees.GraphStatement
import Thomasse.AllDegrees.Extremal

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
#print axioms cyclicSpanningPath
#print axioms cyclicRow
#check @throughSeven
#check @throughFour
#check @largePacking
#check @criticalThreshold
#print axioms EndFamily.mobileQualifies
#print axioms EndFamily.countEnds
#print axioms EndFamily.release
#print axioms EndFamily.imageInvariant
#print axioms EndFamily.overlapOutside
#print axioms extraHeadBound
#print axioms largeSystem
#print axioms cyclePartition
#print axioms largePacking
#print axioms selectThreshold
#print axioms ReservedSupport.referenceBounds
#print axioms counterexampleReturn
#print axioms criticalThreshold
#print axioms reserveCycles
#print axioms ReservedSupport.uniqueReserve
#print axioms ReservedSupport.pathLower
#print axioms ReservedSupport.noCover
#print axioms ReservedSupport.referencePath
#print axioms fixedPrefix
#print axioms cutCycle
#print axioms openSpare
#print axioms detachSuffix
#print axioms positionIdentity
#print axioms freeWindow
#print axioms earlyOverlap
#print axioms longPinStarts
#print axioms shortPinStarts
#print axioms extraSuffix
#print axioms orientationRows
#print axioms markedPath
#print axioms buildReturn
#print axioms ReturnData.entrySize
#print axioms ReturnData.exitSize
#print axioms ReturnData.commonHeads
#print axioms ReturnData.predecessorDegree
#print axioms singleStartImpossible
#print axioms ReturnData.entriesMissExits
#print axioms throughSeven
#print axioms throughFour
#print axioms prefixCount
#print axioms spareCount
#print axioms entryCount
#print axioms forcedEquality
#print axioms rootContradiction
#print axioms lapBound
#print axioms cyclicIntervals
#print axioms allOverlaps
#print axioms singleWitnessBounds
#print axioms Pinned.blankCount
#print axioms Pinned.witnessCounts
#print axioms Pinned.impossible
#print axioms ReturnData.headsOnCycle
#print axioms ReturnData.intervalRestrictions
#print axioms ReturnData.rowSurplus
#print axioms ReturnData.surplusBounds
#print axioms ReturnData.boundaryAt
#print axioms greedyIntervalBound
#print axioms countCycleIntervals
#print axioms markLapBound
#print axioms ReturnData.cycleBalance
#print axioms sumCycles
