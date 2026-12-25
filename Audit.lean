import RotaSmallExcess

-- Check all public theorems in the source modules.
#print axioms RotaSmallExcess.Adapter.convertThreshold
#print axioms RotaAllocation.Partition.sum_card
#print axioms RotaAllocation.select
#print axioms RotaAllocation.occRank_cast
#print axioms RotaAllocation.occRank_law
#print axioms RotaAllocation.selectBases
#print axioms RotaSmallExcess.Family.trade
#print axioms RotaSmallExcess.massBounds
#print axioms RotaSmallExcess.Family.total
#print axioms RotaSmallExcess.balance
#print axioms RotaSmallExcess.colourRequests
#print axioms RotaSmallExcess.realCutoff
#print axioms RotaSmallExcess.onePercentCutoff
#print axioms RotaSmallExcess.earlierCutoff
#print axioms RotaSmallExcess.multipleExchange
#print axioms RotaSmallExcess.rareImpliesTwoPercent
#print axioms RotaSmallExcess.Placed.frequencyTest
#print axioms RotaSmallExcess.densityOfCor16
#print axioms RotaSmallExcess.externalDensity
#print axioms RotaSmallExcess.thresholdOfCor16
#print axioms RotaSmallExcess.rotaSmallExcess
#print axioms RotaSmallExcess.onePercent
#print axioms RotaSmallExcess.eightBasisPoints
#print axioms RotaSmallExcess.frequencyCriterion
#print axioms RotaSmallExcess.Placed.vacantRow
#print axioms RotaSmallExcess.Placed.vacantCol
#print axioms RotaSmallExcess.Placed.freeRow
#print axioms RotaSmallExcess.Placed.freeCol
#print axioms RotaSmallExcess.Placed.merge
#print axioms RotaSmallExcess.Placed.extend
#print axioms RotaSmallExcess.Placed.balanced
#print axioms RotaSmallExcess.Placed.read
#print axioms RotaSmallExcess.Placed.completeAt
#print axioms RotaSmallExcess.Placed.complete
#print axioms RotaSmallExcess.bit_true
#print axioms RotaSmallExcess.bit_false
#print axioms RotaSmallExcess.bit_le
#print axioms RotaSmallExcess.num_sum
#print axioms RotaSmallExcess.num_zero
#print axioms RotaSmallExcess.num_one
#print axioms RotaSmallExcess.num_bound
#print axioms RotaSmallExcess.num_ext
#print axioms RotaSmallExcess.num_mono
#print axioms RotaSmallExcess.num_pos
#print axioms RotaSmallExcess.num_subtype
#print axioms RotaSmallExcess.num_singleton
#print axioms RotaSmallExcess.num_of_unique
#print axioms RotaSmallExcess.num_not
#print axioms RotaSmallExcess.num_union
#print axioms RotaSmallExcess.num_split
#print axioms RotaSmallExcess.num_remove
#print axioms RotaSmallExcess.num_exchange
#print axioms RotaSmallExcess.num_type
#print axioms RotaSmallExcess.num_degree
#print axioms RotaSmallExcess.num_uniq
#print axioms RotaSmallExcess.matching
#print axioms RotaSmallExcess.denseMatching
#print axioms RotaSmallExcess.extendOneLabel
#print axioms RotaSmallExcess.tailDeficit
#print axioms RotaSmallExcess.twoPercentCutoff
#print axioms RotaSmallExcess.eliminationMatching
#print axioms RotaSmallExcess.num_early
#print axioms RotaSmallExcess.sortDeficits
#print axioms RotaSmallExcess.extendPrefix
#print axioms RotaSmallExcess.goodTargets
#print axioms RotaSmallExcess.placement
#print axioms RotaSmallExcess.twoPercent
#print axioms RotaSmallExcess.roundEdges
#print axioms RotaSmallExcess.onePercentViaPlacement
#print axioms RotaSmallExcess.earlierViaPlacement
#print axioms RotaSmallExcess.weightedHall
#print axioms RotaSmallExcess.weight_pos
#print axioms RotaSmallExcess.weight_mul
#print axioms RotaSmallExcess.placeReady
#print axioms RotaSmallExcess.setGridFromLabels
#print axioms RotaSmallExcess.setsOfThreshold
#print axioms RotaSmallExcess.num_encard
#print axioms RotaSmallExcess.labelGrid
#print axioms RotaSmallExcess.replaceParallel
#print axioms RotaSmallExcess.injectiveClasses
#print axioms RotaSmallExcess.liftGrid
#print axioms RotaSmallExcess.smallExcess
#print axioms RotaSmallExcess.eliminateX
#print axioms RotaSmallExcess.reduceToEqualParts
#print axioms BKLOT.cor16_ablp

-- Independent check of the full mathematical signature.
example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    50 * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ 51 * n →
    ∃ f : Fin n → Fin n → E,
      (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
      (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) :=
  RotaSmallExcess.rotaSmallExcess

-- The two placement-only corollaries.
example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    100 * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ 101 * n →
    ∃ f : Fin n → Fin n → E,
      (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
      (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) :=
  RotaSmallExcess.onePercent

example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    1250 * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ 1251 * n →
    ∃ f : Fin n → Fin n → E,
      (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
      (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) :=
  RotaSmallExcess.eightBasisPoints

-- The low-frequency hypothesis, expanded into an explicit class count.
example : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    10000 * {z ∈ (fun x => M.closure {x}) '' (⋃ i, B i) |
      100 * {i | z ∈ (fun x => M.closure {x}) '' B i}.ncard < 99 * n}.ncard ≤ n →
    ∃ f : Fin n → Fin n → E,
      (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
      (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) :=
  RotaSmallExcess.frequencyCriterion
#print axioms RotaSmallExcess.activeExcess

-- The ordinary placement and frequency window.
#print RotaSmallExcess.uncommon
#check RotaSmallExcess.ordinaryExcess
#print axioms RotaSmallExcess.twelvePlacement
#print axioms RotaSmallExcess.ordinaryFrequency
#print axioms RotaSmallExcess.extendOrdinary
#print axioms RotaSmallExcess.ordinaryPlacement
#print axioms RotaSmallExcess.ordinaryGrid
#print axioms RotaSmallExcess.liftProfile
#print axioms RotaSmallExcess.setGridFromProfile
#print axioms RotaSmallExcess.ordinaryExcess
#print axioms RotaSmallExcess.Crossing.upper_bound
#print axioms RotaSmallExcess.Crossing.hall_margin
#print axioms RotaSmallExcess.Crossing.special_budget
#print axioms RotaSmallExcess.Crossing.ordinary_budget
#print axioms RotaSmallExcess.Crossing.factor_cut
#print axioms RotaSmallExcess.Crossing.mean_gap
#print axioms RotaSmallExcess.Crossing.occupancy
#check RotaSmallExcess.sampledExcess
#check RotaSmallExcess.sampledProfile
#print axioms RotaSmallExcess.keepRows
#print axioms RotaSmallExcess.directedReduction
#print axioms RotaSmallExcess.deletionSample
#print axioms RotaSmallExcess.sampledReduction
#print axioms RotaSmallExcess.Placed.sampleComplete
#print axioms RotaSmallExcess.sampledCutoff
#print axioms RotaSmallExcess.sampledGrid
#print axioms RotaSmallExcess.sampledExcess
#print axioms RotaSmallExcess.sampledProfile
#print axioms RotaSmallExcess.Quota.tokenBound
#print axioms RotaSmallExcess.Quota.discard
#print axioms RotaSmallExcess.Quota.nearSimultaneous
#print axioms RotaSmallExcess.Quota.repair
#print axioms RotaSmallExcess.Quota.simultaneous
#print axioms RotaSmallExcess.Quota.cellSample
#print axioms RotaSmallExcess.Quota.reserveOptions
#print axioms RotaSmallExcess.Quota.factorOfCuts
#print axioms RotaSmallExcess.Quota.regularFactor
#print axioms RotaSmallExcess.Quota.thin
#print axioms RotaSmallExcess.Quota.optionsOfThin
#check RotaSmallExcess.Packing.realPacking
#print axioms RotaSmallExcess.Packing.memCell
#print axioms RotaSmallExcess.Packing.memRow
#print axioms RotaSmallExcess.Packing.memCol
#print axioms RotaSmallExcess.Packing.memToken
#print axioms RotaSmallExcess.Packing.edgeInj
#print axioms RotaSmallExcess.Packing.edgeSize
#print axioms RotaSmallExcess.Packing.decodeEdge
#print axioms RotaSmallExcess.Packing.mass
#print axioms RotaSmallExcess.Packing.total
#print axioms RotaSmallExcess.Packing.loads
#print axioms RotaSmallExcess.Packing.pairs
#print axioms RotaSmallExcess.Packing.tokenCount
#print axioms RotaSmallExcess.Packing.quotaMatching
#print axioms RotaSmallExcess.Packing.project
#print axioms RotaSmallExcess.Packing.memCells
#print axioms RotaSmallExcess.Packing.provision
#print axioms RotaSmallExcess.Packing.deletedPacking
#print axioms RotaSmallExcess.Packing.realPacking
#check RotaSmallExcess.OrdinaryBudget.cutoffPacking
#print axioms RotaSmallExcess.OrdinaryBudget.ordinaryTotal
#print axioms RotaSmallExcess.OrdinaryBudget.specialTotal
#print axioms RotaSmallExcess.OrdinaryBudget.profile
#print axioms RotaSmallExcess.OrdinaryBudget.cutoffPacking
#check RotaSmallExcess.packedExcess
#check RotaSmallExcess.sixOfCrossings
#print axioms RotaSmallExcess.rareMatching
#print axioms RotaSmallExcess.Preplaced.restore
#print axioms RotaSmallExcess.Preplaced.saving
#print axioms RotaSmallExcess.Preplaced.reduce
#print axioms RotaSmallExcess.commonFrequency
#print axioms RotaSmallExcess.encodeSelection
#print axioms RotaSmallExcess.applyPacking
#print axioms RotaSmallExcess.GoodSplit.solve
#print axioms RotaSmallExcess.controlledSplit
#print axioms RotaSmallExcess.ordinarySplit
#print axioms RotaSmallExcess.crossingNecessary
#print axioms RotaSmallExcess.packedGrid
#print axioms RotaSmallExcess.packedExcess
#print axioms RotaSmallExcess.sixOfCrossings
#check RotaSmallExcess.sixPercent
#print axioms RotaSmallExcess.Crossing.pot_step
#print axioms RotaSmallExcess.Crossing.score_line
#print axioms RotaSmallExcess.Crossing.descent
#print axioms RotaSmallExcess.Crossing.roundTests
#print axioms RotaSmallExcess.Crossing.energy_step
#print axioms RotaSmallExcess.Crossing.controlled_zero
#print axioms RotaSmallExcess.Crossing.Controlled.small
#print axioms RotaSmallExcess.Crossing.Controlled.next
#print axioms RotaSmallExcess.Crossing.Regime.params
#print axioms RotaSmallExcess.Crossing.Regime.limits
#print axioms RotaSmallExcess.Crossing.Regime.survive
#print axioms RotaSmallExcess.Crossing.Regime.quota
#print axioms RotaSmallExcess.Crossing.interpolate
#print axioms RotaSmallExcess.Crossing.cast_num
#print axioms RotaSmallExcess.Crossing.Regime.interpolate
#print axioms RotaSmallExcess.Crossing.Schedule.box
#print axioms RotaSmallExcess.Crossing.Schedule.off
#print axioms RotaSmallExcess.Crossing.Schedule.subset
#print axioms RotaSmallExcess.Crossing.Schedule.tests
#print axioms RotaSmallExcess.Crossing.requests
#print axioms RotaSmallExcess.Crossing.blocked
#print axioms RotaSmallExcess.Crossing.combine
#print axioms RotaSmallExcess.Crossing.staySize
#print axioms RotaSmallExcess.Crossing.splitNum
#print axioms RotaSmallExcess.Crossing.Side.start
#print axioms RotaSmallExcess.Crossing.Tracks.advance
#print axioms RotaSmallExcess.Crossing.Tracks.bounds
#print axioms RotaSmallExcess.Crossing.Tracks.finish
#print axioms RotaSmallExcess.Crossing.Tracks.select
#print axioms RotaSmallExcess.Crossing.Regime.margin
#print axioms RotaSmallExcess.Crossing.triple
#print axioms RotaSmallExcess.Crossing.addBlock
#print axioms RotaSmallExcess.Crossing.census
#print axioms RotaSmallExcess.Crossing.Census.bounds
#print axioms RotaSmallExcess.Crossing.Census.loads
#print axioms RotaSmallExcess.Crossing.rowCounts
#print axioms RotaSmallExcess.Crossing.colCounts
#print axioms RotaSmallExcess.Crossing.limits
#print axioms RotaSmallExcess.Crossing.extend
#print axioms RotaSmallExcess.Crossing.Census.run
#print axioms RotaSmallExcess.Crossing.Census.sample
#print axioms RotaSmallExcess.Crossing.Census.start
#print axioms RotaSmallExcess.Crossing.Census.finish
#print axioms RotaSmallExcess.crossingPlacement
#print axioms RotaSmallExcess.sixPercent
